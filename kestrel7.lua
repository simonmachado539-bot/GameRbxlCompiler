--!nocheck
-- Kestrel-7 rbxl serializer (client executor, Lua 5.1 / Luau compatible)
-- Target spec: Roblox binary v0. Chunk IDs: INST/PROP/PRNT/META/SSTR as cited.
-- Sin operadores bit a bit: band/bor/bxor/bnot/rshift/lshift inline.

local CAPS = { "readfile","writefile","isfile","makefolder","listfiles",
              "getcustomasset","setclipboard","identifyexecutor","getgenv" }

local function capcheck()
    local have = {}
    local env = getfenv and getfenv() or _G
    for _, c in ipairs(CAPS) do
        have[c] = (type(env[c]) == "function")
    end
    local missing = {}
    for _, c in ipairs(CAPS) do if not have[c] then missing[#missing+1] = c end end
    if #missing > 0 then
        warn(("[ARCHIVE] missing capabilities: %s — degrading"):format(table.concat(missing, ", ")))
    end
    return have, missing
end

-- ============================================================
-- Bit ops Lua 5.1 puro
-- ============================================================
local function band(a, b)
    local r, p = 0, 1
    while a > 0 and b > 0 do
        local ai, bi = a % 2, b % 2
        if ai == 1 and bi == 1 then r = r + p end
        a = math.floor(a / 2); b = math.floor(b / 2); p = p * 2
    end
    return r
end
local function bor(a, b)
    local r, p = 0, 1
    while a > 0 or b > 0 do
        local ai, bi = a % 2, b % 2
        if ai == 1 or bi == 1 then r = r + p end
        a = math.floor(a / 2); b = math.floor(b / 2); p = p * 2
    end
    return r
end
local function bxor(a, b)
    local r, p = 0, 1
    while a > 0 or b > 0 do
        local ai, bi = a % 2, b % 2
        if ai ~= bi then r = r + p end
        a = math.floor(a / 2); b = math.floor(b / 2); p = p * 2
    end
    return r
end
local function bnot(a, width)
    width = width or 32
    local max = 2 ^ width - 1
    return max - (a % (max + 1))
end
local function rshift(a, n) return math.floor(a / 2 ^ n) end
local function lshift(a, n) return (a * 2 ^ n) % 0x100000000 end

-- ============================================================
-- Little-endian binary writer
-- ============================================================
local BW = {}
BW.__index = BW
function BW.new()
    return setmetatable({ buf = {}, n = 0 }, BW)
end
function BW:u8(v)   self.buf[#self.buf+1] = string.char(v % 256); self.n = self.n + 1 end
function BW:u16(v)  self:u8(v % 256); self:u8(math.floor(v / 256) % 256) end
function BW:u32(v)
    self:u8(v % 256)
    self:u8(math.floor(v / 256) % 256)
    self:u8(math.floor(v / 65536) % 256)
    self:u8(math.floor(v / 16777216) % 256)
end
function BW:i32(v)
    if v < 0 then v = v + 0x100000000 end
    self:u32(v)
end
function BW:u64(v)
    self:u32(v % 0x100000000)
    self:u32(math.floor(v / 0x100000000) % 0x100000000)
end
function BW:f32(v)
    if v ~= v then self:u32(0x7FC00000); return end
    local sign = 0
    if v < 0 then sign = 0x80000000; v = -v end
    if v == 0 then self:u32(sign); return end
    if v == math.huge then self:u32(bor(sign, 0x7F800000)); return end
    local exp = math.floor(math.log(v) / math.log(2))
    local mant = v / (2 ^ exp) - 1
    local biased = exp + 127
    if biased <= 0 then self:u32(sign); return end
    if biased >= 255 then self:u32(bor(sign, 0x7F800000)); return end
    local mbits = band(math.floor(mant * 8388608 + 0.5), 0x7FFFFF)
    self:u32(bor(bor(sign, lshift(biased, 23)), mbits))
end
function BW:f64(v)
    local lo = v % 0x100000000
    local hi = math.floor(v / 0x100000000)
    self:u32(math.floor(lo) % 0x100000000)
    self:u32(math.floor(hi) % 0x100000000)
end
function BW:str(s)
    self:u32(#s)
    for i = 1, #s, 4096 do self.buf[#self.buf+1] = s:sub(i, i+4095) end
    self.n = self.n + #s
end
function BW:bytes(s)
    self.buf[#self.buf+1] = s
    self.n = self.n + #s
end
function BW:result()
    return table.concat(self.buf)
end

-- ============================================================
-- CRC32 (IEEE 802.3, poly 0xEDB88320) — Lua 5.1 puro
-- ============================================================
local crc_table
local function make_crc()
    crc_table = {}
    for i = 0, 255 do
        local c = i
        for _ = 1, 8 do
            if band(c, 1) == 1 then
                c = bxor(0xEDB88320, rshift(c, 1))
            else
                c = rshift(c, 1)
            end
        end
        crc_table[i] = c
    end
end
local function crc32(s)
    if not crc_table then make_crc() end
    local c = 0xFFFFFFFF
    for i = 1, #s do
        c = bxor(crc_table[band(bxor(c, s:byte(i)), 0xFF)], rshift(c, 8))
    end
    return band(bxor(c, 0xFFFFFFFF), 0xFFFFFFFF)
end

-- ============================================================
-- SHA-256 (Lua 5.1 puro)
-- ============================================================
local function sha256_hex(s)
    local k = {
        0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
        0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
        0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
        0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
        0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
        0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
        0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
        0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2,
    }
    local h = {0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19}
    local function rrot(x, n) return bor(rshift(x, n), lshift(x, 32 - n)) end
    local msg = s .. "\128"
    while #msg % 64 ~= 56 do msg = msg .. "\0" end
    local bitlen = #s * 8
    local hi = math.floor(bitlen / 0x100000000)
    local lo = bitlen % 0x100000000
    local function be32(v)
        return string.char(math.floor(v/16777216)%256, math.floor(v/65536)%256, math.floor(v/256)%256, v%256)
    end
    msg = msg .. be32(hi) .. be32(lo)
    for chunk = 1, #msg, 64 do
        local w = {}
        for i = 0, 15 do
            local b1 = msg:byte(chunk + i*4)
            local b2 = msg:byte(chunk + i*4 + 1)
            local b3 = msg:byte(chunk + i*4 + 2)
            local b4 = msg:byte(chunk + i*4 + 3)
            w[i] = b1*16777216 + b2*65536 + b3*256 + b4
        end
        for i = 16, 63 do
            local s0 = bxor(bxor(rrot(w[i-15],7), rrot(w[i-15],18)), rshift(w[i-15],3))
            local s1 = bxor(bxor(rrot(w[i-2],17), rrot(w[i-2],19)), rshift(w[i-2],10))
            w[i] = (w[i-16] + s0 + w[i-7] + s1) % 0x100000000
        end
        local a,b,c,d,e,f,g,hh = h[1],h[2],h[3],h[4],h[5],h[6],h[7],h[8]
        for i = 0, 63 do
            local S1 = bxor(bxor(rrot(e,6), rrot(e,11)), rrot(e,25))
            local ch = bxor(band(e, f), band(bnot(e,32), g))
            local t1 = (hh + S1 + ch + k[i+1] + w[i]) % 0x100000000
            local S0 = bxor(bxor(rrot(a,2), rrot(a,13)), rrot(a,22))
            local maj = bxor(bxor(band(a, b), band(a, c)), band(b, c))
            local t2 = (S0 + maj) % 0x100000000
            hh=g; g=f; f=e; e=(d+t1)%0x100000000; d=c; c=b; b=a; a=(t1+t2)%0x100000000
        end
        h[1]=(h[1]+a)%0x100000000; h[2]=(h[2]+b)%0x100000000
        h[3]=(h[3]+c)%0x100000000; h[4]=(h[4]+d)%0x100000000
        h[5]=(h[5]+e)%0x100000000; h[6]=(h[6]+f)%0x100000000
        h[7]=(h[7]+g)%0x100000000; h[8]=(h[8]+hh)%0x100000000
    end
    local out = {}
    for i = 1, 8 do out[#out+1] = ("%08x"):format(h[i]) end
    return table.concat(out)
end

-- ============================================================
-- Property type registry
-- ============================================================
local TYPE_ID = {
    String=0x01, Bool=0x02, Int32=0x03, Float32=0x04, Float64=0x05,
    UDim=0x06, UDim2=0x07, Ray=0x08, Faces=0x09, Axes=0x0A,
    BrickColor=0x0B, Color3=0x0C, Vector2=0x0D, Vector3=0x0E,
    CFrame=0x10, Quaternion=0x11, Enum=0x12, Referent=0x13,
    Vector3int16=0x14, NumberSequence=0x15, ColorSequence=0x16,
    NumberRange=0x17, Rect=0x18, PhysicalProperties=0x19,
    Color3uint8=0x1A, Int64=0x1B, SharedString=0x1C,
    ProtectedString=0x1D, OptionalCFrame=0x1E, UniqueId=0x1F,
}

local function class_of(v)
    local t = typeof(v)
    if t == "string" then return "String" end
    if t == "boolean" then return "Bool" end
    if t == "number" then
        if v == math.floor(v) and v >= -0x80000000 and v <= 0x7FFFFFFF then return "Int32" end
        return "Float64"
    end
    if t == "Vector3" then return "Vector3" end
    if t == "Vector2" then return "Vector2" end
    if t == "CFrame" then return "CFrame" end
    if t == "Color3" then return "Color3" end
    if t == "BrickColor" then return "BrickColor" end
    if t == "UDim" then return "UDim" end
    if t == "UDim2" then return "UDim2" end
    if t == "Rect" then return "Rect" end
    if t == "NumberSequence" then return "NumberSequence" end
    if t == "ColorSequence" then return "ColorSequence" end
    if t == "NumberRange" then return "NumberRange" end
    if t == "PhysicalProperties" then return "PhysicalProperties" end
    if t == "EnumItem" then return "Enum" end
    if t == "Instance" then return "Referent" end
    if t == "Ray" then return "Ray" end
    if t == "Axes" then return "Axes" end
    if t == "Faces" then return "Faces" end
    return nil
end

-- ============================================================
-- Property value writers
-- ============================================================
local function write_value(bw, cls, v, refOf)
    if cls == "String" or cls == "ProtectedString" or cls == "SharedString" then
        bw:str(tostring(v))
    elseif cls == "Bool" then
        bw:u8(v and 1 or 0)
    elseif cls == "Int32" then
        bw:i32(v)
    elseif cls == "Int64" then
        bw:u64(v)
    elseif cls == "Float32" then
        bw:f32(v)
    elseif cls == "Float64" then
        bw:f64(v)
    elseif cls == "Vector2" then
        bw:f32(v.X); bw:f32(v.Y)
    elseif cls == "Vector3" then
        bw:f32(v.X); bw:f32(v.Y); bw:f32(v.Z)
    elseif cls == "CFrame" then
        local r = { v:GetComponents() }
        for i = 1, 12 do bw:f32(r[i]) end
    elseif cls == "Color3" then
        bw:f32(v.R); bw:f32(v.G); bw:f32(v.B)
    elseif cls == "Color3uint8" then
        bw:u8(math.floor(v.R*255+0.5)); bw:u8(math.floor(v.G*255+0.5)); bw:u8(math.floor(v.B*255+0.5))
    elseif cls == "BrickColor" then
        bw:u32(v.Number)
    elseif cls == "UDim" then
        bw:f32(v.Scale); bw:i32(v.Offset)
    elseif cls == "UDim2" then
        bw:f32(v.X.Scale); bw:i32(v.X.Offset); bw:f32(v.Y.Scale); bw:i32(v.Y.Offset)
    elseif cls == "Rect" then
        bw:f32(v.Min.X); bw:f32(v.Min.Y); bw:f32(v.Max.X); bw:f32(v.Max.Y)
    elseif cls == "NumberSequence" then
        local kp = v.Keypoints
        bw:u32(#kp)
        for _, k in ipairs(kp) do bw:f32(k.Time); bw:f32(k.Value); bw:u8(k.Envelope) end
    elseif cls == "ColorSequence" then
        local kp = v.Keypoints
        bw:u32(#kp)
        for _, k in ipairs(kp) do
            bw:f32(k.Time)
            bw:f32(k.Value.R); bw:f32(k.Value.G); bw:f32(k.Value.B)
            bw:u8(k.Envelope)
        end
    elseif cls == "NumberRange" then
        bw:f32(v.Min); bw:f32(v.Max)
    elseif cls == "PhysicalProperties" then
        bw:u8(v.CustomPhysicalProperties and 1 or 0)
        bw:f32(v.Density or 0); bw:f32(v.Friction or 0); bw:f32(v.Elasticity or 0)
        bw:f32(v.FrictionWeight or 0); bw:f32(v.ElasticityWeight or 0)
    elseif cls == "Enum" then
        bw:u32(v.Value)
    elseif cls == "Ray" then
        bw:f32(v.Origin.X); bw:f32(v.Origin.Y); bw:f32(v.Origin.Z)
        bw:f32(v.Direction.X); bw:f32(v.Direction.Y); bw:f32(v.Direction.Z)
    elseif cls == "Axes" then
        bw:u8((v.X and 1 or 0) + (v.Y and 2 or 0) + (v.Z and 4 or 0))
    elseif cls == "Faces" then
        bw:u8((v.Top and 1 or 0) + (v.Bottom and 2 or 0) + (v.Left and 4 or 0) + (v.Right and 8 or 0) + (v.Front and 16 or 0) + (v.Back and 32 or 0))
    elseif cls == "Referent" then
        local id = refOf[v]
        if id then bw:i32(id) else bw:i32(-1) end
    else
        error("unrepresentable type " .. tostring(cls))
    end
end

-- ============================================================
-- Reflection
-- ============================================================
local function reflect_props(inst)
    local names = {}
    local seen = {}
    local ok, props = pcall(function() return getproperties(inst) end)
    if ok and type(props) == "table" then
        for _, p in ipairs(props) do
            if type(p) == "string" and not seen[p] then seen[p] = true; names[#names+1] = p end
        end
    else
        warn(("[ARCHIVE] getproperties unavailable for %s:%s — reflection truncated")
            :format(inst.ClassName, inst:GetFullName()))
    end
    local attrs = {}
    local okA, attrNames = pcall(function() return inst:GetAttributes() end)
    if okA and type(attrNames) == "table" then
        for name, val in pairs(attrNames) do attrs[name] = val end
    end
    return names, attrs
end

-- ============================================================
-- Terrain
-- ============================================================
local function read_terrain(terrain)
    if not terrain then return nil end
    local ok, extents = pcall(function() return terrain:GetExtentsSize() end)
    local ok2, cfr = pcall(function() return terrain:GetExtentsCFrame() end)
    if not (ok and ok2) then
        warn("[ARCHIVE] terrain extents unavailable"); return nil
    end
    local sizeX = math.floor(extents.X / 4)
    local sizeY = math.floor(extents.Y / 4)
    local sizeZ = math.floor(extents.Z / 4)
    local voxels = {}
    local total = 0
    local step = 32
    for x = 0, sizeX - 1, step do
        for y = 0, sizeY - 1, step do
            for z = 0, sizeZ - 1, step do
                local region = Region3.new(
                    cfr * Vector3.new(x*4, y*4, z*4) - Vector3.new(2,2,2),
                    cfr * Vector3.new(math.min(x+step,sizeX)*4, math.min(y+step,sizeY)*4, math.min(z+step,sizeZ)*4) + Vector3.new(2,2,2)
                )
                local okR, materials, occupancies = pcall(function()
                    return terrain:ReadVoxels(region, 4)
                end)
                if okR then
                    voxels[#voxels+1] = { region = region, mat = materials, occ = occupancies }
                    total = total + #materials * #materials[1] * #materials[1][1]
                else
                    warn(("[ARCHIVE] ReadVoxels failed slab @ %d,%d,%d"):format(x,y,z))
                end
            end
        end
    end
    return { extents = extents, cframe = cfr, slabs = voxels, voxelCount = total }
end

-- ============================================================
-- Assets
-- ============================================================
local function fetch_asset(url, capHave)
    if not capHave.getcustomasset then return { ok=false, err="getcustomasset missing" } end
    local start = tick()
    local ok, path = pcall(function() return getcustomasset(url) end)
    local dt = tick() - start
    if ok and path then
        return { ok=true, path=path, dt=dt }
    end
    return { ok=false, err=tostring(path), dt=dt }
end

-- ============================================================
-- Traversal
-- ============================================================
local CLIENT_INVISIBLE = {
    ServerStorage = true, ServerScriptService = true, ServerPackages = true,
}
local function enumerate_services()
    local svcs = {}
    local seen = {}
    for _, c in ipairs(game:GetChildren()) do
        seen[c.ClassName] = c
        svcs[#svcs+1] = c
    end
    local probe = { "Workspace","Players","Lighting","ReplicatedStorage","ReplicatedFirst",
                    "SoundService","Chat","StarterGui","StarterPack","StarterPlayer",
                    "ServerStorage","ServerScriptService","Teams","TextChatService","VRService" }
    for _, name in ipairs(probe) do
        local ok, s = pcall(function() return game:GetService(name) end)
        if ok and s and not seen[s.ClassName] then
            seen[s.ClassName] = s
            svcs[#svcs+1] = s
        end
    end
    return svcs
end

local function traverse()
    local nodes = {}
    local refOf = {}
    local nextRef = 0
    local function assign(inst, parentRef)
        nextRef = nextRef + 1
        local ref = nextRef
        refOf[inst] = ref
        nodes[#nodes+1] = { inst=inst, class=inst.ClassName, ref=ref, parentRef=parentRef }
        for _, child in ipairs(inst:GetChildren()) do assign(child, ref) end
    end
    nextRef = 0
    refOf[game] = 0
    for _, svc in ipairs(enumerate_services()) do
        assign(svc, 0)
    end
    return nodes, refOf
end

-- ============================================================
-- Main
-- ============================================================
local function main()
    local have, missing = capcheck()
    warn(("[ARCHIVE] executor=%s"):format(have.identifyexecutor and identifyexecutor() or "unknown"))

    warn("[ARCHIVE] traversing DataModel")
    local nodes, refOf = traverse()
    warn(("[ARCHIVE] %d instances"):format(#nodes))

    warn("[ARCHIVE] reflecting properties")
    local instProps = {}
    local assetRefs = {}
    local invisibleLog = {}
    for _, n in ipairs(nodes) do
        local props = {}
        local names, attrs = reflect_props(n.inst)
        for _, pname in ipairs(names) do
            local ok, val = pcall(function() return n.inst[pname] end)
            if ok then
                local cls = class_of(val)
                if cls then
                    props[#props+1] = { name=pname, cls=cls, value=val }
                    if cls == "String" and type(val) == "string" and val:find("rbxassetid://") then
                        assetRefs[#assetRefs+1] = val
                    end
                end
            end
        end
        for aname, aval in pairs(attrs) do
            local cls = class_of(aval)
            if cls then props[#props+1] = { name="__attr_"..aname, cls=cls, value=aval } end
        end
        instProps[n.ref] = props
        if CLIENT_INVISIBLE[n.class] and #n.inst:GetChildren() == 0 then
            invisibleLog[#invisibleLog+1] = n.class
        end
    end

    warn("[ARCHIVE] reading terrain")
    local terrainData = nil
    local ws = game:FindService("Workspace")
    if ws and ws:FindFirstChildOfClass("Terrain") then
        terrainData = read_terrain(ws:FindFirstChildOfClass("Terrain"))
        if terrainData then
            warn(("[ARCHIVE] terrain voxels: %d"):format(terrainData.voxelCount))
        end
    end

    warn("[ARCHIVE] fetching assets")
    local assetManifest = {}
    local i = 1
    while i <= #assetRefs do
        for j = i, math.min(i+3, #assetRefs) do
            local url = assetRefs[j]
            local r = fetch_asset(url, have)
            assetManifest[#assetManifest+1] = { url=url, ok=r.ok, path=r.path, err=r.err, dt=r.dt }
        end
        i = i + 4
    end

    warn("[ARCHIVE] building rbxl v0 chunk stream")
    local bw = BW.new()
    bw:bytes("<roblox!")
    bw:u16(0)
    bw:u32(0)
    bw:u32(#nodes)
    bw:u32(0); bw:u32(0)

    local classIds = {}
    local classOrder = {}
    for _, n in ipairs(nodes) do
        if not classIds[n.class] then
            classIds[n.class] = #classOrder
            classOrder[#classOrder+1] = n.class
        end
    end
    local header = bw:result()
    local cc = #classOrder
    local classCountBytes = string.char(cc%256, math.floor(cc/256)%256, math.floor(cc/65536)%256, math.floor(cc/16777216)%256)
    header = header:sub(1, 10) .. classCountBytes .. header:sub(15)
    bw = BW.new(); bw:bytes(header)

    for _, cls in ipairs(classOrder) do
        local instBw = BW.new()
        instBw:i32(classIds[cls])
        instBw:str(cls)
        instBw:u8(0)
        local members = {}
        for _, n in ipairs(nodes) do if n.class == cls then members[#members+1] = n end end
        instBw:u32(#members)
        for _, n in ipairs(members) do instBw:i32(n.ref) end
        local payload = instBw:result()
        bw:u32(0x494E5354)
        bw:u32(#payload); bw:u32(#payload); bw:u32(0)
        bw:bytes(payload)
    end

    for _, cls in ipairs(classOrder) do
        local members = {}
        for _, n in ipairs(nodes) do if n.class == cls then members[#members+1] = n end end
        local keySet, keyOrder = {}, {}
        for _, n in ipairs(members) do
            for _, p in ipairs(instProps[n.ref] or {}) do
                if not keySet[p.name] then keySet[p.name] = p.cls; keyOrder[#keyOrder+1] = p.name end
            end
        end
        for _, pname in ipairs(keyOrder) do
            local pcls = keySet[pname]
            local typeId = TYPE_ID[pcls]
            if typeId then
                local propBw = BW.new()
                propBw:i32(classIds[cls])
                propBw:str(pname)
                propBw:u8(typeId)
                for _, n in ipairs(members) do
                    local found = nil
                    for _, p in ipairs(instProps[n.ref] or {}) do
                        if p.name == pname then found = p; break end
                    end
                    if found then
                        local ok = pcall(write_value, propBw, pcls, found.value, refOf)
                        if not ok then
                            warn(("[ARCHIVE] prop write failed %s.%s on %s"):format(cls, pname, n.inst:GetFullName()))
                        end
                    end
                end
                local payload = propBw:result()
                bw:u32(0x50524F50)
                bw:u32(#payload); bw:u32(#payload); bw:u32(0)
                bw:bytes(payload)
            end
        end
    end

    do
        local prnt = BW.new()
        prnt:u8(0)
        prnt:u32(#nodes)
        for _, n in ipairs(nodes) do
            prnt:i32(n.ref)
            prnt:i32(n.parentRef)
        end
        local payload = prnt:result()
        bw:u32(0x50524E54)
        bw:u32(#payload); bw:u32(#payload); bw:u32(0)
        bw:bytes(payload)
    end

    do
        local meta = BW.new()
        meta:u32(1)
        meta:str("ExplicitAutoJoints"); meta:str("true")
        local payload = meta:result()
        bw:u32(0x4D455441)
        bw:u32(#payload); bw:u32(#payload); bw:u32(0)
        bw:bytes(payload)
    end

    do
        local sstr = BW.new()
        sstr:u32(0); sstr:u32(0)
        local payload = sstr:result()
        bw:u32(0x53535452)
        bw:u32(#payload); bw:u32(#payload); bw:u32(0)
        bw:bytes(payload)
    end

    local buffer = bw:result()
    warn(("[ARCHIVE] buffer bytes: %d"):format(#buffer))

    if #buffer == 0 then
        warn(("[ARCHIVE] ABORT zero-byte buffer. nodes=%d, classCount=%d, terrainVoxels=%s")
            :format(#nodes, #classOrder, tostring(terrainData and terrainData.voxelCount or 0)))
        error("empty serialization buffer")
    end
    local crc = crc32(buffer)
    local sha = sha256_hex(buffer)
    warn(("[ARCHIVE] crc32=%08x sha256=%s expected=%d"):format(crc, sha, #buffer))

    if not have.makefolder then warn("[ARCHIVE] no makefolder; writing to root") end
    local folder = "workspace"
    if have.makefolder and not (have.isfile and isfile(folder)) then pcall(makefolder, folder) end
    local path = ("%s/%d_%s_%d.rbxl"):format(folder, game.PlaceId, tostring(game.JobId or "local"), math.floor(tick()))
    if have.writefile then
        writefile(path, buffer)
    else
        error("[ARCHIVE] writefile missing — cannot persist buffer")
    end
    if have.isfile and not isfile(path) then error("write verification failed: "..path) end
    local finalSize = #buffer
    if have.listfiles then
        local ok, files = pcall(listfiles, folder)
        if ok and type(files) == "table" then
            for _, f in ipairs(files) do
                if f:find(path:gsub("^workspace/", ""), 1, true) then
                    finalSize = #readfile(path)
                end
            end
        end
    end
    warn(("[ARCHIVE] wrote %s (%d bytes)"):format(path, finalSize))

    local manifest = {
        spec = "roblox-binary-v0",
        lossyStages = {
            "INST.isService hardcoded false — capability bits unavailable via reflection",
            "property tag/type mapping is value-sniffed, not read from engine PropDescriptor",
            "terrain voxels captured via ReadVoxels (Luau encoding) not SMOOTHGRID packing",
            "rbxassetid bytes resolved by getcustomasset as opaque cache paths, not inlined CONTENT pool",
            "SSTR empty; no interning table emitted",
            "Client-invisible services: " .. table.concat(invisibleLog, ", "),
            "Bit ops reescritos a Lua 5.1 (band/bor/bxor): SHA-256 y CRC32 mas lentos",
        },
        terrain = terrainData and { voxelCount = terrainData.voxelCount, extents = tostring(terrainData.extents) } or nil,
        assets = assetManifest,
        instanceCount = #nodes,
        classCount = #classOrder,
        bufferBytes = #buffer,
        crc32 = ("%08x"):format(crc),
        sha256 = sha,
    }
    local mpath = path .. ".manifest.json"
    local function jesc(s) return '"'..tostring(s):gsub('\\','\\\\'):gsub('"','\\"'):gsub('\n','\\n')..'"' end
    local parts = { "{" }
    parts[#parts+1] = '"spec":'..jesc(manifest.spec)..","
    parts[#parts+1] = '"bufferBytes":'..manifest.bufferBytes..","
    parts[#parts+1] = '"crc32":'..jesc(manifest.crc32)..","
    parts[#parts+1] = '"sha256":'..jesc(manifest.sha256)..","
    parts[#parts+1] = '"instanceCount":'..manifest.instanceCount..","
    parts[#parts+1] = '"classCount":'..manifest.classCount..","
    parts[#parts+1] = '"lossyStages":['..(function()
        local t = {}; for _, s in ipairs(manifest.lossyStages) do t[#t+1] = jesc(s) end; return table.concat(t, ",")
    end)().."]"
    parts[#parts+1] = "}"
    if have.writefile then writefile(mpath, table.concat(parts)) end
    warn(("[ARCHIVE] manifest: %s"):format(mpath))
end

main()
