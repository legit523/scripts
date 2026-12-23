-- =========================================================
--  VHAGAR — AUTO PARRY (Versao Padrao / Sem Medal)
--  Tracker: hookfunction em mt.Render
--  Captura posicao visual interpolada sem rawset
--  FakeBall ignorada | Fireball rebatida por proximidade
-- =========================================================

local CoreGui             = game:GetService("CoreGui")
local UserInputService    = game:GetService("UserInputService")
local Players             = game:GetService("Players")
local RunService          = game:GetService("RunService")
local Workspace           = game:GetService("Workspace")
local Stats               = game:GetService("Stats")
local VirtualInputManager = game:GetService("VirtualInputManager")

local rawget     = rawget
local rawset     = rawset
local type       = type
local typeof     = typeof
local math_clamp = math.clamp
local math_min   = math.min
local math_max   = math.max
local math_deg   = math.deg
local math_acos  = math.acos
local os_clock   = os.clock
local tick       = tick
local Vector3new = Vector3.new
local ipairs     = ipairs
local pairs      = pairs

local player = Players.LocalPlayer or Players:GetPropertyChangedSignal("LocalPlayer"):Wait() and Players.LocalPlayer

-- Encerra qualquer instancia anterior do Vhagar antes de iniciar (evita rodar 2+ copias juntas!)
local env = (getgenv and getgenv()) or _G
if type(env.__VHAGAR_CLEANUP) == "function" then
    pcall(env.__VHAGAR_CLEANUP)
    env.__VHAGAR_CLEANUP = nil
end

-- =========================================================
--  INDICATOR
-- =========================================================
do
    local old = CoreGui:FindFirstChild("VhagarIndicator")
    if old then old:Destroy() end
end

local indicatorGui = Instance.new("ScreenGui")
indicatorGui.Name           = "VhagarIndicator"
indicatorGui.IgnoreGuiInset = true
indicatorGui.ResetOnSpawn   = false
indicatorGui.Parent         = CoreGui

local indicator = Instance.new("Frame")
indicator.Name             = "Indicator"
indicator.Size             = UDim2.new(0, 4, 0, 4)
indicator.Position         = UDim2.new(0, 20, 1, -10)
indicator.BackgroundColor3 = Color3.fromRGB(255, 255, 255)
indicator.BorderSizePixel  = 0
indicator.Visible          = false
indicator.Parent           = indicatorGui
local uic = Instance.new("UICorner")
uic.CornerRadius = UDim.new(1, 0)
uic.Parent       = indicator

-- =========================================================
--  CONFIG
-- =========================================================
local SHOW_VISUAL_HITBOX         = false
local VISUAL_HITBOX_COLOR        = Color3.fromRGB(0, 255, 0)
local VISUAL_HITBOX_TRANSPARENCY = 0.75

local BASE_PARRY_RADIUS             = 7
local TORO_BALL_FIXED_PARRY_RADIUS  = 100
local MIN_SPEED_FOR_RADIUS_INCREASE = 40
local MAX_PARRY_RADIUS              = 30
local PARRY_COOLDOWN                = 0.25
local CLASH_COOLDOWN                = 0.085  -- clash ultra rapido
local ENABLE_DIRECTION_FILTER       = true
local DIRECTION_DOT_THRESHOLD       = 0.707
local CLASH_SPAM_RADIUS             = 10.5   -- pega clash ate 10.5 studs sem cair no cooldown longo de 0.25s
local ENABLE_PREDICTION_FILTER      = true
local PREDICTION_FRAMES             = 2
local PREDICTION_TOLERANCE          = 0.2
local MIN_BALL_SPEED                = 0.05
local ENABLE_CURVE_DETECTION        = true
local CURVE_ANGLE_THRESHOLD         = 45
local MIN_SPEED_FOR_CURVE_DETECTION = 10
local currentRadiusIncreasePerSpeed = 0.025
local PARRY_DELAY_AFTER_BALL_SPAWN  = 0.6
local TORO_CLOSE_RADIUS             = math_min(CLASH_SPAM_RADIUS, TORO_BALL_FIXED_PARRY_RADIUS * 0.5)
local FIREBALL_PARRY_RADIUS         = 14  -- raio para rebater a fireball do Torokai

local soundBlockDelays = {
    portalhit      = 0.48, -- Gazo Portal: equilibrado (sem o bug antigo de +0.60s)
    cursedblue     = 0.55, -- Gazo Skill 3: segura ate terminar a animacao sem clicar antes da hora
    uppercuthit    = 0.35,
    groundwalls    = 0.60, -- Skill 4 do Saito (Paredes do Chao)
    groundwall     = 0.60, -- variacao de nome do som do Saito
    handgunshoot   = 0.15,
    handgunhit     = 0.15,
    chainspearhit  = 0.10,
    chainspearpull = 0.25,
    sjw_3_ballgrab = 1.20, -- reduzido de 3.00s
}
local FX_BLOCK_DELAYS = {
    BallOverlay = 1.00, -- destrava na hora que o FX sumir
    groundwalls = 0.60, -- FX das Paredes do Chao do Saito em Workspace.FX
    groundwall  = 0.60,
}

-- =========================================================
--  BALL TRACKER
-- =========================================================
local lballSelf      = nil
local fireballSelf   = nil
local gcScanActive   = false
local trackerActive  = false
local followerSphere = nil   -- "Ball"
local fireFollower   = nil   -- "FireBall"
local renderHook     = nil
local fireHook       = nil
local capturedPos    = nil
local capturedFirePos = nil

local isThreatSynced        = false
local threatLostAt          = 0
local THREAT_LOST_BLOCK_DUR = 0.25
local lastParryTime         = 0

local function isLBallInstance(t)
    if type(t) ~= "table" then return false end
    if type(rawget(t, "buffer")) ~= "table" then return false end
    if type(rawget(t, "Speed")) ~= "number" then return false end
    if typeof(rawget(t, "Velocity")) ~= "Vector3" then return false end
    if typeof(rawget(t, "Shadow")) ~= "Instance" then return false end
    return true
end

local function scanGC()
    local ok, gc = pcall(getgc, true)
    if not ok or type(gc) ~= "table" then return nil, nil end
    local bestDefault = nil
    local bestFire    = nil
    local bestTarget  = false
    local bestSpeed   = -1
    for _, v in ipairs(gc) do
        if isLBallInstance(v) then
            local lbType = rawget(v, "Type")
            if lbType == "Fake" then
                -- ignora completamente
            elseif lbType == "Fire" then
                if not bestFire then bestFire = v end
            else
                local targeting = rawget(v, "isTargettingLocalPlayer")
                local speed     = rawget(v, "Speed") or 0
                if targeting == true then
                    if not bestTarget or speed > bestSpeed then
                        bestDefault = v; bestTarget = true; bestSpeed = speed
                    end
                elseif not bestTarget and speed > bestSpeed then
                    bestDefault = v; bestSpeed = speed
                end
            end
        end
    end
    return bestDefault, bestFire
end

local function makeFollower(name)
    local old = Workspace:FindFirstChild(name)
    if old then old:Destroy() end
    local p = Instance.new("Part")
    p.Name         = name
    p.Shape        = Enum.PartType.Ball
    p.Size         = Vector3new(4, 4, 4)
    p.Anchored     = true
    p.CanCollide   = false
    p.Transparency = 1
    p.Parent       = Workspace
    return p
end

local function ensureFollower(current, name)
    if current and current.Parent then return current end
    return makeFollower(name)
end

local function installHook(lb, onPos, onThreat)
    local ok, mt = pcall(getmetatable, lb)
    if not ok or type(mt) ~= "table" then return nil end

    local renderFunc    = rawget(mt, "Render")
    local highlightFunc = rawget(mt, "UpdateHighlight")
    if type(renderFunc) ~= "function" then return nil end

    local originalRender
    originalRender = hookfunction(renderFunc, function(self, ...)
        local result = originalRender(self, ...)
        if self == lb then
            local shadow = rawget(self, "Shadow")
            if shadow and shadow.Parent then
                onPos(shadow.Position)
            end
        end
        return result
    end)

    local originalHighlight
    if onThreat and type(highlightFunc) == "function" then
        originalHighlight = hookfunction(highlightFunc, function(self, ...)
            local result = originalHighlight(self, ...)
            if self == lb then
                local wasT = isThreatSynced
                local nowT = rawget(self, "isTargettingLocalPlayer") == true
                isThreatSynced = nowT
                onThreat(wasT, nowT)
            end
            return result
        end)
    end

    return function()
        if originalRender    then hookfunction(renderFunc,    originalRender)    end
        if originalHighlight then hookfunction(highlightFunc, originalHighlight)  end
    end
end

local function getBodyY(lb)
    local body = rawget(lb, "Body")
    if body and typeof(body) == "Instance" then
        local ok, pos = pcall(function() return body.Position end)
        if ok and typeof(pos) == "Vector3" then return pos.Y end
    end
    return nil
end

local function startTracker()
    if trackerActive then return end
    trackerActive = true
    capturedPos     = nil
    capturedFirePos = nil
    isThreatSynced  = false

    followerSphere = makeFollower("Ball")
    fireFollower   = makeFollower("FireBall")

    if lballSelf then
        renderHook = installHook(lballSelf,
            function(pos)
                local y = getBodyY(lballSelf) or pos.Y
                capturedPos = Vector3new(pos.X, y, pos.Z)
            end,
            function(wasT, nowT)
                if wasT and not nowT then
                    threatLostAt = tick()
                elseif not wasT and nowT then
                    -- Inimigo acabou de rebater de volta para voce: zera cooldown para nunca perder clash rapido!
                    lastParryTime = 0
                end
            end
        )
        isThreatSynced = rawget(lballSelf, "isTargettingLocalPlayer") == true
    end

    if fireballSelf then
        fireHook = installHook(fireballSelf,
            function(pos)
                local y = getBodyY(fireballSelf) or pos.Y
                capturedFirePos = Vector3new(pos.X, y, pos.Z)
            end,
            nil
        )
    end
end

local function stopTracker()
    if not trackerActive then return end
    trackerActive = false
    if renderHook then renderHook(); renderHook = nil end
    if fireHook   then fireHook();   fireHook   = nil end
    capturedPos     = nil
    capturedFirePos = nil
    isThreatSynced  = false
    if followerSphere then followerSphere:Destroy(); followerSphere = nil end
    if fireFollower   then fireFollower:Destroy();   fireFollower   = nil end
end

local followerConn   = nil
local function startFollowerLoop()
    if followerConn then followerConn:Disconnect() end
    followerConn = RunService.Heartbeat:Connect(function()
        if not trackerActive then return end
        if capturedPos and followerSphere then
            followerSphere = ensureFollower(followerSphere, "Ball")
            followerSphere.Position = capturedPos
        end
        if capturedFirePos and fireFollower then
            fireFollower = ensureFollower(fireFollower, "FireBall")
            fireFollower.Position = capturedFirePos
        end
    end)
end

-- =========================================================
--  DETECCAO DE PARTIDA ATIVA
-- =========================================================
local intermissionFrame = nil
task.spawn(function()
    local p = player or Players.LocalPlayer
    if not p then return end
    local hud = p.PlayerGui:WaitForChild("HUD", 30)
    if not hud then return end
    local holder = hud:WaitForChild("HolderBottom", 10)
    if not holder then return end
    intermissionFrame = holder:WaitForChild("IntermissionFrame", 10)
end)

local function isMatchActive()
    if not intermissionFrame then return true end
    return not intermissionFrame.Visible
end

-- =========================================================
--  SCAN LOOP
-- =========================================================
local function startScanLoop()
    if gcScanActive then return end
    gcScanActive = true
    task.spawn(function()
        while gcScanActive do
            if isMatchActive() then
                local foundDefault, foundFire = scanGC()
                local defaultValid = foundDefault ~= nil
                local fireValid    = foundFire ~= nil

                if defaultValid then
                    if not lballSelf then
                        lballSelf = foundDefault
                    elseif type(rawget(lballSelf, "buffer")) ~= "table" then
                        lballSelf = foundDefault
                    end
                else
                    lballSelf = nil
                end

                if fireValid then
                    if not fireballSelf then
                        fireballSelf = foundFire
                    elseif type(rawget(fireballSelf, "buffer")) ~= "table" then
                        capturedFirePos = nil
                        if fireHook then fireHook(); fireHook = nil end
                        fireballSelf = foundFire
                    end
                else
                    if fireballSelf then
                        capturedFirePos = nil
                        if fireHook then fireHook(); fireHook = nil end
                    end
                    fireballSelf = nil
                end

                if lballSelf and not trackerActive then
                    startTracker()
                elseif not lballSelf and trackerActive then
                    stopTracker()
                elseif trackerActive then
                    if fireballSelf and not fireHook then
                        fireFollower = ensureFollower(fireFollower, "FireBall")
                        fireHook = installHook(fireballSelf,
                            function(pos)
                                local y = getBodyY(fireballSelf) or pos.Y
                                capturedFirePos = Vector3new(pos.X, y, pos.Z)
                            end,
                            nil
                        )
                    end
                end
            else
                if trackerActive then
                    stopTracker()
                    lballSelf    = nil
                    fireballSelf = nil
                end
            end
            task.wait(0.5)
        end
    end)
end

-- =========================================================
--  CACHE DE SONS INIMIGOS
-- =========================================================
local cachedEnemySounds = {}

local function cacheCharacterSounds(char)
    for _, obj in ipairs(char:GetDescendants()) do
        if obj:IsA("Sound") then
            local n = string.lower(obj.Name):gsub("%s+", "")
            local delay = soundBlockDelays[n]
            if delay then cachedEnemySounds[obj] = delay end
        end
    end
    char.DescendantAdded:Connect(function(obj)
        if obj:IsA("Sound") then
            local n = string.lower(obj.Name):gsub("%s+", "")
            local delay = soundBlockDelays[n]
            if delay then cachedEnemySounds[obj] = delay end
        end
    end)
    char.DescendantRemoving:Connect(function(obj)
        if obj:IsA("Sound") then cachedEnemySounds[obj] = nil end
    end)
end

local function setupPlayerTracking(plr)
    if plr == player then return end
    if plr.Character then cacheCharacterSounds(plr.Character) end
    plr.CharacterAdded:Connect(function(char)
        for sound in pairs(cachedEnemySounds) do
            if not sound.Parent then cachedEnemySounds[sound] = nil end
        end
        cacheCharacterSounds(char)
    end)
end

for _, plr in ipairs(Players:GetPlayers()) do setupPlayerTracking(plr) end
Players.PlayerAdded:Connect(setupPlayerTracking)
Players.PlayerRemoving:Connect(function()
    for sound in pairs(cachedEnemySounds) do
        if not sound.Parent then cachedEnemySounds[sound] = nil end
    end
end)

-- =========================================================
--  ESTADO
-- =========================================================
local scriptEnabled          = true
local heartbeatConn          = nil
local humanoidRootPart       = nil
local ball                   = nil
local trackedBallType        = nil
local parryAllowedAt         = 0
local parryVisual            = nil
local previousBallPosition   = nil
local lastBallMovementVector = Vector3.zero
local parryBlockedUntil      = 0
local wasRecentlyBlocked     = false
local wasBlockedPreviously   = false
local fxModelDangerActive    = false
local lastFxBlockDelay       = 0
local lastEnemyEffectCheck   = 0
local ENEMY_EFFECT_CHECK_INTERVAL = 0.02 -- reage em 20ms para nao clicar antes do som/FX do Saito ou Gazo

-- =========================================================
--  HELPERS
-- =========================================================
local function IsAbilityActive()
    local hrp = humanoidRootPart
    if not hrp then return false end
    local dbb = hrp:FindFirstChild("DeflectBillboardGui")
    if not dbb then return false end
    local lbl = dbb:FindFirstChild("ActiveAbilityLabel")
    return lbl and lbl.Visible or false
end

local function IsThreatNow()
    if not lballSelf then return false end
    if not isThreatSynced and (tick() - threatLostAt) < THREAT_LOST_BLOCK_DUR then
        return false
    end
    return isThreatSynced
end

local function GetPingSeconds()
    local ok, pingMs = pcall(function()
        return Stats.Network.ServerStatsItem["Data Ping"]:GetValue()
    end)
    if ok and type(pingMs) == "number" and pingMs > 0 then
        return math_clamp(pingMs / 1000, 0.01, 0.30)
    end
    return 0.02
end

local function PerformParryAction()
    pcall(function() VirtualInputManager:SendMouseButtonEvent(0, 0, 0, true, game, 0) end)
    pcall(function() VirtualInputManager:SendMouseButtonEvent(0, 0, 0, false, game, 0) end)
end

local function UpdateOrCreateVisualizer(root, radius)
    if not SHOW_VISUAL_HITBOX then
        if parryVisual then parryVisual:Destroy(); parryVisual = nil end
        return
    end
    if not root then
        if parryVisual then parryVisual:Destroy(); parryVisual = nil end
        return
    end
    if not parryVisual then
        parryVisual              = Instance.new("Part")
        parryVisual.Shape        = Enum.PartType.Ball
        parryVisual.Material     = Enum.Material.ForceField
        parryVisual.Color        = VISUAL_HITBOX_COLOR
        parryVisual.Transparency = VISUAL_HITBOX_TRANSPARENCY
        parryVisual.Anchored     = true
        parryVisual.CanCollide   = false
        parryVisual.Parent       = Workspace
    end
    local d = radius * 2
    parryVisual.Size   = Vector3new(d, d, d)
    parryVisual.CFrame = root.CFrame
end

local function DestroyVisualizer()
    if parryVisual then parryVisual:Destroy(); parryVisual = nil end
end

-- =========================================================
--  FX WATCHER (BallOverlay + Paredes do Chao do Saito + Sons em Workspace.FX)
-- =========================================================
local function SetupFXModelWatcher()
    local function getFxDelay(inst)
        local exact = FX_BLOCK_DELAYS[inst.Name]
        if exact then return exact end
        local low = string.lower(inst.Name):gsub("%s+", "")
        if FX_BLOCK_DELAYS[low] then return FX_BLOCK_DELAYS[low] end
        if low:find("groundwall", 1, true) then return 0.60 end
        return nil
    end

    local function handle(inst)
        -- Tambem monitora sons de habilidades que nascem em Workspace.FX (ex: GroundWalls do Saito)
        if inst:IsA("Sound") then
            local n = string.lower(inst.Name):gsub("%s+", "")
            local sDelay = soundBlockDelays[n] or (n:find("groundwall", 1, true) and 0.60 or nil)
            if sDelay then
                cachedEnemySounds[inst] = sDelay
            end
            return
        end

        if inst:IsA("BasePart") or inst:IsA("Model") then
            local delay = getFxDelay(inst)
            if delay then
                fxModelDangerActive = true
                lastFxBlockDelay    = math_max(lastFxBlockDelay, delay)
            end
        end
    end

    local function handleRemove(inst)
        if inst:IsA("Sound") then
            cachedEnemySounds[inst] = nil
            return
        end
        if inst:IsA("BasePart") or inst:IsA("Model") then
            local delay = getFxDelay(inst)
            if delay then
                fxModelDangerActive = false
                lastFxBlockDelay    = 0
                if parryBlockedUntil > tick() + 0.15 then
                    parryBlockedUntil = tick()
                end
            end
        end
    end

    local function connectFolder(folder)
        folder.DescendantAdded:Connect(handle)
        folder.DescendantRemoving:Connect(handleRemove)
        for _, d in ipairs(folder:GetDescendants()) do handle(d) end
    end
    local fx = Workspace:FindFirstChild("FX")
    if fx then
        connectFolder(fx)
    else
        task.spawn(function()
            local ok, r = pcall(function() return Workspace:WaitForChild("FX", 30) end)
            if ok and r then connectFolder(r) end
        end)
    end
end

SetupFXModelWatcher()

-- =========================================================
--  AUTO PARRY LOOP
-- =========================================================
local function AutoParryLoop(deltaTime)
    if not scriptEnabled or deltaTime <= 0 then return end
    if not player then player = Players.LocalPlayer; if not player then return end end

    local char = player.Character
    local hrp  = char and char:FindFirstChild("HumanoidRootPart")
    if not hrp then DestroyVisualizer(); return end
    humanoidRootPart = hrp

    if IsAbilityActive() then return end

    local now      = tick()
    local isThreat = IsThreatNow()
    local justUnblocked = false

    local stillBlocked = (now < parryBlockedUntil and isThreat)
    if wasBlockedPreviously and not stillBlocked then
        justUnblocked = true
    end
    wasBlockedPreviously = stillBlocked

    if stillBlocked then DestroyVisualizer(); return end

    local enemySoundDetected = false
    local maxSoundDelay      = 0
    if isThreat and not wasRecentlyBlocked then
        if now - lastEnemyEffectCheck >= ENEMY_EFFECT_CHECK_INTERVAL then
            lastEnemyEffectCheck = now
            local myPos = hrp.Position
            for sound, delay in pairs(cachedEnemySounds) do
                if sound.Parent and sound.IsPlaying then
                    -- Ignora sons de inimigos muito longe (> 90 studs) lutando do outro lado do mapa
                    local srcPart = sound.Parent:IsA("BasePart") and sound.Parent
                        or (sound.Parent:IsA("Attachment") and sound.Parent.Parent and sound.Parent.Parent:IsA("BasePart") and sound.Parent.Parent)
                        or nil
                    if not srcPart or (srcPart.Position - myPos).Magnitude <= 90 then
                        enemySoundDetected = true
                        if delay > maxSoundDelay then maxSoundDelay = delay end
                        break
                    end
                end
            end
        end
    end

    local shouldBlock     = false
    local totalBlockDelay = 0
    if enemySoundDetected and maxSoundDelay > 0 then
        shouldBlock = true
        totalBlockDelay = math_max(totalBlockDelay, maxSoundDelay)
    end
    if fxModelDangerActive and lastFxBlockDelay > 0 then
        shouldBlock = true
        totalBlockDelay = math_max(totalBlockDelay, lastFxBlockDelay)
    end
    if isThreat and not wasRecentlyBlocked and shouldBlock and totalBlockDelay > 0 then
        parryBlockedUntil    = now + totalBlockDelay
        wasRecentlyBlocked   = true
        wasBlockedPreviously = true
        DestroyVisualizer()
        return
    end

    if not isThreat then
        wasRecentlyBlocked  = false
        fxModelDangerActive = false
        lastFxBlockDelay    = 0
    end

    if justUnblocked then
        -- NAO zera 'ball = nil' aqui! Zerar 'ball' disparava PARRY_DELAY_AFTER_BALL_SPAWN (+0.60s extras travado!)
        previousBallPosition   = nil
        lastBallMovementVector = Vector3.zero
        lastParryTime          = 0
        parryAllowedAt         = 0
    end

    local hrpPos = hrp.Position

    if capturedFirePos and (os_clock() - lastParryTime >= PARRY_COOLDOWN) then
        local fireDist = (hrpPos - capturedFirePos).Magnitude
        if fireDist <= FIREBALL_PARRY_RADIUS then
            PerformParryAction()
            lastParryTime = os_clock()
            return
        end
    end

    local primaryBall   = Workspace:FindFirstChild("Ball")
    local secondaryBall = Workspace:FindFirstChild("ToroBall")

    local newBall, newType
    if primaryBall and secondaryBall then
        local d1 = (primaryBall.Position - hrpPos).Magnitude
        local d2 = (secondaryBall.Position - hrpPos).Magnitude
        if d1 <= d2 then newBall = primaryBall; newType = "Normal"
        else newBall = secondaryBall; newType = "Toro" end
    elseif primaryBall then
        newBall = primaryBall; newType = "Normal"
    elseif secondaryBall then
        newBall = secondaryBall; newType = "Toro"
    else
        DestroyVisualizer()
        ball = nil; trackedBallType = nil; previousBallPosition = nil
        return
    end

    if ball ~= newBall then
        previousBallPosition = newBall.Position
        parryAllowedAt = os_clock() + PARRY_DELAY_AFTER_BALL_SPAWN
    end
    ball            = newBall
    trackedBallType = newType

    local ballPos  = ball.Position
    local hrpPosV  = hrp.Position
    local diffV    = hrpPosV - ballPos
    local distance = diffV.Magnitude

    local movementVector = Vector3.zero
    local ballSpeed      = 0
    if previousBallPosition then
        movementVector = ballPos - previousBallPosition
        local moved = movementVector.Magnitude
        if deltaTime > 1e-5 and moved / deltaTime < 5000 then
            ballSpeed = moved / deltaTime
        end
    end
    previousBallPosition = ballPos

    if ballSpeed < MIN_BALL_SPEED then
        local r = trackedBallType == "Toro" and TORO_BALL_FIXED_PARRY_RADIUS or BASE_PARRY_RADIUS
        UpdateOrCreateVisualizer(hrp, r); return
    end

    local parryRadius = BASE_PARRY_RADIUS
    if trackedBallType == "Toro" then
        parryRadius = TORO_BALL_FIXED_PARRY_RADIUS
    elseif ballSpeed >= MIN_SPEED_FOR_RADIUS_INCREASE then
        parryRadius = math_min(parryRadius + ballSpeed * currentRadiusIncreasePerSpeed, MAX_PARRY_RADIUS)
    end

    local isSharpCurve = false
    if ENABLE_CURVE_DETECTION and ballSpeed > MIN_SPEED_FOR_CURVE_DETECTION
       and lastBallMovementVector.Magnitude > 0 and movementVector.Magnitude > 0.001 then
        local cDir = movementVector.Unit
        local lDir = lastBallMovementVector.Unit
        if cDir.Magnitude > 0.99 and lDir.Magnitude > 0.99 then
            local angle = math_deg(math_acos(math_clamp(cDir:Dot(lDir), -1, 1)))
            isSharpCurve = angle > CURVE_ANGLE_THRESHOLD
        end
    end
    if movementVector.Magnitude > 0.001 then
        lastBallMovementVector = movementVector
    end

    UpdateOrCreateVisualizer(hrp, parryRadius)

    local isClashRange = (trackedBallType == "Normal" and isThreat and distance <= CLASH_SPAM_RADIUS)
    local activeCooldown = isClashRange and CLASH_COOLDOWN or PARRY_COOLDOWN
    if os_clock() - lastParryTime < activeCooldown then return end

    local shouldParry = false

    if trackedBallType == "Normal" then
        if isThreat then
            if distance <= parryRadius and not isSharpCurve then
                local okDir = true
                if ENABLE_DIRECTION_FILTER and movementVector.Magnitude > 0.01 then
                    local mvDir = movementVector.Unit
                    local toP   = diffV.Unit
                    if mvDir.Magnitude > 0.99 and toP.Magnitude > 0.99 then
                        okDir = mvDir:Dot(toP) > DIRECTION_DOT_THRESHOLD
                    else okDir = false end
                end
                if okDir then
                    if ENABLE_PREDICTION_FILTER and movementVector.Magnitude > 0.01 then
                        local pred = ballPos + movementVector * PREDICTION_FRAMES
                        if (hrpPosV - pred).Magnitude <= distance + PREDICTION_TOLERANCE then
                            shouldParry = true
                        end
                    else
                        shouldParry = true
                    end
                end
            end
            -- Em clash colado (<= 9.5 studs) com ameaca ativa, rebate SEM bloquear por curva brusca
            if not shouldParry and distance <= CLASH_SPAM_RADIUS then
                shouldParry = true
            end
        end

    elseif trackedBallType == "Toro" then
        if distance <= TORO_CLOSE_RADIUS then
            local okDir = true
            if ENABLE_DIRECTION_FILTER and movementVector.Magnitude > 0.01 then
                local mvDir = movementVector.Unit
                local toP   = diffV.Unit
                if mvDir.Magnitude > 0.99 and toP.Magnitude > 0.99 then
                    okDir = mvDir:Dot(toP) > DIRECTION_DOT_THRESHOLD * 0.5
                else okDir = false end
            end
            if okDir then shouldParry = true end
        elseif distance <= parryRadius then
            local okDir = true
            if ENABLE_DIRECTION_FILTER and movementVector.Magnitude > 0.01 then
                local mvDir = movementVector.Unit
                local toP   = diffV.Unit
                if mvDir.Magnitude > 0.99 and toP.Magnitude > 0.99 then
                    okDir = mvDir:Dot(toP) > DIRECTION_DOT_THRESHOLD
                else okDir = false end
            end
            if okDir then
                if ENABLE_PREDICTION_FILTER and movementVector.Magnitude > 0.01 then
                    local pred = ballPos + movementVector * PREDICTION_FRAMES
                    if (hrpPosV - pred).Magnitude <= distance + PREDICTION_TOLERANCE then
                        shouldParry = true
                    end
                else
                    shouldParry = true
                end
            end
        end
    end

    if shouldParry and os_clock() >= parryAllowedAt then
        PerformParryAction(isClashRange)
        lastParryTime = os_clock()
    end
end

-- =========================================================
--  TOGGLE — TECLA M
-- =========================================================
indicator.Visible = true

local inputConn = UserInputService.InputBegan:Connect(function(input, gp)
    if gp then return end
    if input.KeyCode == Enum.KeyCode.M then
        scriptEnabled = not scriptEnabled
        indicator.Visible = scriptEnabled
        if scriptEnabled then
            if not heartbeatConn or not heartbeatConn.Connected then
                ball = nil; trackedBallType = nil
                previousBallPosition = nil
                lastBallMovementVector = Vector3.zero
                heartbeatConn = RunService.Heartbeat:Connect(AutoParryLoop)
            end
        else
            if heartbeatConn then heartbeatConn:Disconnect() end
            heartbeatConn = nil; ball = nil
            trackedBallType = nil; previousBallPosition = nil
            DestroyVisualizer()
        end
    end
end)

-- =========================================================
--  ANTI-CRASH NO TELEPORTE + CLEANUP DE REEXECUCAO
--  Desfaz hookfunction e para getgc(true) ANTES do teleporte ou reexecucao
-- =========================================================
local teleportConn = nil
local function cleanupAll()
    scriptEnabled = false
    gcScanActive  = false
    pcall(stopTracker)
    if heartbeatConn then pcall(function() heartbeatConn:Disconnect() end); heartbeatConn = nil end
    if followerConn  then pcall(function() followerConn:Disconnect() end);  followerConn  = nil end
    if inputConn     then pcall(function() inputConn:Disconnect() end);     inputConn     = nil end
    if teleportConn  then pcall(function() teleportConn:Disconnect() end);  teleportConn  = nil end
    pcall(DestroyVisualizer)
end
env.__VHAGAR_CLEANUP = cleanupAll

pcall(function()
    teleportConn = player.OnTeleport:Connect(function(state)
        if state == Enum.TeleportState.Started or state == Enum.TeleportState.InProgress then
            cleanupAll()
        end
    end)
end)

startFollowerLoop()
startScanLoop()
heartbeatConn = RunService.Heartbeat:Connect(AutoParryLoop)
