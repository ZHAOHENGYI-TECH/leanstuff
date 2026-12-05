/-!
# COMP2067 Task 2 Part B — Track 1: Autonomous Vehicles & Cyber-Physical Control
## Autonomous Emergency Braking (AEB): safe-distance invariant

This file formalizes the algorithm and theorem stated in Part 1:
  * `Safe`               : the safe-distance invariant  brakeDist v + m ≤ gap
  * `aebSpeed`           : the AEB rule (obey the driver, or override and brake)
  * `run_safe`           : Safe holds after any number of ticks
  * `step_no_collision`  : the car never moves further than the gap in one tick
  * `aeb_no_false_alarm` : AEB leaves safe driver requests unchanged

Core Lean 4 only (no Mathlib import needed).

Units in our model (chosen so every quantity is a natural number):
  * 1 tick           = 0.1 s
  * 1 distance unit  = 0.1 m
  * 1 speed unit     = 1 distance unit per tick = 1 m/s
  * full braking removes 1 speed unit per tick  = 10 m/s² (fixed rate)
Worst case assumed: the obstacle ahead is stationary.
-/

-- The car's state at one moment in time.
structure Car where   -- a record with two fields
  gap   : Nat         -- distance to the obstacle (distance units)
  speed : Nat         -- current speed v (distance units per tick)
deriving Repr         -- lets `#eval` print a `Car`

-- What the driver (human or computer) asks for this tick.
inductive Cmd where   -- exactly one of three commands
  | accel             -- speed up by 1
  | hold              -- keep the same speed
  | brake             -- slow down by 1

-- Braking distance: distance travelled while braking at the fixed rate from
-- speed `v` to a stop. Each tick speed drops by 1 and then the car moves at
-- the new speed, so the distance is (v-1) + (v-2) + ... + 1 + 0 = v(v-1)/2.
def brakeDist : Nat → Nat
  | 0     => 0                  -- already stopped: no distance needed
  | n + 1 => n + brakeDist n    -- move `n` this tick, then keep braking

-- Unfolding lemma: braking from `n + 1` = move `n`, then brake from `n`.
-- `rfl` works because this is literally the second line of `brakeDist`.
theorem brakeDist_succ (n : Nat) : brakeDist (n + 1) = n + brakeDist n := rfl

-- The requested speed `w` produced by the driver's command.
def requested (v : Nat) : Cmd → Nat
  | .accel => v + 1   -- accelerate: one unit faster
  | .hold  => v       -- hold: same speed
  | .brake => v - 1   -- brake: one unit slower (never below 0 for `Nat`)

-- THE SAFE-DISTANCE INVARIANT (Part 1): the car can always stop and still
-- keep a margin `m` to the obstacle.
def Safe (m : Nat) (s : Car) : Prop := brakeDist s.speed + m ≤ s.gap

-- THE AEB ALGORITHM (Part 1). Accept the requested speed `w` only if, after
-- moving `w` this tick, the car could still stop with margin `m`
-- (`w + brakeDist w + m ≤ gap`, which is `brakeDist (w + 1) + m ≤ gap`).
-- Otherwise override the driver and brake.
def aebSpeed (m g v : Nat) (c : Cmd) : Nat :=
  if brakeDist (requested v c + 1) + m ≤ g then requested v c  -- safe: obey driver
  else v - 1                                                   -- unsafe: emergency brake

-- One control tick: AEB chooses the new speed, then the car moves that far.
def step (m : Nat) (s : Car) (c : Cmd) : Car :=
  { gap   := s.gap - aebSpeed m s.gap s.speed c   -- gap shrinks by distance moved
    speed := aebSpeed m s.gap s.speed c }         -- new speed chosen by AEB

-- Run the controller over any sequence of driver commands.
def run (m : Nat) : Car → List Cmd → Car
  | s, []      => s                      -- no more ticks: state unchanged
  | s, c :: cs => run m (step m s c) cs  -- one tick, then the rest

/-! ### Lemma A: moving at an accepted speed keeps the car safe -/

theorem move_safe (m g w : Nat) (hw : brakeDist (w + 1) + m ≤ g) :
    w ≤ g ∧ brakeDist w + m ≤ g - w := by
  -- Rewrite `brakeDist (w + 1)` as `w + brakeDist w` in `hw`.
  rw [brakeDist_succ] at hw
  -- Now `hw : w + brakeDist w + m ≤ g`; both goals are linear arithmetic.
  exact ⟨by omega, by omega⟩

/-! ### Lemma B: if the car is safe, braking is always an accepted speed -/

theorem brake_ok (m g v : Nat) (h : brakeDist v + m ≤ g) :
    brakeDist (v - 1 + 1) + m ≤ g := by
  -- Split on whether the car is already stopped (v = 0) or moving (v = n + 1).
  cases v with
  | zero =>
    -- Stopped: `0 - 1 + 1 = 1`, and braking distance from 1 is 0.
    have h1 : brakeDist (0 - 1 + 1) = 0 := rfl
    -- Braking distance from 0 is also 0.
    have h0 : brakeDist 0 = 0 := rfl
    -- So the goal is `m ≤ g`, which follows from `h`.
    omega
  | succ n =>
    -- Moving: `n + 1 - 1 + 1` is just `n + 1`.
    have e : n + 1 - 1 + 1 = n + 1 := by omega
    -- Replace it in the goal.
    rw [e]
    -- The goal is now exactly the hypothesis `h`.
    exact h

/-! ### Theorem 1: one AEB tick never collides and preserves safety -/

theorem aeb_step_safe (m g v : Nat) (c : Cmd) (h : brakeDist v + m ≤ g) :
    aebSpeed m g v c ≤ g ∧
    brakeDist (aebSpeed m g v c) + m ≤ g - aebSpeed m g v c := by
  -- Expose the `if` inside the AEB rule.
  unfold aebSpeed
  -- Case split on the AEB check.
  by_cases hc : brakeDist (requested v c + 1) + m ≤ g
  · -- Check passed: simplify the `if` to the driver's requested speed.
    simp only [hc, ↓reduceIte]
    -- That speed is safe by Lemma A.
    exact move_safe m g (requested v c) hc
  · -- Check failed: simplify the `if` to the braking speed `v - 1`.
    simp only [hc, ↓reduceIte]
    -- Braking passes the check (Lemma B), so it is safe (Lemma A).
    exact move_safe m g (v - 1) (brake_ok m g v h)

-- No collision: the distance moved in one tick never exceeds the gap.
theorem step_no_collision (m : Nat) (s : Car) (c : Cmd) (h : Safe m s) :
    aebSpeed m s.gap s.speed c ≤ s.gap :=
  (aeb_step_safe m s.gap s.speed c h).1   -- first half of Theorem 1

-- Invariant preservation: a safe state steps to a safe state.
theorem step_safe (m : Nat) (s : Car) (c : Cmd) (h : Safe m s) :
    Safe m (step m s c) :=
  (aeb_step_safe m s.gap s.speed c h).2   -- second half of Theorem 1

/-! ### Theorem 2: safe after any number of ticks, whatever the driver does -/

theorem run_safe (m : Nat) (s : Car) (cmds : List Cmd) (h : Safe m s) :
    Safe m (run m s cmds) := by
  -- Induction on the list of commands, for every starting state `s`.
  induction cmds generalizing s with
  | nil =>
    -- No ticks: the state is unchanged, so it is still safe.
    exact h
  | cons c cs ih =>
    -- One safe tick (step_safe), then the induction hypothesis for the rest.
    exact ih (step m s c) (step_safe m s c h)

/-! ### Theorem 3: no false alarms (AEB does not brake when not needed) -/

theorem aeb_no_false_alarm (m g v : Nat) (c : Cmd)
    (hc : brakeDist (requested v c + 1) + m ≤ g) :
    aebSpeed m g v c = requested v c := by
  -- Expose the `if` inside the AEB rule.
  unfold aebSpeed
  -- The check passes, so the `if` simplifies to the driver's requested speed.
  simp only [hc, ↓reduceIte]

/-! ### Sanity checks (run, not proofs) -/

-- Gap 30 m, speed 10 m/s (36 km/h), margin 2 m.
-- The driver asks to accelerate for 0.5 s: the road is clear, so AEB stays quiet.
#eval run 20 ⟨300, 10⟩ (List.replicate 5 .accel)   -- { gap := 235, speed := 15 }

-- The driver keeps accelerating for 4 s: AEB overrides and stops exactly 2 m short.
#eval run 20 ⟨300, 10⟩ (List.replicate 40 .accel)  -- { gap := 20, speed := 0 }