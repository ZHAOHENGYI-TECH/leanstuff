open bool

def is_tt : bool → Prop
| ff := false
| tt := true

theorem not_thm : ∀ x : bool, ¬ (is_tt x) ↔ is_tt (bnot x) :=
begin
  assume x,
  -- Prove by case analysis on the boolean x
  cases x,
  -- Case 1: x = ff
  dsimp [is_tt],
  constructor,
  -- Forward direction: We must prove ¬false → true. 
  assume h,
  trivial,  -- The goal simplifies to true, closed by trivial
  -- Backward direction: We must prove true → ¬false.
  assume h,
  trivial,  -- The goal again simplifies to true
  -- Case 2: x = tt
  dsimp [is_tt],
  constructor,
  -- Forward direction: We must prove ¬true → false.
  assume h, 
  apply h,  -- h is a function (true → false); we apply it to a trivial proof of true
  trivial,  
  -- Backward direction: We must prove false → ¬true.
  assume h,
  cases h,  -- Since h is a proof of false, it eliminates the goal entirely
end

theorem or_thm : ∀ x y : bool, is_tt x ∨ is_tt y ↔ is_tt (x || y) :=
begin
  assume x y,
  cases x,
  -- Case 1: x = ff
  cases y,
  -- Case 1.1: x = ff, y = ff
  dsimp [is_tt],
  constructor,
  -- Forward direction: We have a proof of false ∨ false, and need to prove false
  assume h,
  cases h with hx hy; 
  contradiction, -- Both hx and hy are proofs of false, closing the goal
  -- Backward direction: We have a proof of false, need to prove false ∨ false
  assume h,
  cases h,      -- The hypothesis is false, so the goal is eliminated
  -- Case 1.2: x = ff, y = tt
  dsimp [is_tt],
  constructor,
  -- Forward direction: We have false ∨ true, need to prove true
  assume h,
  cases h with hx hy; 
  constructor,  -- Splits the goal into proving the components of the true OR
  -- Backward direction: We have true, need to prove false ∨ true
  assume h,
  right,        -- We explicitly choose the right side of the disjunction
  exact h,      -- h matches the required true proof
  -- Case 2: x = tt
  cases y,
  -- Case 2.1: x = tt, y = ff
  dsimp [is_tt],
  constructor,
  -- Forward direction: We have true ∨ false, need to prove true
  assume h,
  cases h with hx hy;
  constructor,  -- Splits the goal into proving the components of the true OR
  -- Backward direction: We have true, need to prove true ∨ false
  assume h,
  left,         -- We explicitly choose the left side of the disjunction
  exact h,
  -- Case 2.2: x = tt, y = tt
  dsimp [is_tt],
  constructor,
  -- Forward direction: We have true ∨ true, need to prove true
  assume h,
  cases h with hx hy;
  constructor,  -- Splits the goal into proving the components of the true OR
  -- Backward direction: We have true, need to prove true ∨ true
  assume h,
  left,         -- Choose the left side (right would also work)
  exact h,
end