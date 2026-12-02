import OMAReductions.R_BurningNumberConjecture_burning_number_conjecture_R3

/-!
# Integer `Nat.sqrt` to real ceiling bridge for `BurningNumberConjecture.burning_number_conjecture.R3.H1`

Converts `burningNumber G ≤ Nat.sqrt (|V| - 1) + 1` into `burningNumber G ≤ ⌈Real.sqrt |V|⌉₊`
for every finite connected graph `G`, using `|V| ≥ 1` and `Nat.sqrt (|V| - 1) ^ 2 ≤ |V| - 1 < |V|`.
-/

theorem OMA.solution : OMA.R_BurningNumberConjecture_burning_number_conjecture_R3.H1 := by
  intro hcore V _ G hG
  refine le_trans (hcore G hG) ?_
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hG.nonempty
  set n : ℕ := Fintype.card V
  set s : ℕ := Nat.sqrt (n - 1)
  have hs2 : s ^ 2 < n := by
    have hsq : s * s ≤ n - 1 := Nat.sqrt_le (n - 1)
    rw [sq]
    omega
  have hs2R : (s : ℝ) ^ 2 < (n : ℝ) := by exact_mod_cast hs2
  apply Nat.succ_le_of_lt
  by_contra hle
  push Not at hle
  have hsqrt : Real.sqrt (n : ℝ) ≤ (s : ℝ) := Nat.ceil_le.mp hle
  have hsqle : (Real.sqrt (n : ℝ)) ^ 2 ≤ (s : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
  rw [Real.sq_sqrt (Nat.cast_nonneg n)] at hsqle
  linarith
