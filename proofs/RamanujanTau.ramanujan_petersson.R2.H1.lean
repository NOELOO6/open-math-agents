import OMAReductions.R_RamanujanTau_ramanujan_petersson_R2

/-!
# Proof of `RamanujanTau.ramanujan_petersson.R2.H1`: integer square bound to real bound

Given `τ(p)^2 ≤ 4 p^11` in `ℤ` for every prime `p`, casting to `ℝ` yields
`|τ(p)|^2 = τ(p)^2 ≤ 4 p^11 = (2 p^(11/2))^2`. Since both `|τ(p)|` and `2 p^(11/2)`
are nonnegative, it follows that `|τ(p)| ≤ 2 p^(11/2)`.
-/

theorem OMA.solution : OMA.R_RamanujanTau_ramanujan_petersson_R2.H1 := by
  intro h p hp
  have hp_nonneg : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  have hsq : ((RamanujanTau.τ p : ℝ)) ^ 2 ≤ 4 * (p : ℝ) ^ (11 : ℕ) := by
    exact_mod_cast h p hp
  have hrhs_nonneg : (0 : ℝ) ≤ 2 * (p : ℝ) ^ ((11 : ℝ) / 2) := by positivity
  have hrhs_sq : (2 * (p : ℝ) ^ ((11 : ℝ) / 2)) ^ 2 = 4 * (p : ℝ) ^ (11 : ℕ) := by
    have hexp : ((11 : ℝ) / 2) * ((2 : ℕ) : ℝ) = ((11 : ℕ) : ℝ) := by norm_num
    rw [mul_pow, ← Real.rpow_natCast ((p : ℝ) ^ ((11 : ℝ) / 2)) 2,
      ← Real.rpow_mul hp_nonneg, hexp, Real.rpow_natCast]
    norm_num
  have habs_sq : |(RamanujanTau.τ p : ℝ)| ^ 2 ≤ (2 * (p : ℝ) ^ ((11 : ℝ) / 2)) ^ 2 := by
    rw [sq_abs, hrhs_sq]
    exact hsq
  have hgoal : |(RamanujanTau.τ p : ℝ)| ≤ 2 * (p : ℝ) ^ ((11 : ℝ) / 2) := by
    nlinarith [abs_nonneg (RamanujanTau.τ p : ℝ)]
  simpa using hgoal
