import OMAReductions.R_oeis_a344845_R1

/-!
# Integer-square to real-square-root bridge for `oeis-a344845.R1.H1`

Converts `3 * m n ^ 2 < 4 * a n ^ 2` into `Real.sqrt (3 / 4) * (m n : ℝ) < (a n : ℝ)` for all `n ≥ 1`.
-/

theorem OMA.solution : OMA.R_oeis_a344845_R1.H1 := by
  intro hcore n hn
  have hR : (3 : ℝ) * (OMA.S_oeis_a344845.m n : ℝ) ^ 2 <
      4 * (OMA.S_oeis_a344845.a n : ℝ) ^ 2 := by
    exact_mod_cast hcore n hn
  have hsq : (Real.sqrt (3 / 4 : ℝ) * (OMA.S_oeis_a344845.m n : ℝ)) ^ 2 =
      (3 / 4 : ℝ) * (OMA.S_oeis_a344845.m n : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  have hlt : (Real.sqrt (3 / 4 : ℝ) * (OMA.S_oeis_a344845.m n : ℝ)) ^ 2 <
      (OMA.S_oeis_a344845.a n : ℝ) ^ 2 := by
    linarith
  by_contra hle
  push Not at hle
  have h1 : 0 ≤ Real.sqrt (3 / 4 : ℝ) * (OMA.S_oeis_a344845.m n : ℝ) := by positivity
  have h2 : 0 ≤ (OMA.S_oeis_a344845.a n : ℝ) := Nat.cast_nonneg _
  nlinarith [mul_nonneg (sub_nonneg.mpr hle) (add_nonneg h1 h2)]
