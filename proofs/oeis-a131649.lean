import OMAStatements.S_oeis_a131649

open OMA.S_oeis_a131649 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a131649.main := by
  let F : PowerSeries ℤ := PowerSeries.mk fun k => a (k+3)
  change F * (X-1)^3 = _
  have left : F * (X-1)^3 =
      F*X^3 - 3 • (F*X^2) + 3 • (F*X^1) - F := by
    simp only [nsmul_eq_mul]
    ring
  have right : (4 * (X-1)^3 + 2*X*((X-2)^2*X-4) : PowerSeries ℤ) =
      2 • X^4 - 4 • X^3 - 4 • X^2 + 4 • X^1 - 4 • X^0 := by
    simp only [nsmul_eq_mul]
    ring
  rw [left, right]
  ext n
  simp only [map_sub, map_add, map_nsmul, coeff_mul_X_pow', coeff_X_pow, F, coeff_mk]
  by_cases hn : n ≤ 5
  · interval_cases n <;> norm_num [a]
  · simp only [if_pos (show 3 ≤ n by omega), if_pos (show 2 ≤ n by omega),
      if_pos (show 1 ≤ n by omega), if_neg (show n ≠ 4 by omega),
      if_neg (show n ≠ 3 by omega), if_neg (show n ≠ 2 by omega),
      if_neg (show n ≠ 1 by omega), if_neg (show n ≠ 0 by omega)]
    simp [a, show n ≠ 0 by omega, show n - 3 + 3 = n by omega, show n - 2 + 3 = n+1 by omega,
      show n - 1 + 3 = n+2 by omega, show n ≠ 3 by omega, show n ≠ 4 by omega,
      show n+1 ≠ 3 by omega, show n+1 ≠ 4 by omega, show n+2 ≠ 3 by omega,
      show n+2 ≠ 4 by omega, show n+3 ≠ 3 by omega, show n+3 ≠ 4 by omega] <;> ring
