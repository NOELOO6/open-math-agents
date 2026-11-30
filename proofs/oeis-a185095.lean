import OMAStatements.S_oeis_a185095

open OMA.S_oeis_a185095 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a185095.main) := by
  intro h
  have e := h.1 2 0 (by decide)
  norm_num [R, row, term, Finset.sum_range_succ, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.constantCoeff_inv] at e
  have c : PowerSeries.constantCoeff (2 : PowerSeries ℝ) = 2 := by
    change PowerSeries.constantCoeff ((2 : ℕ) : PowerSeries ℝ) = _
    rw [map_natCast]
    norm_num
  linarith
