import OMAReductions.R_opg_a_discrete_iteration_related_to_pierce_expansions_R1

/-!
# Binary-log to natural-log bridge for `opg-a-discrete-iteration-related-to-pierce-expansions.R1.H1`

Converts `pierceLength a b ≤ C * Nat.log 2 a ^ 2` into `(pierceLength a b : ℝ) ≤ (4 * C) * Real.log a ^ 2`
for `0 < b < a`, using `2 ^ Nat.log 2 a ≤ a` and `1 / 2 ≤ Real.log 2`.
-/

theorem OMA.solution : OMA.R_opg_a_discrete_iteration_related_to_pierce_expansions_R1.H1 := by
  rintro ⟨C, hC⟩
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have he1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
      rw [sq, ← Real.exp_add]
      norm_num
    have hexp : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hle := Real.log_le_log (Real.exp_pos (1 / 2 : ℝ)) hexp
    rwa [Real.log_exp] at hle
  refine ⟨4 * (C : ℝ), ?_⟩
  intro a b hb hba
  have ha0 : a ≠ 0 := by omega
  have hstep : (OMA.S_opg_a_discrete_iteration_related_to_pierce_expansions.pierceLength a b : ℝ) ≤
      (C : ℝ) * (Nat.log 2 a : ℝ) ^ 2 := by
    exact_mod_cast hC a b hb hba
  have hpow : (2 : ℝ) ^ Nat.log 2 a ≤ (a : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 ha0
  have hlogpow : (Nat.log 2 a : ℝ) * Real.log 2 ≤ Real.log (a : ℝ) := by
    have h := Real.log_le_log (by positivity) hpow
    rwa [Real.log_pow] at h
  have hlogle : (Nat.log 2 a : ℝ) ≤ 2 * Real.log (a : ℝ) := by
    have hnn : (0 : ℝ) ≤ (Nat.log 2 a : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hsqle : (Nat.log 2 a : ℝ) ^ 2 ≤ 4 * Real.log (a : ℝ) ^ 2 := by
    have hnn : (0 : ℝ) ≤ (Nat.log 2 a : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hCnn : (0 : ℝ) ≤ (C : ℝ) := Nat.cast_nonneg C
  nlinarith
