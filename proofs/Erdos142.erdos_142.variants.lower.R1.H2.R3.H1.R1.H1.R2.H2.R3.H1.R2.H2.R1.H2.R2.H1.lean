import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2_H2_R1_H2_R2

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2_H2_R1_H2_R2.H1 := by
  intro N s C B hC hB hs hsleN hlog
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hN_pos_nat : 0 < N := lt_of_lt_of_le hs hsleN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos_nat
  have hsleN_r : (s : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hsleN
  have hdiv : (1 : ℝ) ≤ (N : ℝ) / (s : ℝ) := (one_le_div hs_pos).mpr hsleN_r
  have hlog_nonneg : (0 : ℝ) ≤ Real.log ((N : ℝ) / (s : ℝ)) := Real.log_nonneg hdiv
  have hx : (2 : ℝ) ≤ 2 + Real.log ((N : ℝ) / (s : ℝ)) := by linarith
  have hpow : (2 : ℝ) ≤ (2 + Real.log ((N : ℝ) / (s : ℝ))) ^ B := by
    calc
      (2 : ℝ) = (2 : ℝ) ^ (1 : ℕ) := (pow_one _).symm
      _ ≤ (2 : ℝ) ^ B := pow_le_pow_right₀ (by norm_num) hB
      _ ≤ (2 + Real.log ((N : ℝ) / (s : ℝ))) ^ B := pow_le_pow_left₀ (by norm_num) hx B
  have h4 : (4 : ℝ) ≤ C * (2 + Real.log ((N : ℝ) / (s : ℝ))) ^ B := by nlinarith
  have h4log : (4 : ℝ) ≤ Real.log (N : ℝ) := h4.trans hlog
  have he1 : (2.7 : ℝ) ≤ Real.exp 1 := le_of_lt (lt_trans (by norm_num) Real.exp_one_gt_d9)
  have he4_eq : Real.exp (4 : ℝ) = (Real.exp 1) ^ (4 : ℕ) := by
    rw [← Real.exp_nat_mul]
    norm_num
  have he4_gt : (48 : ℝ) < Real.exp 4 := by
    rw [he4_eq]
    have h27 : (48 : ℝ) < (2.7 : ℝ) ^ (4 : ℕ) := by norm_num
    exact lt_of_lt_of_le h27 (pow_le_pow_left₀ (by norm_num) he1 4)
  have hN_ge_exp4 : Real.exp 4 ≤ (N : ℝ) := by
    rw [← Real.exp_log hN_pos]
    exact Real.exp_le_exp.mpr h4log
  have hN48_r : (48 : ℝ) < (N : ℝ) := lt_of_lt_of_le he4_gt hN_ge_exp4
  have hN48 : 48 ≤ N := by exact_mod_cast le_of_lt hN48_r
  refine ⟨hN48, ?_⟩
  have hq_pos_nat : 0 < N / 3 := by omega
  have hq_pos : (0 : ℝ) < ((N / 3 : ℕ) : ℝ) := Nat.cast_pos.mpr hq_pos_nat
  have hN_le_4q_nat : N ≤ 4 * (N / 3) := by omega
  have hN_le_4q : (N : ℝ) ≤ 4 * ((N / 3 : ℕ) : ℝ) := by exact_mod_cast hN_le_4q_nat
  have hN_le_mul : (N : ℝ) ≤ ((N / 3 : ℕ) : ℝ) * Real.exp 4 := by nlinarith
  have hlog_le : Real.log (N : ℝ) ≤ Real.log (((N / 3 : ℕ) : ℝ) * Real.exp 4) :=
    Real.log_le_log hN_pos hN_le_mul
  rw [Real.log_mul (ne_of_gt hq_pos) (ne_of_gt (Real.exp_pos 4)), Real.log_exp] at hlog_le
  linarith
