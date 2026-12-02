import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2_H2_R1_H2_R2

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2_H2_R1_H2_R2.H3 := by
  intro k N s hk hs hle
  have hmul : (2 * k - 1) * N + N = 2 * k * N := by
    calc
      (2 * k - 1) * N + N = (2 * k - 1 + 1) * N := by ring
      _ = 2 * k * N := by
        congr 1
        omega
  have h1 : 2 * k * s + N ≤ 2 * k * N := by omega
  have hNpos_nat : 0 < N := by
    by_contra h
    have hN0 : N = 0 := by omega
    rw [hN0, mul_zero] at hle
    have : 0 < 2 * k * s := Nat.mul_pos (by omega) hs
    omega
  have hsN : s < N := by
    have hlt : 2 * k * s < 2 * k * N := by omega
    have h2k : 0 < 2 * k := by omega
    exact (Nat.mul_lt_mul_left h2k).mp hlt
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos_nat
  have hk_pos : (0 : ℝ) < 2 * (k : ℝ) := by positivity
  have hcast : 2 * (k : ℝ) * (s : ℝ) + (N : ℝ) ≤ 2 * (k : ℝ) * (N : ℝ) := by
    exact_mod_cast h1
  refine ⟨hsN, ?_, ?_⟩
  · have hsub : (1 : ℝ) - (s : ℝ) / (N : ℝ) = ((N : ℝ) - (s : ℝ)) / (N : ℝ) := by
      field_simp
    rw [hsub, div_le_div_iff₀ hk_pos hN_pos]
    linarith
  · apply Real.log_pos
    rw [one_lt_div hs_pos]
    exact_mod_cast hsN
