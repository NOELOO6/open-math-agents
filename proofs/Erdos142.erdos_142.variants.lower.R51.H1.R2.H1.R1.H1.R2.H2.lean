import OMAReductions.R_Erdos142_erdos_142_variants_lower_R51_H1_R2_H1_R1_H1_R2
import Mathlib

-- Credit: @NOELOO6

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R51_H1_R2_H1_R1_H1_R2.H2 := by
  intro c ε hc hε m
  obtain ⟨k, hk⟩ := exists_nat_gt (((m : ℝ) + 1) / ε)
  have hk_pos : (0 : ℝ) < (k : ℝ) := lt_trans (by positivity) hk
  have hkε : (m : ℝ) + 1 ≤ ε * (k : ℝ) := by
    have hlt : (m : ℝ) + 1 < (k : ℝ) * ε := (div_lt_iff₀ hε).mp hk
    linarith
  set C : ℝ := (c / (k : ℝ)) ^ k
  have hC_pos : 0 < C := pow_pos (div_pos hc hk_pos) k
  filter_upwards [Filter.eventually_ge_atTop (max (1 : ℝ) C⁻¹)] with x hx
  have hx1 : (1 : ℝ) ≤ x := le_trans (le_max_left _ _) hx
  have hx_pos : (0 : ℝ) < x := lt_of_lt_of_le zero_lt_one hx1
  have hx_nonneg : (0 : ℝ) ≤ x := le_of_lt hx_pos
  have hCx : (1 : ℝ) ≤ C * x := by
    have hinv : C⁻¹ ≤ x := le_trans (le_max_right _ _) hx
    have hmul := mul_le_mul_of_nonneg_left hinv (le_of_lt hC_pos)
    rwa [mul_inv_cancel₀ (ne_of_gt hC_pos)] at hmul
  have hexp_pos : 0 < Real.exp (c * x ^ ε) := Real.exp_pos _
  rw [neg_mul, Real.exp_neg, inv_mul_le_iff₀ hexp_pos, mul_one]
  set u : ℝ := (c / (k : ℝ)) * x ^ ε
  have hu_nonneg : 0 ≤ u :=
    mul_nonneg (div_nonneg (le_of_lt hc) (le_of_lt hk_pos)) (Real.rpow_nonneg hx_nonneg ε)
  have hu_le_exp : u ≤ Real.exp u := by
    linarith [Real.add_one_le_exp u]
  have huk_le : u ^ k ≤ Real.exp (c * x ^ ε) := by
    have hpow : u ^ k ≤ (Real.exp u) ^ k := pow_le_pow_left₀ hu_nonneg hu_le_exp k
    have hku : (k : ℝ) * u = c * x ^ ε := by
      dsimp [u]
      rw [← mul_assoc, mul_div_cancel₀ c (ne_of_gt hk_pos)]
    rwa [← Real.exp_nat_mul, hku] at hpow
  have huk_eq : u ^ k = C * x ^ (ε * (k : ℝ)) := by
    dsimp [u, C]
    rw [mul_pow, ← Real.rpow_natCast (x ^ ε) k, ← Real.rpow_mul hx_nonneg ε (k : ℝ)]
  have hpow_le : x ^ ((m : ℝ) + 1) ≤ x ^ (ε * (k : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hx1 hkε
  have hx_m1 : x ^ ((m : ℝ) + 1) = x ^ m * x := by
    rw [Real.rpow_add hx_pos, Real.rpow_natCast, Real.rpow_one]
  calc
    x ^ m = 1 * x ^ m := (one_mul _).symm
    _ ≤ (C * x) * x ^ m :=
      mul_le_mul_of_nonneg_right hCx (pow_nonneg hx_nonneg m)
    _ = C * (x ^ m * x) := by ring
    _ = C * x ^ ((m : ℝ) + 1) := by rw [hx_m1]
    _ ≤ C * x ^ (ε * (k : ℝ)) :=
      mul_le_mul_of_nonneg_left hpow_le (le_of_lt hC_pos)
    _ = u ^ k := huk_eq.symm
    _ ≤ Real.exp (c * x ^ ε) := huk_le
