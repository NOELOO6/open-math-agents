import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H3_R2_H1_R1_H1_R2
import Mathlib

/-!
# Proof of `Erdos142.erdos_142.variants.lower.R60.H3.R2.H1.R1.H1.R2.H2`

Dyadic rounding preserves stretched-exponential decay strong enough to beat
the reciprocal density.
-/

-- Credit: @NOELOO6

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R60_H3_R2_H1_R1_H1_R2.H2 := by
  intro K ε hK hε
  set B : ℝ := max (1 : ℝ) (Real.log (2 * K) + 2)
  have hB1 : (1 : ℝ) ≤ B := le_max_left _ _
  have hB_pos : (0 : ℝ) < B := lt_of_lt_of_le zero_lt_one hB1
  have hB_nonneg : (0 : ℝ) ≤ B := le_of_lt hB_pos
  have hB_log : Real.log (2 * K) + 2 ≤ B := le_max_right _ _
  obtain ⟨C, hC_gt⟩ := exists_nat_gt (max (max (1 : ℝ) (1 / ε)) (B ^ (1 / ε)))
  have hC1 : (1 : ℝ) < (C : ℝ) :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hC_gt
  have hC_pos : (0 : ℝ) < (C : ℝ) := lt_trans zero_lt_one hC1
  have hC_invε : 1 / ε < (C : ℝ) :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hC_gt
  have hCε : (1 : ℝ) ≤ (C : ℝ) * ε := by
    have hlt := (div_lt_iff₀ hε).mp hC_invε
    linarith
  have hC_rpow : B ≤ (C : ℝ) ^ ε := by
    have hlt : B ^ (1 / ε) < (C : ℝ) := lt_of_le_of_lt (le_max_right _ _) hC_gt
    have hr := Real.rpow_le_rpow (Real.rpow_nonneg hB_nonneg (1 / ε)) (le_of_lt hlt) (le_of_lt hε)
    rw [← Real.rpow_mul hB_nonneg, one_div_mul_cancel (ne_of_gt hε), Real.rpow_one] at hr
    exact hr
  refine ⟨C, ?_⟩
  intro N r hN hr hlog
  set m : ℕ := Nat.log 2 N + 1
  have hm_ge : N ≤ 2 ^ m := le_of_lt (Nat.lt_pow_succ_log_self (by norm_num) N)
  have hm_le_nat : 2 ^ m ≤ 2 * N := by
    have h1 : 2 ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 (Nat.ne_of_gt hN)
    dsimp [m]
    rw [pow_succ]
    omega
  have hm_le : (2 : ℝ) ^ m ≤ 2 * (N : ℝ) := by exact_mod_cast hm_le_nat
  refine ⟨m, hm_ge, ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hlogr_nonneg : 0 ≤ Real.log (r : ℝ) := Real.log_nonneg hr1
  have hlogN_le_m : Real.log (N : ℝ) ≤ (m : ℝ) := by
    have h1 : Real.log (N : ℝ) ≤ Real.log ((2 : ℝ) ^ m) :=
      Real.log_le_log hN_pos (by exact_mod_cast hm_ge)
    rw [Real.log_pow] at h1
    have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    nlinarith
  set u : ℝ := 1 + Real.log (r : ℝ)
  have hu1 : (1 : ℝ) ≤ u := by dsimp [u]; linarith
  have hu_nonneg : (0 : ℝ) ≤ u := by linarith
  have hCu_le_m : (C : ℝ) * u ^ C ≤ (m : ℝ) := le_trans hlog hlogN_le_m
  have hCu_rpow : (C : ℝ) ^ ε * u ≤ (m : ℝ) ^ ε := by
    have h1 := Real.rpow_le_rpow
      (mul_nonneg (le_of_lt hC_pos) (pow_nonneg hu_nonneg C)) hCu_le_m (le_of_lt hε)
    rw [Real.mul_rpow (le_of_lt hC_pos) (pow_nonneg hu_nonneg C),
        ← Real.rpow_natCast u C, ← Real.rpow_mul hu_nonneg] at h1
    have h2 : u ≤ u ^ ((C : ℝ) * ε) := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hu1 hCε
    exact le_trans (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg (le_of_lt hC_pos) ε)) h1
  have hlog_lt : Real.log (2 * K) + Real.log (r : ℝ) < (m : ℝ) ^ ε := by
    have hC_rpow_ge1 : (1 : ℝ) ≤ (C : ℝ) ^ ε := le_trans hB1 hC_rpow
    have hC_rpow_log : Real.log (2 * K) + 2 ≤ (C : ℝ) ^ ε := le_trans hB_log hC_rpow
    have hmul : (1 : ℝ) * Real.log (r : ℝ) ≤ (C : ℝ) ^ ε * Real.log (r : ℝ) :=
      mul_le_mul_of_nonneg_right hC_rpow_ge1 hlogr_nonneg
    have hsum : (C : ℝ) ^ ε * u = (C : ℝ) ^ ε + (C : ℝ) ^ ε * Real.log (r : ℝ) := by
      dsimp [u]; ring
    linarith
  have hlt : (2 * K) * (r : ℝ) < Real.exp ((m : ℝ) ^ ε) := by
    have hexp := Real.exp_lt_exp.mpr hlog_lt
    rw [Real.exp_add, Real.exp_log (by positivity : 0 < 2 * K), Real.exp_log hr_pos] at hexp
    exact hexp
  have hexp_neg_pos : 0 < Real.exp (-((m : ℝ) ^ ε)) := Real.exp_pos _
  calc
    (r : ℝ) * (K * (2 : ℝ) ^ m * Real.exp (-((m : ℝ) ^ ε)))
        ≤ (r : ℝ) * (K * (2 * (N : ℝ)) * Real.exp (-((m : ℝ) ^ ε))) := by
          apply mul_le_mul_of_nonneg_left _ (le_of_lt hr_pos)
          apply mul_le_mul_of_nonneg_right _ (le_of_lt hexp_neg_pos)
          exact mul_le_mul_of_nonneg_left hm_le (le_of_lt hK)
    _ = ((2 * K) * (r : ℝ)) * Real.exp (-((m : ℝ) ^ ε)) * (N : ℝ) := by ring
    _ < Real.exp ((m : ℝ) ^ ε) * Real.exp (-((m : ℝ) ^ ε)) * (N : ℝ) :=
          mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hlt hexp_neg_pos) hN_pos
    _ = (N : ℝ) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
