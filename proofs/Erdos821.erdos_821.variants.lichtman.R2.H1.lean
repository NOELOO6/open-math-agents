import OMAReductions.R_Erdos821_erdos_821_variants_lichtman_R2

/-!
# Rational-exponent to real-power bridge for `Erdos821.erdos_821.variants.lichtman.R2.H1`

Converts the natural-number power inequality `n ^ a < Erdos821.g n ^ b` with
`71568 * b < 100000 * a` (`b > 0`) into `(n : ℝ) ^ ((a : ℝ) / (b : ℝ)) < (Erdos821.g n : ℝ)`
by taking positive `(1 / b)`-th real powers.
-/

theorem OMA.solution : OMA.R_Erdos821_erdos_821_variants_lichtman_R2.H1 := by
  rintro ⟨a, b, hb, hab, hinf⟩
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  refine ⟨(a : ℝ) / (b : ℝ), ?_, ?_⟩
  · rw [gt_iff_lt, lt_div_iff₀ hbR]
    have habR : (71568 : ℝ) * (b : ℝ) < (100000 : ℝ) * (a : ℝ) := by exact_mod_cast hab
    linarith
  · refine hinf.mono ?_
    intro n hn
    change n ^ a < Erdos821.g n ^ b at hn
    change (n : ℝ) ^ ((a : ℝ) / (b : ℝ)) < (Erdos821.g n : ℝ)
    have hnR : ((n : ℝ) ^ a) < ((Erdos821.g n : ℝ) ^ b) := by exact_mod_cast hn
    have hpow := Real.rpow_lt_rpow (pow_nonneg (Nat.cast_nonneg n) a) hnR (one_div_pos.mpr hbR)
    have hlhs : ((n : ℝ) ^ a) ^ ((1 : ℝ) / (b : ℝ)) = (n : ℝ) ^ ((a : ℝ) / (b : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n), mul_one_div]
    have hrhs : ((Erdos821.g n : ℝ) ^ b) ^ ((1 : ℝ) / (b : ℝ)) = (Erdos821.g n : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel hbR.ne',
        Real.rpow_one]
    rwa [hlhs, hrhs] at hpow
