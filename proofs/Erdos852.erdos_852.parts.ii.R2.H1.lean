import OMAReductions.R_Erdos852_erdos_852_parts_ii_R2

/-!
# Proof of `Erdos852.erdos_852.parts.ii.R2.H1`: binary-log integer core to real `ε log x` bound

Given `∀ j ≥ 1, ∃ X, ∀ x ≥ X, ∀ n < x, ∀ H, DistinctGapRun n H → j * H ≤ Nat.log 2 x`:
For any real `ε > 0`, pick `j : ℕ` with `4 / ε < j` (so `1 ≤ j`) and let `X` be the
corresponding threshold. For every real `x ≥ max X 3`, put `m = ⌈x⌉₊`. Then `X ≤ m`,
`m ≤ 2 * x`, and `2 ^ Nat.log 2 m ≤ m ≤ 2 * x`, which gives
`(Nat.log 2 m : ℝ) * Real.log 2 ≤ Real.log (2 * x) ≤ 2 * Real.log x`.
Since `1 / 2 < Real.log 2`, we obtain `(Nat.log 2 m : ℝ) ≤ 4 * Real.log x`, whence
`j * H ≤ 4 * Real.log x ≤ j * ε * Real.log x`, so `H ≤ ε * Real.log x`.
-/

theorem OMA.solution : OMA.R_Erdos852_erdos_852_parts_ii_R2.H1 := by
  intro hcore ε hε
  obtain ⟨j, hj⟩ := exists_nat_gt (4 / ε)
  have hjpos_real : (0 : ℝ) < (j : ℝ) := lt_trans (div_pos (by norm_num) hε) hj
  have hj1 : 1 ≤ j := by
    have : 0 < j := by exact_mod_cast hjpos_real
    omega
  obtain ⟨X, hX⟩ := hcore j hj1
  filter_upwards [Filter.eventually_ge_atTop (max (X : ℝ) 3)] with x hx
  have hxX : (X : ℝ) ≤ x := le_trans (le_max_left _ _) hx
  have hx3 : (3 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hxpos : (0 : ℝ) < x := by linarith
  intro n hnx H hrun
  set m : ℕ := ⌈x⌉₊
  have hxm : x ≤ (m : ℝ) := Nat.le_ceil x
  have hXm : X ≤ m := by
    have : (X : ℝ) ≤ (m : ℝ) := le_trans hxX hxm
    exact_mod_cast this
  have hnm : n < m := by
    have : (n : ℝ) < (m : ℝ) := lt_of_lt_of_le hnx hxm
    exact_mod_cast this
  have hm0 : m ≠ 0 := by
    have : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le hxpos hxm
    have hmpos : 0 < m := by exact_mod_cast this
    omega
  have hjH : j * H ≤ Nat.log 2 m := hX m hXm n hnm H hrun
  have hpow : (2 : ℝ) ^ Nat.log 2 m ≤ (m : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 hm0
  have hm2x : (m : ℝ) ≤ 2 * x := by
    have hlt : (m : ℝ) < x + 1 := Nat.ceil_lt_add_one hxpos.le
    linarith
  have hlog_ineq : (Nat.log 2 m : ℝ) * Real.log 2 ≤ 2 * Real.log x := by
    have h1 : Real.log ((2 : ℝ) ^ Nat.log 2 m) ≤ Real.log (2 * x) :=
      Real.log_le_log (by positivity) (le_trans hpow hm2x)
    rw [Real.log_pow, Real.log_mul (by norm_num) hxpos.ne'] at h1
    have hlog2_le : Real.log 2 ≤ Real.log x :=
      Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hhalf_lt_log2 : (1 / 2 : ℝ) < Real.log 2 := by
    have hexp_lt : Real.exp (1 / 2) < 2 := by
      have he1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
        rw [sq, ← Real.exp_add]
        norm_num
      nlinarith [Real.exp_pos (1 / 2)]
    have hlog := Real.log_lt_log (Real.exp_pos (1 / 2)) hexp_lt
    rwa [Real.log_exp] at hlog
  have hlog2_le_4 : (Nat.log 2 m : ℝ) ≤ 4 * Real.log x := by
    have hnn : (0 : ℝ) ≤ (Nat.log 2 m : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hjH_real : (j : ℝ) * (H : ℝ) ≤ (Nat.log 2 m : ℝ) := by exact_mod_cast hjH
  have hlogx_nonneg : (0 : ℝ) ≤ Real.log x := Real.log_nonneg (by linarith)
  have h4lt : (4 : ℝ) < (j : ℝ) * ε := (div_lt_iff₀ hε).mp hj
  have hmul : (j : ℝ) * (H : ℝ) ≤ (j : ℝ) * (ε * Real.log x) := by
    have h4le : 4 * Real.log x ≤ ((j : ℝ) * ε) * Real.log x :=
      mul_le_mul_of_nonneg_right h4lt.le hlogx_nonneg
    nlinarith
  exact le_of_mul_le_mul_left hmul hjpos_real
