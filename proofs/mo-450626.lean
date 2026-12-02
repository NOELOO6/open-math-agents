import OMAStatements.S_mo_450626

/-!
# Proof of `mo-450626`

We prove that for i.i.d. `Exp(1)` random variables `X_0, X_1, ...` and any `s ≥ 0`, the recursively
defined score `score X s n ω n` converges almost surely as `n → ∞` to `log (1 + (exp s - 1) * exp 1) - s`.

- For `s = 0`, we have `0 < X k ω` for all `k` almost surely, so `score X 0 n ω n = 0` identically.
- For `s > 0`, by the Strong Law of Large Numbers (`ProbabilityTheory.strong_law_ae_real`) applied to
  the indicators `1_{X_i ≤ max q 0}` over all countably many rationals `q : ℚ`, on a full-measure
  event every empirical block average on `[⌊(j/M)n⌋, ⌊((j+1)/M)n⌋)` converges to `(1/M)(1 - exp(-q))`.
  Comparing `score` block-by-block with the exact ODE solution `y(t) = log (1 + (exp s - 1) * exp t) - s`
  via elementary inequalities derived solely from `Real.add_one_le_exp` and `Real.log_le_sub_one_of_pos`
  yields `|score X s n ω n - y 1| ≤ 8 / M` eventually for every sufficiently large `M`, hence convergence.
-/

namespace OMA.Proof_mo_450626

open Filter MeasureTheory ProbabilityTheory Topology

private lemma score_zero {Ω : Type*} (X : ℕ → Ω → ℝ) (s : ℝ) (n : ℕ) (ω : Ω) :
    OMA.S_mo_450626.score X s n ω 0 = 0 := rfl

private lemma score_succ {Ω : Type*} (X : ℕ → Ω → ℝ) (s : ℝ) (n : ℕ) (ω : Ω) (k : ℕ) :
    OMA.S_mo_450626.score X s n ω (k + 1) =
      OMA.S_mo_450626.score X s n ω k +
        (if X k ω ≤ s + OMA.S_mo_450626.score X s n ω k then (1 : ℝ) / (n : ℝ) else 0) := rfl

private lemma score_mono {Ω : Type*} (X : ℕ → Ω → ℝ) (s : ℝ) (n : ℕ) (ω : Ω)
    {k1 k2 : ℕ} (h : k1 ≤ k2) :
    OMA.S_mo_450626.score X s n ω k1 ≤ OMA.S_mo_450626.score X s n ω k2 := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih =>
    rw [score_succ]
    have hnn : (0 : ℝ) ≤ if X m ω ≤ s + OMA.S_mo_450626.score X s n ω m then (1 : ℝ) / (n : ℝ) else 0 := by
      split_ifs <;> positivity
    linarith

private lemma score_sub_le {Ω : Type*} (X : ℕ → Ω → ℝ) (s : ℝ) (n : ℕ) (ω : Ω)
    {k1 k2 : ℕ} (h : k1 ≤ k2) :
    OMA.S_mo_450626.score X s n ω k2 - OMA.S_mo_450626.score X s n ω k1 ≤
      ((k2 - k1 : ℕ) : ℝ) / (n : ℝ) := by
  induction h with
  | refl => simp
  | @step m hm ih =>
    rw [score_succ]
    have hstep : (if X m ω ≤ s + OMA.S_mo_450626.score X s n ω m then (1 : ℝ) / (n : ℝ) else 0) ≤
        (1 : ℝ) / (n : ℝ) := by
      split_ifs
      · exact le_rfl
      · positivity
    have hcast : ((m + 1 - k1 : ℕ) : ℝ) = ((m - k1 : ℕ) : ℝ) + 1 := by
      rw [Nat.sub_add_comm hm]
      push_cast
      ring
    rw [hcast, add_div]
    linarith

private lemma score_sub_eq_sum {Ω : Type*} (X : ℕ → Ω → ℝ) (s : ℝ) (n : ℕ) (ω : Ω)
    {k1 k2 : ℕ} (h : k1 ≤ k2) :
    OMA.S_mo_450626.score X s n ω k2 - OMA.S_mo_450626.score X s n ω k1 =
      ∑ i ∈ Finset.Ico k1 k2,
        (if X i ω ≤ s + OMA.S_mo_450626.score X s n ω i then (1 : ℝ) / (n : ℝ) else 0) := by
  induction h with
  | refl => simp
  | @step m hm ih =>
    rw [score_succ, Finset.sum_Ico_succ_top hm]
    linarith

private lemma score_sub_le_ind_sum {Ω : Type*} (X : ℕ → Ω → ℝ) (s : ℝ) (n : ℕ) (ω : Ω)
    {k1 k2 : ℕ} (h : k1 ≤ k2) (c : ℝ)
    (hc : ∀ i ∈ Finset.Ico k1 k2, s + OMA.S_mo_450626.score X s n ω i ≤ c) :
    OMA.S_mo_450626.score X s n ω k2 - OMA.S_mo_450626.score X s n ω k1 ≤
      (∑ i ∈ Finset.Ico k1 k2, if X i ω ≤ c then (1 : ℝ) else 0) / (n : ℝ) := by
  rw [score_sub_eq_sum X s n ω h, Finset.sum_div]
  apply Finset.sum_le_sum
  intro i hi
  have hle := hc i hi
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso; exact h2 (h1.trans hle)
  · positivity
  · simp

private lemma ind_sum_le_score_sub {Ω : Type*} (X : ℕ → Ω → ℝ) (s : ℝ) (n : ℕ) (ω : Ω)
    {k1 k2 : ℕ} (h : k1 ≤ k2) (c : ℝ)
    (hc : ∀ i ∈ Finset.Ico k1 k2, c ≤ s + OMA.S_mo_450626.score X s n ω i) :
    (∑ i ∈ Finset.Ico k1 k2, if X i ω ≤ c then (1 : ℝ) else 0) / (n : ℝ) ≤
      OMA.S_mo_450626.score X s n ω k2 - OMA.S_mo_450626.score X s n ω k1 := by
  rw [score_sub_eq_sum X s n ω h, Finset.sum_div]
  apply Finset.sum_le_sum
  intro i hi
  have hle := hc i hi
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso; exact h2 (h1.trans hle)
  · simp
  · simp

private lemma exp_lip_on_nonneg {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    (1 - Real.exp (-v)) - (1 - Real.exp (-u)) ≤ v - u := by
  have h1 : -(v - u) + 1 ≤ Real.exp (-(v - u)) := Real.add_one_le_exp (-(v - u))
  have h2 : 1 - Real.exp (-(v - u)) ≤ v - u := by linarith
  have h3 : 0 ≤ 1 - Real.exp (-(v - u)) := by
    have : Real.exp (-(v - u)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have h4 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h5 : Real.exp (-u) * (1 - Real.exp (-(v - u))) = Real.exp (-u) - Real.exp (-v) := by
    rw [mul_sub, mul_one, ← Real.exp_add]
    ring_nf
  have h6 : Real.exp (-u) * (1 - Real.exp (-(v - u))) ≤ 1 * (v - u) :=
    mul_le_mul h4 h2 h3 (by norm_num)
  linarith

private noncomputable def ySol (s t : ℝ) : ℝ :=
  Real.log (1 + (Real.exp s - 1) * Real.exp t) - s

private lemma ySol_zero (s : ℝ) : ySol s 0 = 0 := by
  unfold ySol
  simp [Real.log_exp]

private lemma ySol_nonneg {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) : 0 ≤ ySol s t := by
  unfold ySol
  have hA : 0 < Real.exp s - 1 := by
    have : 1 < Real.exp s := Real.one_lt_exp_iff.mpr hs
    linarith
  have h1 : 1 ≤ Real.exp t := Real.one_le_exp ht
  have hle : Real.exp s ≤ 1 + (Real.exp s - 1) * Real.exp t := by nlinarith only [hA, h1]
  have hlog := Real.log_le_log (Real.exp_pos s) hle
  rw [Real.log_exp] at hlog
  linarith

private lemma ySol_step_lower {s a h : ℝ} (hs : 0 < s) (_hh : 0 < h) :
    h * (1 - Real.exp (-(s + ySol s a))) ≤ ySol s (a + h) - ySol s a := by
  set u : ℝ := (Real.exp s - 1) * Real.exp a
  have hA : 0 < Real.exp s - 1 := by
    have : 1 < Real.exp s := Real.one_lt_exp_iff.mpr hs
    linarith
  have hu : 0 < u := mul_pos hA (Real.exp_pos a)
  have h1u : 0 < 1 + u := by linarith
  set p : ℝ := u / (1 + u)
  have hp_pos : 0 < p := div_pos hu h1u
  have hp_lt1 : p < 1 := (div_lt_one h1u).mpr (by linarith)
  have h1mp_pos : 0 < 1 - p := by linarith
  have he1 : (-p * h) + 1 ≤ Real.exp (-p * h) := Real.add_one_le_exp (-p * h)
  have he2 : (1 - p) * h + 1 ≤ Real.exp ((1 - p) * h) := Real.add_one_le_exp ((1 - p) * h)
  have hcomb : 1 ≤ (1 - p) * Real.exp (-p * h) + p * Real.exp ((1 - p) * h) := by
    have ha := mul_le_mul_of_nonneg_left he1 h1mp_pos.le
    have hb := mul_le_mul_of_nonneg_left he2 hp_pos.le
    have hsum : (1 - p) * ((-p * h) + 1) + p * ((1 - p) * h + 1) = 1 := by ring
    linarith
  have hmul := mul_le_mul_of_nonneg_left hcomb (Real.exp_pos (p * h)).le
  have hlhs : Real.exp (p * h) * ((1 - p) * Real.exp (-p * h) + p * Real.exp ((1 - p) * h)) =
      (1 - p) + p * Real.exp h := by
    rw [mul_add, ← mul_assoc, mul_comm (Real.exp (p * h)) (1 - p), mul_assoc, ← Real.exp_add,
      ← mul_assoc, mul_comm (Real.exp (p * h)) p, mul_assoc, ← Real.exp_add]
    have hzero : p * h + -p * h = 0 := by ring
    have hhh : p * h + (1 - p) * h = h := by ring
    rw [hzero, hhh, Real.exp_zero, mul_one]
  have hrhs_eq : (1 - p) + p * Real.exp h = (1 + u * Real.exp h) / (1 + u) := by
    simp only [p]
    field_simp [h1u.ne']
    ring
  have hexp_le : Real.exp (p * h) ≤ (1 + u * Real.exp h) / (1 + u) := by
    rw [mul_one, hlhs, hrhs_eq] at hmul
    exact hmul
  have hlog_le := Real.log_le_log (Real.exp_pos (p * h)) hexp_le
  rw [Real.log_exp] at hlog_le
  have hnum_pos : 0 < 1 + u * Real.exp h := by positivity
  have hdiff : ySol s (a + h) - ySol s a = Real.log ((1 + u * Real.exp h) / (1 + u)) := by
    unfold ySol
    rw [Real.log_div hnum_pos.ne' h1u.ne']
    have heq : 1 + (Real.exp s - 1) * Real.exp (a + h) = 1 + u * Real.exp h := by
      simp only [u, Real.exp_add]; ring
    rw [heq]
    ring
  have hp_eq : 1 - Real.exp (-(s + ySol s a)) = p := by
    have hsy : s + ySol s a = Real.log (1 + u) := by unfold ySol; ring
    rw [hsy, Real.exp_neg, Real.exp_log h1u]
    simp only [p]
    field_simp [h1u.ne']
    ring
  rw [hdiff, hp_eq, mul_comm]
  exact hlog_le

private lemma ySol_step_upper {s a h : ℝ} (hs : 0 < s) (hh : 0 < h) :
    ySol s (a + h) - ySol s a ≤ h * (1 - Real.exp (-(s + ySol s a + h))) := by
  set u : ℝ := (Real.exp s - 1) * Real.exp a
  have hA : 0 < Real.exp s - 1 := by
    have : 1 < Real.exp s := Real.one_lt_exp_iff.mpr hs
    linarith
  have hu : 0 < u := mul_pos hA (Real.exp_pos a)
  have h1u : 0 < 1 + u := by linarith
  have hnum_pos : 0 < 1 + u * Real.exp h := by positivity
  have hfrac_pos : 0 < (Real.exp (-h) + u) / (1 + u) := by positivity
  have hlog_le : Real.log ((Real.exp (-h) + u) / (1 + u)) ≤
      (Real.exp (-h) + u) / (1 + u) - 1 := Real.log_le_sub_one_of_pos hfrac_pos
  have hstep1 : (Real.exp (-h) + u) / (1 + u) - 1 = -(1 - Real.exp (-h)) / (1 + u) := by
    field_simp [h1u.ne']
    ring
  have hexph : h * Real.exp (-h) ≤ 1 - Real.exp (-h) := by
    have h1 := Real.add_one_le_exp h
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-h)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, add_mul, one_mul] at h2
    linarith only [h2]
  have hstep2 : -(1 - Real.exp (-h)) / (1 + u) ≤ -(h * Real.exp (-h)) / (1 + u) := by
    apply div_le_div_of_nonneg_right _ h1u.le
    linarith
  have hdiff : ySol s (a + h) - ySol s a = Real.log ((Real.exp (-h) + u) / (1 + u)) + h := by
    unfold ySol
    have hfac : (1 + (Real.exp s - 1) * Real.exp (a + h)) / (1 + u) =
        ((Real.exp (-h) + u) / (1 + u)) * Real.exp h := by
      have heq : 1 + (Real.exp s - 1) * Real.exp (a + h) = (Real.exp (-h) + u) * Real.exp h := by
        have h1 : Real.exp (-h) * Real.exp h = 1 := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        rw [add_mul, h1, Real.exp_add]
        simp only [u]
        ring
      rw [heq, mul_div_right_comm]
    have hpos1 : 0 < 1 + (Real.exp s - 1) * Real.exp (a + h) := by
      rw [show 1 + (Real.exp s - 1) * Real.exp (a + h) = 1 + u * Real.exp h by
        simp only [u, Real.exp_add]; ring]
      exact hnum_pos
    have hsub : Real.log (1 + (Real.exp s - 1) * Real.exp (a + h)) - Real.log (1 + u) =
        Real.log ((1 + (Real.exp s - 1) * Real.exp (a + h)) / (1 + u)) :=
      (Real.log_div hpos1.ne' h1u.ne').symm
    have hmul_log : Real.log (((Real.exp (-h) + u) / (1 + u)) * Real.exp h) =
        Real.log ((Real.exp (-h) + u) / (1 + u)) + h := by
      rw [Real.log_mul hfrac_pos.ne' (Real.exp_pos h).ne', Real.log_exp]
    have hcancel : Real.log (1 + (Real.exp s - 1) * Real.exp (a + h)) - s -
        (Real.log (1 + (Real.exp s - 1) * Real.exp a) - s) =
        Real.log (1 + (Real.exp s - 1) * Real.exp (a + h)) - Real.log (1 + u) := by
      simp only [u]; ring
    rw [hcancel, hsub, hfac, hmul_log]
  have hrhs : h * (1 - Real.exp (-(s + ySol s a + h))) = h - h * Real.exp (-h) / (1 + u) := by
    have hsy : -(s + ySol s a + h) = -Real.log (1 + u) + (-h) := by unfold ySol; ring
    rw [hsy, Real.exp_add, Real.exp_neg, Real.exp_log h1u]
    field_simp [h1u.ne']
  rw [hdiff, hrhs]
  have hstep2' : -(1 - Real.exp (-h)) / (1 + u) ≤ -(h * Real.exp (-h) / (1 + u)) := by
    rw [← neg_div]
    exact hstep2
  linarith only [hlog_le, hstep1, hstep2']

private lemma tendsto_prefix_scaled {f : ℕ → ℝ} {L : ℝ}
    (hf : Tendsto (fun N : ℕ => (∑ i ∈ Finset.range N, f i) / (N : ℝ)) atTop (nhds L))
    {M : ℕ} (hM : 0 < M) (k : ℕ) :
    Tendsto (fun n : ℕ => (∑ i ∈ Finset.range ((k * n) / M), f i) / (n : ℝ)) atTop
      (nhds (((k : ℝ) / (M : ℝ)) * L)) := by
  by_cases hk : k = 0
  · subst hk
    simp only [zero_mul, Nat.zero_div, Finset.range_zero, Finset.sum_empty, zero_div,
      Nat.cast_zero]
    exact tendsto_const_nhds
  · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
    have hdiv_atTop : Tendsto (fun n : ℕ => (k * n) / M) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro N
      refine ⟨M * N, fun n hn => ?_⟩
      rw [Nat.le_div_iff_mul_le hM]
      have : 1 * (M * N) ≤ k * n := Nat.mul_le_mul hkpos hn
      linarith
    have h1 : Tendsto (fun n : ℕ =>
        (∑ i ∈ Finset.range ((k * n) / M), f i) / (((k * n) / M : ℕ) : ℝ)) atTop (nhds L) :=
      hf.comp hdiv_atTop
    have h2 : Tendsto (fun n : ℕ => (((k * n) / M : ℕ) : ℝ) / (n : ℝ)) atTop
        (nhds ((k : ℝ) / (M : ℝ))) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N0, hN0⟩ := exists_nat_gt (1 / ε)
      refine ⟨max N0 1, fun n hn => ?_⟩
      have hn1 : 1 ≤ n := le_trans (le_max_right N0 1) hn
      have hnN0 : N0 ≤ n := le_trans (le_max_left N0 1) hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
      have hdm : M * ((k * n) / M) + (k * n) % M = k * n := Nat.div_add_mod (k * n) M
      have hmod_lt : (k * n) % M < M := Nat.mod_lt (k * n) hM
      have hdm_R : (M : ℝ) * (((k * n) / M : ℕ) : ℝ) + (((k * n) % M : ℕ) : ℝ) = (k : ℝ) * (n : ℝ) := by
        exact_mod_cast hdm
      have hmod_le_R : (((k * n) % M : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hmod_lt.le
      have hmod_nn_R : (0 : ℝ) ≤ (((k * n) % M : ℕ) : ℝ) := Nat.cast_nonneg _
      have hdiff_eq : (((k * n) / M : ℕ) : ℝ) / (n : ℝ) - (k : ℝ) / (M : ℝ) =
          -((((k * n) % M : ℕ) : ℝ) / ((M : ℝ) * (n : ℝ))) := by
        field_simp [hn_pos.ne', hM_pos.ne']
        linarith
      rw [Real.dist_eq, hdiff_eq, abs_neg, abs_of_nonneg (by positivity)]
      have hle1 : (((k * n) % M : ℕ) : ℝ) / ((M : ℝ) * (n : ℝ)) ≤ 1 / (n : ℝ) := by
        have : (((k * n) % M : ℕ) : ℝ) / ((M : ℝ) * (n : ℝ)) ≤ (M : ℝ) / ((M : ℝ) * (n : ℝ)) :=
          div_le_div_of_nonneg_right hmod_le_R (by positivity)
        have hrew : (M : ℝ) / ((M : ℝ) * (n : ℝ)) = 1 / (n : ℝ) := by
          field_simp [hM_pos.ne', hn_pos.ne']
        linarith
      have hlt_eps : 1 / (n : ℝ) < ε := by
        have h1 : 1 / ε < (n : ℝ) := hN0.trans_le (by exact_mod_cast hnN0)
        rw [div_lt_iff₀ hn_pos]
        have h2 := (div_lt_iff₀ hε).mp h1
        linarith
      exact hle1.trans_lt hlt_eps
    have hprod := h2.mul h1
    apply hprod.congr'
    filter_upwards [eventually_ge_atTop M] with n hn
    have hdiv_pos : 0 < (k * n) / M := by
      rw [Nat.div_pos_iff]
      refine ⟨hM, ?_⟩
      have : 1 * M ≤ k * n := Nat.mul_le_mul hkpos hn
      linarith
    have hdiv_ne : (((k * n) / M : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hdiv_pos.ne'
    field_simp [hdiv_ne]

private lemma tendsto_block_avg {f : ℕ → ℝ} {L : ℝ}
    (hf : Tendsto (fun N : ℕ => (∑ i ∈ Finset.range N, f i) / (N : ℝ)) atTop (nhds L))
    {M : ℕ} (hM : 0 < M) (j : ℕ) :
    Tendsto (fun n : ℕ =>
      (∑ i ∈ Finset.Ico ((j * n) / M) (((j + 1) * n) / M), f i) / (n : ℝ)) atTop
      (nhds ((1 / (M : ℝ)) * L)) := by
  have h1 := tendsto_prefix_scaled hf hM (j + 1)
  have h0 := tendsto_prefix_scaled hf hM j
  have hsub := h1.sub h0
  have hlim : (((j + 1 : ℕ) : ℝ) / (M : ℝ)) * L - ((j : ℝ) / (M : ℝ)) * L =
      (1 / (M : ℝ)) * L := by
    push_cast
    ring
  rw [hlim] at hsub
  apply hsub.congr
  intro n
  have hle : (j * n) / M ≤ ((j + 1) * n) / M :=
    Nat.div_le_div_right (Nat.mul_le_mul_right n (Nat.le_succ j))
  have hsum := Finset.sum_range_add_sum_Ico f hle
  rw [← sub_div]
  congr 1
  linarith

private lemma deterministic_convergence {Ω : Type*} (X : ℕ → Ω → ℝ) (ω : Ω)
    {s : ℝ} (hs : 0 < s)
    (hslln : ∀ q : ℚ, Tendsto
      (fun N : ℕ => (∑ i ∈ Finset.range N, if X i ω ≤ max (q : ℝ) 0 then (1 : ℝ) else 0) / (N : ℝ))
      atTop (nhds (1 - Real.exp (-max (q : ℝ) 0)))) :
    Tendsto (fun n : ℕ => OMA.S_mo_450626.score X s n ω n) atTop (nhds (ySol s 1)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M0, hM0⟩ := exists_nat_gt (max (8 / ε) (10 / s))
  set M : ℕ := max M0 1
  have hM_pos : 0 < M := lt_of_lt_of_le Nat.zero_lt_one (le_max_right M0 1)
  have hM_R_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  set h : ℝ := 1 / (M : ℝ)
  have hh_pos : 0 < h := by positivity
  have h8h_lt_eps : 8 * h < ε := by
    have h1 : 8 / ε < (M : ℝ) :=
      (le_max_left _ _).trans_lt (hM0.trans_le (by exact_mod_cast le_max_left M0 1))
    have h2 : 8 < ε * (M : ℝ) := by
      have := (div_lt_iff₀ hε).mp h1
      linarith
    simp only [h]
    rw [mul_one_div, div_lt_iff₀ hM_R_pos]
    linarith
  have h10h_lt_s : 10 * h < s := by
    have h1 : 10 / s < (M : ℝ) :=
      (le_max_right _ _).trans_lt (hM0.trans_le (by exact_mod_cast le_max_left M0 1))
    have h2 : 10 < s * (M : ℝ) := by
      have := (div_lt_iff₀ hs).mp h1
      linarith
    simp only [h]
    rw [mul_one_div, div_lt_iff₀ hM_R_pos]
    linarith
  let d : ℕ → ℝ := fun j => 4 * h * ((1 + h) ^ j - 1)
  have hd_le_8h : ∀ j ≤ M, d j ≤ 8 * h := by
    intro j hj
    have hpow_mono : (1 + h) ^ j ≤ (1 + h) ^ M :=
      pow_le_pow_right₀ (by linarith) hj
    have hpow_exp : (1 + h) ^ M ≤ Real.exp 1 := by
      have h1 : 1 + h ≤ Real.exp h := by linarith [Real.add_one_le_exp h]
      calc
        (1 + h) ^ M ≤ (Real.exp h) ^ M := pow_le_pow_left₀ (by linarith) h1 M
        _ = Real.exp ((M : ℝ) * h) := (Real.exp_nat_mul h M).symm
        _ = Real.exp 1 := by congr 1; simp only [h]; field_simp [hM_R_pos.ne']
    have hexp_lt3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have hsub : (1 + h) ^ j - 1 ≤ 2 := by linarith
    have : 4 * h * ((1 + h) ^ j - 1) ≤ 4 * h * 2 :=
      mul_le_mul_of_nonneg_left hsub (by positivity)
    linarith
  have hd_nonneg : ∀ j : ℕ, 0 ≤ d j := by
    intro j
    have h1 : (1 : ℝ) ≤ (1 + h) ^ j := one_le_pow₀ (by linarith only [hh_pos])
    simp only [d]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr h1)
  have hstep_ind : ∀ j ≤ M, ∀ᶠ n in atTop,
      |OMA.S_mo_450626.score X s n ω ((j * n) / M) - ySol s ((j : ℝ) * h)| ≤ d j := by
    intro j
    induction j with
    | zero =>
      intro _
      refine Eventually.of_forall fun n => ?_
      simp [score_zero, ySol_zero, d]
    | succ j ih =>
      intro hjM
      have hj_le : j ≤ M := by omega
      have hih := ih hj_le
      have hdj_le : d j ≤ 8 * h := hd_le_8h j hj_le
      have hdj_nn : 0 ≤ d j := hd_nonneg j
      have hyj_nn : 0 ≤ ySol s ((j : ℝ) * h) := ySol_nonneg hs (by positivity)
      -- Choose upper rational q_hi
      obtain ⟨qhi, hqhi_lo, hqhi_hi⟩ := exists_rat_btwn
        (show s + ySol s ((j : ℝ) * h) + d j + h < s + ySol s ((j : ℝ) * h) + d j + 2 * h by
          linarith only [hh_pos])
      have hqhi_pos : 0 < (qhi : ℝ) := by linarith only [hs, hyj_nn, hdj_nn, hh_pos, hqhi_lo]
      have hqhi_max : max (qhi : ℝ) 0 = (qhi : ℝ) := max_eq_left hqhi_pos.le
      -- Choose lower rational q_lo
      obtain ⟨qlo, hqlo_lo, hqlo_hi⟩ := exists_rat_btwn
        (show s + ySol s ((j : ℝ) * h) - d j - h < s + ySol s ((j : ℝ) * h) - d j by
          linarith only [hh_pos])
      have hqlo_pos : 0 < (qlo : ℝ) := by linarith only [h10h_lt_s, hyj_nn, hdj_le, hh_pos, hqlo_lo]
      have hqlo_max : max (qlo : ℝ) 0 = (qlo : ℝ) := max_eq_left hqlo_pos.le
      -- Block SLLN limits at qhi and qlo
      have hB_hi : Tendsto (fun n : ℕ =>
          (∑ i ∈ Finset.Ico ((j * n) / M) (((j + 1) * n) / M),
            if X i ω ≤ (qhi : ℝ) then (1 : ℝ) else 0) / (n : ℝ)) atTop
          (nhds (h * (1 - Real.exp (-(qhi : ℝ))))) := by
        simpa only [hqhi_max, h] using tendsto_block_avg (hslln qhi) hM_pos j
      have hB_lo : Tendsto (fun n : ℕ =>
          (∑ i ∈ Finset.Ico ((j * n) / M) (((j + 1) * n) / M),
            if X i ω ≤ (qlo : ℝ) then (1 : ℝ) else 0) / (n : ℝ)) atTop
          (nhds (h * (1 - Real.exp (-(qlo : ℝ))))) := by
        simpa only [hqlo_max, h] using tendsto_block_avg (hslln qlo) hM_pos j
      have hEv_hi : ∀ᶠ n in atTop,
          (∑ i ∈ Finset.Ico ((j * n) / M) (((j + 1) * n) / M),
            if X i ω ≤ (qhi : ℝ) then (1 : ℝ) else 0) / (n : ℝ) ≤
          h * (1 - Real.exp (-(qhi : ℝ))) + h ^ 2 := by
        have hlt := (tendsto_order.mp hB_hi).2 (h * (1 - Real.exp (-(qhi : ℝ))) + h ^ 2)
          (by linarith only [sq_pos_of_pos hh_pos])
        filter_upwards [hlt] with n hn using hn.le
      have hEv_lo : ∀ᶠ n in atTop,
          h * (1 - Real.exp (-(qlo : ℝ))) - h ^ 2 ≤
          (∑ i ∈ Finset.Ico ((j * n) / M) (((j + 1) * n) / M),
            if X i ω ≤ (qlo : ℝ) then (1 : ℝ) else 0) / (n : ℝ) := by
        have hgt := (tendsto_order.mp hB_lo).1 (h * (1 - Real.exp (-(qlo : ℝ))) - h ^ 2)
          (by linarith only [sq_pos_of_pos hh_pos])
        filter_upwards [hgt] with n hn using hn.le
      set gap : ℝ := (qhi : ℝ) - (s + ySol s ((j : ℝ) * h) + d j + h)
      have hgap_pos : 0 < gap := by dsimp only [gap]; linarith only [hqhi_lo]
      obtain ⟨N1, hN1⟩ := exists_nat_gt (1 / gap)
      have hEv_n : ∀ᶠ n : ℕ in atTop, 1 / (n : ℝ) < gap ∧ 0 < n := by
        filter_upwards [eventually_ge_atTop (max N1 1)] with n hn
        have hn1 : 1 ≤ n := le_trans (le_max_right N1 1) hn
        have hnN1 : N1 ≤ n := le_trans (le_max_left N1 1) hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        refine ⟨?_, by omega⟩
        rw [div_lt_iff₀ hn_pos]
        have h1 : 1 / gap < (n : ℝ) := hN1.trans_le (by exact_mod_cast hnN1)
        have h2 := (div_lt_iff₀ hgap_pos).mp h1
        linarith only [h2]
      filter_upwards [hih, hEv_hi, hEv_lo, hEv_n] with n hn_ih hn_hi hn_lo ⟨hn_gap, hn_pos_nat⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos_nat
      have hidx_le : (j * n) / M ≤ ((j + 1) * n) / M :=
        Nat.div_le_div_right (Nat.mul_le_mul_right n (Nat.le_succ j))
      have habs := abs_le.mp hn_ih
      have hblock_len : ((((j + 1) * n) / M - (j * n) / M : ℕ) : ℝ) / (n : ℝ) ≤ h + 1 / (n : ℝ) := by
        have h1 : M * (((j + 1) * n) / M) ≤ (j + 1) * n := Nat.mul_div_le ((j + 1) * n) M
        have h2 : j * n < M * ((j * n) / M) + M := by
          have := Nat.div_add_mod (j * n) M
          have := Nat.mod_lt (j * n) hM_pos
          omega
        have h3 : M * (((j + 1) * n) / M - (j * n) / M) ≤ n + M := by
          rw [Nat.mul_sub_left_distrib]
          have : (j + 1) * n = j * n + n := by ring
          omega
        have h3_R : (M : ℝ) * ((((j + 1) * n) / M - (j * n) / M : ℕ) : ℝ) ≤ (n : ℝ) + (M : ℝ) := by
          exact_mod_cast h3
        have hdiv := div_le_div_of_nonneg_right h3_R (show 0 ≤ (M : ℝ) * (n : ℝ) by positivity)
        have hl : (M : ℝ) * ((((j + 1) * n) / M - (j * n) / M : ℕ) : ℝ) / ((M : ℝ) * (n : ℝ)) =
            ((((j + 1) * n) / M - (j * n) / M : ℕ) : ℝ) / (n : ℝ) := by
          field_simp [hM_R_pos.ne', hn_pos.ne']
        have hr : ((n : ℝ) + (M : ℝ)) / ((M : ℝ) * (n : ℝ)) = h + 1 / (n : ℝ) := by
          simp only [h]
          field_simp [hM_R_pos.ne', hn_pos.ne']
        linarith only [hdiv, hl, hr]
      -- Upper bound on score at j + 1
      have hup_inc : OMA.S_mo_450626.score X s n ω (((j + 1) * n) / M) -
          OMA.S_mo_450626.score X s n ω ((j * n) / M) ≤
          h * (1 - Real.exp (-(qhi : ℝ))) + h ^ 2 := by
        refine (score_sub_le_ind_sum X s n ω hidx_le (qhi : ℝ) ?_).trans hn_hi
        intro i hi
        have hi_ge : (j * n) / M ≤ i := (Finset.mem_Ico.mp hi).1
        have hi_lt : i < ((j + 1) * n) / M := (Finset.mem_Ico.mp hi).2
        have hsc_le : OMA.S_mo_450626.score X s n ω i -
            OMA.S_mo_450626.score X s n ω ((j * n) / M) ≤
            ((((j + 1) * n) / M - (j * n) / M : ℕ) : ℝ) / (n : ℝ) := by
          have h1 := score_sub_le X s n ω hi_ge
          have h2 : ((i - (j * n) / M : ℕ) : ℝ) ≤ ((((j + 1) * n) / M - (j * n) / M : ℕ) : ℝ) := by
            exact_mod_cast (by omega : i - (j * n) / M ≤ ((j + 1) * n) / M - (j * n) / M)
          exact h1.trans (div_le_div_of_nonneg_right h2 hn_pos.le)
        dsimp only [gap] at hn_gap
        linarith only [habs.2, hsc_le, hblock_len, hn_gap]
      -- Lower bound on score at j + 1
      have hlo_inc : h * (1 - Real.exp (-(qlo : ℝ))) - h ^ 2 ≤
          OMA.S_mo_450626.score X s n ω (((j + 1) * n) / M) -
          OMA.S_mo_450626.score X s n ω ((j * n) / M) := by
        refine hn_lo.trans (ind_sum_le_score_sub X s n ω hidx_le (qlo : ℝ) ?_)
        intro i hi
        have hi_ge : (j * n) / M ≤ i := (Finset.mem_Ico.mp hi).1
        have hsc_ge := score_mono X s n ω hi_ge
        linarith only [habs.1, hsc_ge, hqlo_hi]
      -- Exact ODE step bounds
      have hy_lo := ySol_step_lower (a := (j : ℝ) * h) hs hh_pos
      have hy_hi := ySol_step_upper (a := (j : ℝ) * h) hs hh_pos
      have hcast_jh : ((j + 1 : ℕ) : ℝ) * h = (j : ℝ) * h + h := by push_cast; ring
      rw [← hcast_jh] at hy_lo hy_hi
      -- Lipschitz bounds on 1 - exp(-x)
      have hlip_hi : (1 - Real.exp (-(qhi : ℝ))) - (1 - Real.exp (-(s + ySol s ((j : ℝ) * h)))) ≤
          d j + 2 * h := by
        have h1 := exp_lip_on_nonneg (u := s + ySol s ((j : ℝ) * h)) (v := (qhi : ℝ))
          (by linarith only [hs, hyj_nn]) (by linarith only [hdj_nn, hh_pos, hqhi_lo])
        linarith only [h1, hqhi_hi]
      have hlip_lo : (1 - Real.exp (-(s + ySol s ((j : ℝ) * h) + h))) - (1 - Real.exp (-(qlo : ℝ))) ≤
          d j + 2 * h := by
        have h1 := exp_lip_on_nonneg (u := (qlo : ℝ)) (v := s + ySol s ((j : ℝ) * h) + h)
          hqlo_pos.le (by linarith only [hdj_nn, hh_pos, hqlo_hi])
        linarith only [h1, hqlo_lo]
      have hd_rec : d (j + 1) = (1 + h) * d j + 4 * h ^ 2 := by
        simp only [d, pow_succ]
        ring
      have hmul_hi : h * (1 - Real.exp (-(qhi : ℝ))) - h * (1 - Real.exp (-(s + ySol s ((j : ℝ) * h)))) ≤
          h * (d j + 2 * h) := by
        rw [← mul_sub]
        exact mul_le_mul_of_nonneg_left hlip_hi hh_pos.le
      have hmul_lo : h * (1 - Real.exp (-(s + ySol s ((j : ℝ) * h) + h))) - h * (1 - Real.exp (-(qlo : ℝ))) ≤
          h * (d j + 2 * h) := by
        rw [← mul_sub]
        exact mul_le_mul_of_nonneg_left hlip_lo hh_pos.le
      have hd_exp : d (j + 1) = d j + h * (d j + 2 * h) + 2 * h ^ 2 := by
        rw [hd_rec]; ring
      rw [abs_le]
      constructor
      · linarith only [habs.1, hlo_inc, hy_hi, hmul_lo, hd_exp, sq_nonneg h]
      · linarith only [habs.2, hup_inc, hy_lo, hmul_hi, hd_exp, sq_nonneg h]
  have hfinal := hstep_ind M le_rfl
  rw [eventually_atTop] at hfinal
  obtain ⟨N, hN⟩ := hfinal
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  have hidxM : (M * n) / M = n := Nat.mul_div_cancel_left n hM_pos
  have hMh : (M : ℝ) * h = 1 := by simp only [h]; field_simp [hM_R_pos.ne']
  rw [hidxM, hMh] at h1
  rw [Real.dist_eq]
  exact h1.trans_lt ((hd_le_8h M le_rfl).trans_lt h8h_lt_eps)

end OMA.Proof_mo_450626

theorem OMA.solution : type_of% @OMA.S_mo_450626.main := by
  intro Ω _ μ _ X hmeas hindep hident htail s hs
  by_cases hs0 : s = 0
  · subst hs0
    have hpos_each : ∀ k : ℕ, ∀ᵐ ω ∂μ, 0 < X k ω := by
      intro k
      rw [MeasureTheory.ae_iff]
      have hset : {ω | ¬ 0 < X k ω} = {ω | 0 < X k ω}ᶜ := rfl
      rw [hset]
      have hms : MeasurableSet {ω | (0 : ℝ) < X k ω} :=
        measurableSet_Ioi.preimage (hmeas k)
      rw [MeasureTheory.measure_compl hms (MeasureTheory.measure_ne_top μ _),
        MeasureTheory.measure_univ]
      have htr : (μ {ω | (0 : ℝ) < X k ω}).toReal = 1 := by
        simpa using htail k 0 le_rfl
      have hle1 : μ {ω | (0 : ℝ) < X k ω} ≤ 1 := MeasureTheory.prob_le_one
      have hne_top : μ {ω | (0 : ℝ) < X k ω} ≠ ⊤ := MeasureTheory.measure_ne_top μ _
      have heq1 : μ {ω | (0 : ℝ) < X k ω} = 1 := by
        rw [← ENNReal.ofReal_toReal hne_top, htr, ENNReal.ofReal_one]
      rw [heq1, tsub_self]
    have hpos_all : ∀ᵐ ω ∂μ, ∀ k : ℕ, 0 < X k ω := MeasureTheory.ae_all_iff.mpr hpos_each
    filter_upwards [hpos_all] with ω hω
    refine ⟨0, ?_⟩
    have hzero : ∀ n k : ℕ, OMA.S_mo_450626.score X 0 n ω k = 0 := by
      intro n k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [OMA.Proof_mo_450626.score_succ, ih, zero_add, zero_add]
        have hnot : ¬ (X k ω ≤ 0) := not_le.mpr (hω k)
        simp [hnot]
    simp only [hzero]
    exact tendsto_const_nhds
  · have hs_pos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
    have hslln_each : ∀ q : ℚ, ∀ᵐ ω ∂μ,
        Filter.Tendsto
          (fun N : ℕ =>
            (∑ i ∈ Finset.range N, if X i ω ≤ max (q : ℝ) 0 then (1 : ℝ) else 0) / (N : ℝ))
          Filter.atTop (nhds (1 - Real.exp (-max (q : ℝ) 0))) := by
      intro q
      set c : ℝ := max (q : ℝ) 0
      have hc : 0 ≤ c := le_max_right _ _
      let F : ℝ → ℝ := Set.indicator (Set.Iic c) 1
      have hF_meas : Measurable F := (measurable_indicator_const_iff 1).2 measurableSet_Iic
      let Y : ℕ → Ω → ℝ := fun k => F ∘ X k
      have hY_int : MeasureTheory.Integrable (Y 0) μ := by
        have hset_m : MeasurableSet (X 0 ⁻¹' Set.Iic c) := measurableSet_Iic.preimage (hmeas 0)
        have hY_eq : Y 0 = (X 0 ⁻¹' Set.Iic c).indicator (fun _ => (1 : ℝ)) := by
          ext ω
          change Set.indicator (Set.Iic c) 1 (X 0 ω) =
            Set.indicator (X 0 ⁻¹' Set.Iic c) (fun _ => (1 : ℝ)) ω
          by_cases h : X 0 ω ≤ c
          · rw [Set.indicator_of_mem (show X 0 ω ∈ Set.Iic c from h),
              Set.indicator_of_mem (show ω ∈ X 0 ⁻¹' Set.Iic c from h)]
            rfl
          · rw [Set.indicator_of_notMem (show X 0 ω ∉ Set.Iic c from h),
              Set.indicator_of_notMem (show ω ∉ X 0 ⁻¹' Set.Iic c from h)]
        rw [hY_eq]
        exact (MeasureTheory.integrable_const (1 : ℝ)).indicator hset_m
      have hY_indep : Pairwise (Function.onFun (fun f g => ProbabilityTheory.IndepFun f g μ) Y) :=
        fun i j hij => (hindep.indepFun hij).comp hF_meas hF_meas
      have hY_ident : ∀ i, ProbabilityTheory.IdentDistrib (Y i) (Y 0) μ μ :=
        fun i => (hident i).comp hF_meas
      have hae := ProbabilityTheory.strong_law_ae_real Y hY_int hY_indep hY_ident
      have hmean : ∫ ω, Y 0 ω ∂μ = 1 - Real.exp (-c) := by
        have hset_m : MeasurableSet (X 0 ⁻¹' Set.Iic c) := measurableSet_Iic.preimage (hmeas 0)
        have hY_eq : Y 0 = (X 0 ⁻¹' Set.Iic c).indicator 1 := by
          ext ω
          change Set.indicator (Set.Iic c) 1 (X 0 ω) = Set.indicator (X 0 ⁻¹' Set.Iic c) 1 ω
          by_cases h : X 0 ω ≤ c
          · rw [Set.indicator_of_mem (show X 0 ω ∈ Set.Iic c from h),
              Set.indicator_of_mem (show ω ∈ X 0 ⁻¹' Set.Iic c from h)]
            rfl
          · rw [Set.indicator_of_notMem (show X 0 ω ∉ Set.Iic c from h),
              Set.indicator_of_notMem (show ω ∉ X 0 ⁻¹' Set.Iic c from h)]
        rw [hY_eq, MeasureTheory.integral_indicator_one hset_m]
        change (μ {ω | X 0 ω ≤ c}).toReal = 1 - Real.exp (-c)
        have hcompl : {ω | X 0 ω ≤ c} = {ω | c < X 0 ω}ᶜ := by
          ext ω; simp [not_lt]
        have hgt_m : MeasurableSet {ω | c < X 0 ω} := measurableSet_Ioi.preimage (hmeas 0)
        rw [hcompl, MeasureTheory.measure_compl hgt_m (MeasureTheory.measure_ne_top μ _),
          MeasureTheory.measure_univ,
          ENNReal.toReal_sub_of_le MeasureTheory.prob_le_one ENNReal.one_ne_top,
          ENNReal.toReal_one, htail 0 c hc]
      rw [hmean] at hae
      filter_upwards [hae] with ω hω
      have heq_fn : (fun N : ℕ => (∑ i ∈ Finset.range N, Y i ω) / (N : ℝ)) =
          (fun N : ℕ => (∑ i ∈ Finset.range N, if X i ω ≤ c then (1 : ℝ) else 0) / (N : ℝ)) := by
        ext N
        refine congrArg (· / (N : ℝ)) (Finset.sum_congr rfl fun i _ => ?_)
        simp only [Y, F, Function.comp_apply, Set.indicator_apply, Set.mem_Iic, Pi.one_apply]
      rwa [heq_fn] at hω
    have hslln_all : ∀ᵐ ω ∂μ, ∀ q : ℚ,
        Filter.Tendsto
          (fun N : ℕ =>
            (∑ i ∈ Finset.range N, if X i ω ≤ max (q : ℝ) 0 then (1 : ℝ) else 0) / (N : ℝ))
          Filter.atTop (nhds (1 - Real.exp (-max (q : ℝ) 0))) :=
      MeasureTheory.ae_all_iff.mpr hslln_each
    filter_upwards [hslln_all] with ω hω
    exact ⟨OMA.Proof_mo_450626.ySol s 1, OMA.Proof_mo_450626.deterministic_convergence X ω hs_pos hω⟩
