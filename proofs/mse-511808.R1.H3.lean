import OMAReductions.R_mse_511808_R1

/-!
# Proof of `mse-511808.R1.H3` (Chebyshev and Mertens Lower Bound)

We prove that there exists `c > 0` such that for all sufficiently large `x : ℕ`,
`c * x / (log x)^2 ≤ π(x) * ∏_{2 < q ≤ (x+2)^(1/21), q prime} (1 - 1/(q - 1))`.

1. **Chebyshev lower bound**: From `Chebyshev.pi_ge` and `(x + 1)^2 ≤ 2^x` for `x ≥ 6`,
   `(log 2 / 2) * x / log x ≤ π(x)`.
2. **Mertens first-theorem upper bound**: From `∏_{p ≤ N} p^(N/p) ∣ N! ≤ N^N` and
   `Chebyshev.theta_le_log4_mul_x`, we get `S(N) := ∑_{p ≤ N} log p / p ≤ log N + log 4`.
3. **Abel summation + telescoping bound**: Summing by parts and using
   `1 - log k / log (k + 1) ≤ log (log (k + 1)) - log (log k)` yields
   `∑_{p ≤ N} 1 / p ≤ log (log N) + 5 - log (log 2)` for all `N ≥ 2`.
4. **Euler product lower bound**: For every prime `q ≥ 3`,
   `exp (-(1 / q + 4 / (q * (q - 1)))) ≤ 1 - 1 / (q - 1)`, and telescoping `4 / (k * (k - 1))`
   gives `∏_{q ∈ Q} (1 - 1 / (q - 1)) ≥ (exp (-9) * log 2) / log x`.
Multiplying (1) and (4) yields the desired bound for all `x ≥ 6`.
-/

namespace OMA.Proof_mse_511808_R1_H3

open Finset Filter

private lemma sq_succ_le_two_pow (n : ℕ) (hn : 6 ≤ n) : (n + 1) ^ 2 ≤ 2 ^ n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h6 : n = 5
    · subst h6; decide
    · have hih := ih (by omega)
      have hquad : (n + 2) ^ 2 ≤ 2 * (n + 1) ^ 2 := by nlinarith
      calc
        (n + 1 + 1) ^ 2 = (n + 2) ^ 2 := by ring
        _ ≤ 2 * (n + 1) ^ 2 := hquad
        _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 hih
        _ = 2 ^ (n + 1) := by rw [pow_succ']

private lemma chebyshev_lower (n : ℕ) (hn : 6 ≤ n) :
    (Real.log 2 / 2) * (n : ℝ) / Real.log (n : ℝ) ≤ (Nat.primeCounting n : ℝ) := by
  have hpi := Chebyshev.pi_ge n
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hpow : ((n : ℝ) + 1) ^ 2 ≤ (2 : ℝ) ^ n := by
    exact_mod_cast sq_succ_le_two_pow n hn
  have hlog_le : 2 * Real.log ((n : ℝ) + 1) ≤ (n : ℝ) * Real.log 2 := by
    have h1 := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at h1
    simpa using h1
  have hnum : (Real.log 2 / 2) * (n : ℝ) ≤ (n : ℝ) * Real.log 2 - Real.log ((n : ℝ) + 1) := by
    linarith
  calc
    (Real.log 2 / 2) * (n : ℝ) / Real.log (n : ℝ)
        ≤ ((n : ℝ) * Real.log 2 - Real.log ((n : ℝ) + 1)) / Real.log (n : ℝ) :=
      div_le_div_of_nonneg_right hnum hlogn.le
    _ ≤ (Nat.primeCounting n : ℝ) := hpi

private lemma pow_div_dvd_factorial (p N : ℕ) (hp : 0 < p) : p ^ (N / p) ∣ N.factorial := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.factorial_succ]
    by_cases hd : p ∣ N + 1
    · obtain ⟨k, hk⟩ := hd
      have hkpos : 0 < k := by
        rcases Nat.eq_zero_or_pos k with rfl | hpos
        · omega
        · exact hpos
      have hdiv : (N + 1) / p = N / p + 1 := by
        have h1 : (N + 1) / p = k := by rw [hk, Nat.mul_div_cancel_left _ hp]
        have h2 : N = p * (k - 1) + (p - 1) := by
          cases k with
          | zero => omega
          | succ k' =>
            simp only [Nat.add_sub_cancel]
            rw [Nat.mul_succ] at hk
            omega
        have h3 : N / p = k - 1 := by
          rw [h2, Nat.mul_add_div hp, Nat.div_eq_of_lt (by omega : p - 1 < p), add_zero]
        omega
      rw [hdiv, pow_succ']
      exact mul_dvd_mul ⟨k, hk⟩ ih
    · have hdiv : (N + 1) / p = N / p := by
        have hmod : N % p < p - 1 := by
          have hlt := Nat.mod_lt N hp
          by_contra hge
          have heq : N % p = p - 1 := by omega
          apply hd
          refine ⟨N / p + 1, ?_⟩
          have hdm := Nat.div_add_mod N p
          rw [Nat.mul_succ]
          omega
        have hN : N + 1 = p * (N / p) + (N % p + 1) := by
          have := Nat.div_add_mod N p
          omega
        rw [hN, Nat.mul_add_div hp, Nat.div_eq_of_lt (by omega : N % p + 1 < p), add_zero]
      rw [hdiv]
      exact dvd_mul_of_dvd_right ih (N + 1)

private noncomputable def S (N : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 0 N).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)

private noncomputable def R (N : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 0 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ)

private lemma S_le (N : ℕ) (hN : 1 ≤ N) : S N ≤ Real.log (N : ℝ) + Real.log 4 := by
  let P := (Finset.Icc 0 N).filter Nat.Prime
  have hprod_dvd : (∏ p ∈ P, p ^ (N / p)) ∣ N.factorial := by
    have hgen : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) → (∏ p ∈ s, p ^ (N / p)) ∣ N.factorial := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro hpr
        rw [Finset.prod_insert ha]
        have ha_p : a.Prime := hpr a (Finset.mem_insert_self a s)
        have hs_p : ∀ p ∈ s, p.Prime := fun p hp => hpr p (Finset.mem_insert_of_mem hp)
        have hcop : (a ^ (N / a)).Coprime (∏ p ∈ s, p ^ (N / p)) := by
          apply Nat.Coprime.prod_right
          intro p hp
          have hne : a ≠ p := fun h => ha (h ▸ hp)
          exact ((Nat.coprime_primes ha_p (hs_p p hp)).mpr hne).pow _ _
        exact hcop.mul_dvd_of_dvd_of_dvd (pow_div_dvd_factorial a N ha_p.pos) (ih hs_p)
    exact hgen P (fun p hp => (Finset.mem_filter.mp hp).2)
  have hprod_le : (∏ p ∈ P, p ^ (N / p)) ≤ N ^ N :=
    (Nat.le_of_dvd (Nat.factorial_pos N) hprod_dvd).trans (Nat.factorial_le_pow N)
  have hprod_pos : (0 : ℝ) < (∏ p ∈ P, (p : ℝ) ^ (N / p)) := by
    apply Finset.prod_pos
    intro p hp
    have : 0 < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.pos
    positivity
  have hprod_le_R : (∏ p ∈ P, (p : ℝ) ^ (N / p)) ≤ (N : ℝ) ^ N := by
    exact_mod_cast hprod_le
  have hlog_le : ∑ p ∈ P, ((N / p : ℕ) : ℝ) * Real.log (p : ℝ) ≤ (N : ℝ) * Real.log (N : ℝ) := by
    have h1 := Real.log_le_log hprod_pos hprod_le_R
    rw [Real.log_prod (fun p hp => by
      have : (p : ℝ) ≠ 0 := by exact_mod_cast (Finset.mem_filter.mp hp).2.ne_zero
      positivity)] at h1
    simp only [Real.log_pow] at h1
    exact h1
  have hfloor : ∀ p ∈ P, ((N : ℝ) / (p : ℝ) - 1) * Real.log (p : ℝ) ≤
      ((N / p : ℕ) : ℝ) * Real.log (p : ℝ) := by
    intro p hp
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp_prime.one_le)
    have hnat : N ≤ p * (N / p + 1) := by
      have hdm := Nat.div_add_mod N p
      have hml := Nat.mod_lt N hp_prime.pos
      rw [Nat.mul_succ]
      omega
    have hreal : (N : ℝ) ≤ (p : ℝ) * (((N / p : ℕ) : ℝ) + 1) := by exact_mod_cast hnat
    have hdiv : (N : ℝ) / (p : ℝ) - 1 ≤ ((N / p : ℕ) : ℝ) := by
      have := (div_le_iff₀ hp_pos).mpr (by linarith : (N : ℝ) ≤ (((N / p : ℕ) : ℝ) + 1) * (p : ℝ))
      linarith
    exact mul_le_mul_of_nonneg_right hdiv hlog_nn
  have hsum_ge : (N : ℝ) * S N - ∑ p ∈ P, Real.log (p : ℝ) ≤
      ∑ p ∈ P, ((N / p : ℕ) : ℝ) * Real.log (p : ℝ) := by
    have h1 := Finset.sum_le_sum hfloor
    have hrew : ∑ p ∈ P, ((N : ℝ) / (p : ℝ) - 1) * Real.log (p : ℝ) =
        (N : ℝ) * S N - ∑ p ∈ P, Real.log (p : ℝ) := by
      simp only [sub_mul, one_mul, Finset.sum_sub_distrib, S, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro p _
      ring
    linarith
  have htheta : ∑ p ∈ P, Real.log (p : ℝ) ≤ Real.log 4 * (N : ℝ) := by
    have heq : Chebyshev.theta (N : ℝ) = ∑ p ∈ P, Real.log (p : ℝ) := by
      rw [Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast]
    rw [← heq]
    exact Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg N)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hmul : (N : ℝ) * S N ≤ (N : ℝ) * (Real.log (N : ℝ) + Real.log 4) := by linarith
  exact le_of_mul_le_mul_left hmul hNpos

private lemma S_succ_sub (k : ℕ) :
    S (k + 1) - S k = if (k + 1).Prime then Real.log ((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) else 0 := by
  unfold S
  have hIcc : Finset.Icc 0 (k + 1) = insert (k + 1) (Finset.Icc 0 k) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : k + 1 ∉ Finset.Icc 0 k := by simp
  rw [hIcc, Finset.filter_insert]
  split_ifs with hp
  · rw [Finset.sum_insert (fun h => hnotmem (Finset.mem_filter.mp h).1)]
    ring
  · ring

private lemma R_succ_sub (k : ℕ) :
    R (k + 1) - R k = if (k + 1).Prime then (1 : ℝ) / ((k + 1 : ℕ) : ℝ) else 0 := by
  unfold R
  have hIcc : Finset.Icc 0 (k + 1) = insert (k + 1) (Finset.Icc 0 k) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : k + 1 ∉ Finset.Icc 0 k := by simp
  rw [hIcc, Finset.filter_insert]
  split_ifs with hp
  · rw [Finset.sum_insert (fun h => hnotmem (Finset.mem_filter.mp h).1)]
    ring
  · ring

private lemma R_succ_sub_eq_S (k : ℕ) (hk : 1 ≤ k) :
    R (k + 1) - R k = (S (k + 1) - S k) / Real.log ((k + 1 : ℕ) : ℝ) := by
  rw [R_succ_sub, S_succ_sub]
  have hlog_ne : Real.log ((k + 1 : ℕ) : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (by omega : 1 < k + 1))).ne'
  split_ifs
  · field_simp [hlog_ne]
  · simp

private lemma R_abel (N : ℕ) (hN : 2 ≤ N) :
    R N = S N / Real.log (N : ℝ) +
      ∑ k ∈ Finset.Ico 2 N, S k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by
  induction N with
  | zero => omega
  | succ N ih =>
    by_cases h2 : N = 1
    · subst h2
      have hIco : Finset.Ico 2 2 = ∅ := by decide
      rw [hIco, Finset.sum_empty, add_zero]
      have hfilt : (Finset.Icc 0 2).filter Nat.Prime = {2} := by decide
      unfold R S
      rw [hfilt, Finset.sum_singleton, Finset.sum_singleton]
      have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
      have h2cast : ((1 + 1 : ℕ) : ℝ) = 2 := by norm_num
      rw [h2cast]
      field_simp [hlog2]
    · have hN2 : 2 ≤ N := by omega
      have hih := ih hN2
      have hstep := R_succ_sub_eq_S N (by omega)
      rw [Finset.sum_Ico_succ_top hN2]
      have hRN1 : R (N + 1) = R N + (S (N + 1) - S N) / Real.log ((N + 1 : ℕ) : ℝ) := by
        linarith
      rw [hRN1, hih]
      ring

private lemma telescope_Ico (f : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (f (k + 1) - f k) = f b - f a := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0; simp
  | succ b ih =>
    by_cases heq : a = b + 1
    · subst heq; simp
    · rw [Finset.sum_Ico_succ_top (by omega), ih (by omega)]
      ring

private lemma R_le (N : ℕ) (hN : 2 ≤ N) :
    R N ≤ Real.log (Real.log (N : ℝ)) + (5 - Real.log (Real.log 2)) := by
  rw [R_abel N hN]
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log (2 : ℝ) := by
    have : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [this, Real.log_pow]
    norm_num
  have hlogN_ge : Real.log (2 : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hN)
  have hlogN_pos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le hlog2_pos hlogN_ge
  have hfirst : S N / Real.log (N : ℝ) ≤ 3 := by
    have hSN := S_le N (by omega)
    have h1 : S N / Real.log (N : ℝ) ≤ (Real.log (N : ℝ) + Real.log 4) / Real.log (N : ℝ) :=
      div_le_div_of_nonneg_right hSN hlogN_pos.le
    have h2 : Real.log 4 / Real.log (N : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hlogN_pos, hlog4]
      linarith
    have h3 : (Real.log (N : ℝ) + Real.log 4) / Real.log (N : ℝ) =
        1 + Real.log 4 / Real.log (N : ℝ) := by
      rw [add_div, div_self hlogN_pos.ne']
    linarith
  have hterm : ∀ k ∈ Finset.Ico 2 N,
      S k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) ≤
        (Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ))) +
        Real.log 4 * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by
    intro k hk
    have hk2 : 2 ≤ k := (Finset.mem_Ico.mp hk).1
    have hv : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
    have hu : 0 < Real.log ((k + 1 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < k + 1))
    have hvu : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < k)) (by exact_mod_cast (by omega : k ≤ k + 1))
    have hdiff_nn : 0 ≤ 1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ) := by
      have : 1 / Real.log ((k + 1 : ℕ) : ℝ) ≤ 1 / Real.log (k : ℝ) :=
        one_div_le_one_div_of_le hv hvu
      linarith
    have hSk := S_le k (by omega)
    have hmul := mul_le_mul_of_nonneg_right hSk hdiff_nn
    have hlog_ineq : Real.log (k : ℝ) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) ≤
        Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ)) := by
      have hsimp : Real.log (k : ℝ) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) =
          1 - Real.log (k : ℝ) / Real.log ((k + 1 : ℕ) : ℝ) := by
        field_simp [hv.ne', hu.ne']
      rw [hsimp]
      have hl := Real.log_le_sub_one_of_pos (div_pos hv hu)
      rw [Real.log_div hv.ne' hu.ne'] at hl
      linarith
    linarith
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have htel1 : ∑ k ∈ Finset.Ico 2 N,
      (Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ))) =
      Real.log (Real.log (N : ℝ)) - Real.log (Real.log 2) := by
    simpa using telescope_Ico (fun m => Real.log (Real.log (m : ℝ))) 2 N hN
  have htel2 : ∑ k ∈ Finset.Ico 2 N, (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) =
      1 / Real.log 2 - 1 / Real.log (N : ℝ) := by
    have h := telescope_Ico (fun m => -(1 / Real.log (m : ℝ))) 2 N hN
    have hcongr : ∑ k ∈ Finset.Ico 2 N, (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) =
        ∑ k ∈ Finset.Ico 2 N, (-(1 / Real.log ((k + 1 : ℕ) : ℝ)) - -(1 / Real.log (k : ℝ))) := by
      apply Finset.sum_congr rfl; intro k _; ring
    rw [hcongr, h]
    simp only [Nat.cast_ofNat]
    ring
  have hsecond : Real.log 4 * (1 / Real.log 2 - 1 / Real.log (N : ℝ)) ≤ 2 := by
    have hinv_pos : 0 ≤ 1 / Real.log (N : ℝ) := by positivity
    rw [hlog4]
    have hmul1 : 2 * Real.log 2 * (1 / Real.log 2) = 2 := by field_simp [hlog2_pos.ne']
    have hmul2 : 0 ≤ 2 * Real.log 2 * (1 / Real.log (N : ℝ)) := by positivity
    nlinarith
  rw [htel1, htel2] at hsum
  linarith

private lemma exp_le_one_sub_inv_pred (q : ℕ) (hq : 3 ≤ q) :
    Real.exp (-((1 : ℝ) / (q : ℝ) + 4 / ((q : ℝ) * ((q : ℝ) - 1)))) ≤
      1 - 1 / ((q : ℝ) - 1) := by
  have hr : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hr0 : (0 : ℝ) < (q : ℝ) := by linarith
  have hr1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hprod_ge : 1 ≤ (1 - 1 / ((q : ℝ) - 1)) * (1 + (1 / (q : ℝ) + 4 / ((q : ℝ) * ((q : ℝ) - 1)))) := by
    have hnum : (0 : ℝ) ≤ ((q : ℝ) - 2) * ((q : ℝ) ^ 2 + 3) - (q : ℝ) * ((q : ℝ) - 1) ^ 2 := by
      nlinarith
    have heq : (1 - 1 / ((q : ℝ) - 1)) * (1 + (1 / (q : ℝ) + 4 / ((q : ℝ) * ((q : ℝ) - 1)))) - 1 =
        (((q : ℝ) - 2) * ((q : ℝ) ^ 2 + 3) - (q : ℝ) * ((q : ℝ) - 1) ^ 2) /
          ((q : ℝ) * ((q : ℝ) - 1) ^ 2) := by
      field_simp [hr0.ne', hr1.ne']
      ring
    have hden : (0 : ℝ) < (q : ℝ) * ((q : ℝ) - 1) ^ 2 := by positivity
    have hge0 : 0 ≤ (1 - 1 / ((q : ℝ) - 1)) * (1 + (1 / (q : ℝ) + 4 / ((q : ℝ) * ((q : ℝ) - 1)))) - 1 := by
      rw [heq]
      exact div_nonneg hnum hden.le
    linarith
  have hexp_ge : 1 + (1 / (q : ℝ) + 4 / ((q : ℝ) * ((q : ℝ) - 1))) ≤
      Real.exp (1 / (q : ℝ) + 4 / ((q : ℝ) * ((q : ℝ) - 1))) := by
    have := Real.add_one_le_exp (1 / (q : ℝ) + 4 / ((q : ℝ) * ((q : ℝ) - 1)))
    linarith
  have h1sub_nn : 0 ≤ 1 - 1 / ((q : ℝ) - 1) := by
    have : 1 / ((q : ℝ) - 1) ≤ 1 := by
      rw [div_le_one hr1]; linarith
    linarith
  have hmul : 1 ≤ (1 - 1 / ((q : ℝ) - 1)) * Real.exp (1 / (q : ℝ) + 4 / ((q : ℝ) * ((q : ℝ) - 1))) :=
    hprod_ge.trans (mul_le_mul_of_nonneg_left hexp_ge h1sub_nn)
  rw [Real.exp_neg]
  exact (inv_le_iff_one_le_mul₀' (Real.exp_pos _)).mpr (by linarith)

private lemma mertens_prod_lower (x : ℕ) (hx : 6 ≤ x) :
    (Real.exp (-9) * Real.log 2) / Real.log (x : ℝ) ≤
      ∏ q ∈ (Finset.range (x + 3)).filter (fun q => q.Prime ∧ 2 < q ∧ q ^ 21 ≤ x + 2),
        (1 - 1 / ((q : ℝ) - 1)) := by
  let Q := (Finset.range (x + 3)).filter (fun q => q.Prime ∧ 2 < q ∧ q ^ 21 ≤ x + 2)
  have hq_le_x : ∀ q ∈ Q, q ≤ x := by
    intro q hq
    have hmem := (Finset.mem_filter.mp hq).2
    have hq3 : 3 ≤ q := by omega
    have hpow : q + 2 < q ^ 21 := by
      have h1 : q * q ≤ q ^ 21 := by
        calc
          q * q = q ^ 2 := (sq q).symm
          _ ≤ q ^ 21 := Nat.pow_le_pow_right (by omega) (by decide)
      nlinarith
    omega
  have hQ_sub_P : Q ⊆ (Finset.Icc 0 x).filter Nat.Prime := by
    intro q hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le q, hq_le_x q hq⟩,
      (Finset.mem_filter.mp hq).2.1⟩
  have hQ_sub_Ico : Q ⊆ Finset.Ico 2 (x + 1) := by
    intro q hq
    have hq3 := (Finset.mem_filter.mp hq).2.2.1
    have hqx := hq_le_x q hq
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hsum1 : ∑ q ∈ Q, (1 : ℝ) / (q : ℝ) ≤ Real.log (Real.log (x : ℝ)) + (5 - Real.log (Real.log 2)) := by
    have hsub : ∑ q ∈ Q, (1 : ℝ) / (q : ℝ) ≤ R x :=
      Finset.sum_le_sum_of_subset_of_nonneg hQ_sub_P (fun p _ _ => by positivity)
    exact hsub.trans (R_le x (by omega))
  have hsum2 : ∑ q ∈ Q, (4 : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) ≤ 4 := by
    have hsub : ∑ q ∈ Q, (4 : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) ≤
        ∑ k ∈ Finset.Ico 2 (x + 1), (4 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hQ_sub_Ico
      intro k hk _
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hk).1
      have h1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
      positivity
    have hsplit : ∑ k ∈ Finset.Ico 2 (x + 1), (4 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) =
        4 * ∑ k ∈ Finset.Ico 2 (x + 1), (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hk).1
      have hk0 : (k : ℝ) ≠ 0 := by linarith
      have hk1 : (k : ℝ) - 1 ≠ 0 := by linarith
      field_simp [hk0, hk1]
      ring
    have htel : ∑ k ∈ Finset.Ico 2 (x + 1), (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) =
        1 - 1 / (x : ℝ) := by
      have h := telescope_Ico (fun m => -(1 / ((m : ℝ) - 1))) 2 (x + 1) (by omega)
      have hcongr : ∑ k ∈ Finset.Ico 2 (x + 1), (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) =
          ∑ k ∈ Finset.Ico 2 (x + 1),
            (-(1 / (((k + 1 : ℕ) : ℝ) - 1)) - -(1 / ((k : ℝ) - 1))) := by
        apply Finset.sum_congr rfl
        intro k _
        push_cast
        ring
      rw [hcongr, h]
      push_cast
      ring
    have hinv_nn : (0 : ℝ) ≤ 1 / (x : ℝ) := by positivity
    rw [hsplit, htel] at hsub
    linarith
  have hprod_ge : Real.exp (-(∑ q ∈ Q, ((1 : ℝ) / (q : ℝ) + 4 / ((q : ℝ) * ((q : ℝ) - 1))))) ≤
      ∏ q ∈ Q, (1 - 1 / ((q : ℝ) - 1)) := by
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    apply Finset.prod_le_prod
    · intro q _; exact (Real.exp_pos _).le
    · intro q hq
      exact exp_le_one_sub_inv_pred q (by have := (Finset.mem_filter.mp hq).2.2.1; omega)
  have hexp_bound : (Real.exp (-9) * Real.log 2) / Real.log (x : ℝ) ≤
      Real.exp (-(∑ q ∈ Q, ((1 : ℝ) / (q : ℝ) + 4 / ((q : ℝ) * ((q : ℝ) - 1))))) := by
    have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    have hlogx_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < x))
    have hsum_le : ∑ q ∈ Q, ((1 : ℝ) / (q : ℝ) + 4 / ((q : ℝ) * ((q : ℝ) - 1))) ≤
        Real.log (Real.log (x : ℝ)) + 9 - Real.log (Real.log 2) := by
      rw [Finset.sum_add_distrib]
      linarith
    have hrew : (Real.exp (-9) * Real.log 2) / Real.log (x : ℝ) =
        Real.exp (-(Real.log (Real.log (x : ℝ)) + 9 - Real.log (Real.log 2))) := by
      have h1 : -(Real.log (Real.log (x : ℝ)) + 9 - Real.log (Real.log 2)) =
          (-9 : ℝ) + Real.log (Real.log 2) + -(Real.log (Real.log (x : ℝ))) := by ring
      rw [h1, Real.exp_add, Real.exp_add, Real.exp_log hlog2_pos,
        Real.exp_neg (Real.log (Real.log (x : ℝ))), Real.exp_log hlogx_pos, div_eq_mul_inv]
    rw [hrew]
    exact Real.exp_le_exp.mpr (by linarith)
  exact hexp_bound.trans hprod_ge

end OMA.Proof_mse_511808_R1_H3

theorem OMA.solution : OMA.R_mse_511808_R1.H3 := by
  refine ⟨(Real.log 2 / 2) * (Real.exp (-9) * Real.log 2), ?_, ?_⟩
  · have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    positivity
  · rw [Filter.eventually_atTop]
    refine ⟨6, fun x hx => ?_⟩
    have hcheb := OMA.Proof_mse_511808_R1_H3.chebyshev_lower x hx
    have hmert := OMA.Proof_mse_511808_R1_H3.mertens_prod_lower x hx
    have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    have hlogx : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < x))
    have hcheb_nn : 0 ≤ (Real.log 2 / 2) * (x : ℝ) / Real.log (x : ℝ) := by positivity
    have hmert_nn : 0 ≤ (Real.exp (-9) * Real.log 2) / Real.log (x : ℝ) := by positivity
    have hmul := mul_le_mul hcheb hmert hmert_nn (hcheb_nn.trans hcheb)
    have hrew : ((Real.log 2 / 2) * (Real.exp (-9) * Real.log 2)) * (x : ℝ) / Real.log (x : ℝ) ^ 2 =
        ((Real.log 2 / 2) * (x : ℝ) / Real.log (x : ℝ)) *
          ((Real.exp (-9) * Real.log 2) / Real.log (x : ℝ)) := by
      ring
    linarith
