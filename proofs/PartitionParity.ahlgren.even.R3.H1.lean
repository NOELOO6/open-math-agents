import OMAReductions.R_PartitionParity_ahlgren_even_R3

/-!
# Proof of `PartitionParity.ahlgren.even.R3.H1`

Over `ZMod 2`, Frobenius yields `expand 16 (pentagonalSeries (ZMod 2)) = pentagonalSeries (ZMod 2) ^ 16`.
Using Euler's partition generating function identity `P * pentagonalSeries = 1`, we reduce
`expand 16 E * P = E ^ 15 = E ^ 3 * expand 4 (E ^ 3)`.
By Jacobi's identity `(x;x)_\infty^3 = \sum_{i \ge 0} (-1)^i (2i+1) x^{i(i+1)/2}` proved via the
q-binomial theorem modulo `X^(n+1)`, every nonzero coefficient of `E ^ 3` has a triangular index
`T_i = i(i+1)/2`. Hence every nonzero coefficient of `E ^ 3 * expand 4 (E ^ 3)` has index
`T_i + 4 * T_j`, which never satisfies `n % 9 = 2`.
-/

namespace OMA.AhlgrenEvenR3H1

open PowerSeries PowerSeries.WithPiTopology Finset

section QBinom
variable {K : Type*} [CommRing K]

private def gb (q : K) : ℕ → ℕ → K
  | _, 0 => 1
  | 0, _ + 1 => 0
  | N + 1, j + 1 => gb q N j + q ^ (j + 1) * gb q N (j + 1)

private lemma gb_zero (q : K) (N : ℕ) : gb q N 0 = 1 := by cases N <;> rfl

private lemma gb_succ (q : K) (N j : ℕ) :
    gb q (N + 1) (j + 1) = gb q N j + q ^ (j + 1) * gb q N (j + 1) := rfl

private lemma gb_eq_zero (q : K) : ∀ N j : ℕ, N < j → gb q N j = 0
  | 0, j + 1, _ => rfl
  | N + 1, j + 1, h => by
    rw [gb_succ, gb_eq_zero q N j (by omega), gb_eq_zero q N (j + 1) (by omega)]; simp

private lemma gb_map {L : Type*} [CommRing L] (f : K →+* L) (q : K) :
    ∀ N j : ℕ, gb (f q) N j = f (gb q N j)
  | N, 0 => by simp [gb_zero]
  | 0, j + 1 => by simp [gb]
  | N + 1, j + 1 => by
    rw [gb_succ, gb_succ, gb_map f q N j, gb_map f q N (j + 1)]; simp

private lemma tri_succ (j : ℕ) : (j + 1) * (j + 1 + 1) / 2 = j * (j + 1) / 2 + (j + 1) := by
  rw [show (j + 1) * (j + 1 + 1) = j * (j + 1) + 2 * (j + 1) by ring,
    Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]

private lemma tri_two (j : ℕ) : 2 * (j * (j + 1) / 2) = j * (j + 1) :=
  Nat.mul_div_cancel' (Nat.even_mul_succ_self j).two_dvd

private lemma qbinom (q : K) : ∀ (N : ℕ) (a t : K),
    ∏ k ∈ Finset.range N, (a - t * q ^ (k + 1)) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N,
        (-1) ^ p.2 * q ^ (p.2 * (p.2 + 1) / 2) * gb q N p.2 * a ^ p.1 * t ^ p.2 := by
  intro N
  induction N with
  | zero => intro a t; simp [gb_zero]
  | succ N ih =>
    intro a t
    have h1 := Finset.Nat.sum_antidiagonal_succ (n := N) (f := fun p : ℕ × ℕ =>
      (-1 : K) ^ p.2 * q ^ (p.2 * (p.2 + 1) / 2) * gb q N p.2 * a ^ p.1 * (t * q) ^ p.2)
    have h2 := Finset.Nat.sum_antidiagonal_succ' (n := N) (f := fun p : ℕ × ℕ =>
      (-1 : K) ^ p.2 * q ^ (p.2 * (p.2 + 1) / 2) * gb q N p.2 * a ^ p.1 * (t * q) ^ p.2)
    rw [h1] at h2
    simp only [gb_eq_zero q N (N + 1) (Nat.lt_succ_self N), gb_zero, mul_zero, zero_mul,
      zero_add] at h2
    have hk : ∀ k : ℕ, a - t * q ^ (k + 1 + 1) = a - (t * q) * q ^ (k + 1) := fun k => by ring
    rw [Finset.prod_range_succ', Finset.Nat.sum_antidiagonal_succ']
    simp only [hk, ih a (t * q), Finset.sum_mul, gb_zero]
    have key : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal N,
        (-1 : K) ^ p.2 * q ^ (p.2 * (p.2 + 1) / 2) * gb q N p.2 * a ^ p.1 * (t * q) ^ p.2 *
            (a - t * q ^ (0 + 1)) -
          (-1) ^ (p.2 + 1) * q ^ ((p.2 + 1) * (p.2 + 1 + 1) / 2) * gb q (N + 1) (p.2 + 1) *
            a ^ p.1 * t ^ (p.2 + 1) =
        (-1 : K) ^ p.2 * q ^ (p.2 * (p.2 + 1) / 2) * gb q N p.2 * a ^ (p.1 + 1) * (t * q) ^ p.2 -
          (-1) ^ (p.2 + 1) * q ^ ((p.2 + 1) * (p.2 + 1 + 1) / 2) * gb q N (p.2 + 1) *
            a ^ p.1 * (t * q) ^ (p.2 + 1) := by
      intro p _
      rw [gb_succ, tri_succ]
      ring
    have key2 := Finset.sum_congr rfl key
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at key2
    simp only [pow_zero, mul_one, one_mul, Nat.zero_mul, Nat.zero_div] at h2 key2 ⊢
    linear_combination key2 + h2

private def P (q : K) (k : ℕ) : K := ∏ j ∈ Finset.range k, (1 - q ^ (j + 1))

private lemma P_succ (q : K) (k : ℕ) : P q (k + 1) = P q k * (1 - q ^ (k + 1)) :=
  Finset.prod_range_succ _ _

private lemma gb_prod (q : K) : ∀ N j r : ℕ, j + r = N → gb q N j * P q j * P q r = P q N
  | 0, j, r, h => by
    obtain ⟨rfl, rfl⟩ : j = 0 ∧ r = 0 := by omega
    simp [gb_zero, P]
  | N + 1, 0, r, h => by
    obtain rfl : r = N + 1 := by omega
    simp [gb_zero, P]
  | N + 1, j + 1, 0, h => by
    obtain rfl : j = N := by omega
    have h1 := gb_prod q j j 0 (by omega)
    rw [gb_succ, gb_eq_zero q j (j + 1) (by omega), P_succ q j]
    linear_combination (1 - q ^ (j + 1)) * h1
  | N + 1, j + 1, r + 1, h => by
    obtain rfl : N = j + r + 1 := by omega
    have h1 := gb_prod q (j + r + 1) j (r + 1) (by omega)
    have h2 := gb_prod q (j + r + 1) (j + 1) r (by omega)
    rw [P_succ q r] at h1
    rw [P_succ q j] at h2
    rw [gb_succ, P_succ q j, P_succ q r, P_succ q (j + r + 1)]
    linear_combination (1 - q ^ (j + 1)) * h1 + q ^ (j + 1) * (1 - q ^ (r + 1)) * h2

private lemma prod_neg_pow (q : K) (m : ℕ) :
    ∏ k ∈ Finset.range m, (-q ^ (k + 1)) = (-1) ^ m * q ^ (m * (m + 1) / 2) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.prod_range_succ, ih, tri_succ]; ring

private lemma prodU (q : K) (m : ℕ) :
    ∏ k ∈ Finset.range m, (q ^ (m + 1) - q ^ (k + 1)) =
      (-1) ^ m * q ^ (m * (m + 1) / 2) * P q m := by
  have hr := Finset.prod_range_reflect (fun j => 1 - q ^ (j + 1)) m
  rw [← prod_neg_pow, P, ← hr, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro k hk
  have hk' := Finset.mem_range.mp hk
  have : q ^ (m + 1) = q ^ (k + 1) * q ^ (m - 1 - k + 1) := by
    rw [← pow_add]; congr 1; omega
  rw [this]; ring

private lemma prodV (q : K) (m : ℕ) :
    ∏ k ∈ Finset.Ico (m + 1) (2 * m + 1), (q ^ (m + 1) - q ^ (k + 1)) =
      (q ^ (m + 1)) ^ m * P q m := by
  rw [Finset.prod_Ico_eq_prod_range, show 2 * m + 1 - (m + 1) = m by omega, P,
    show (q ^ (m + 1)) ^ m = ∏ _k ∈ Finset.range m, q ^ (m + 1) by simp,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro k _
  rw [show m + 1 + k + 1 = (m + 1) + (k + 1) by ring, pow_add]; ring

private lemma deriv_id (q : K) (m : ℕ) :
    (∏ k ∈ Finset.range m, (q ^ (m + 1) - q ^ (k + 1))) * (-q ^ (m + 1) *
        ∏ k ∈ Finset.Ico (m + 1) (2 * m + 1), (q ^ (m + 1) - q ^ (k + 1))) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (2 * m + 1),
        (-1) ^ p.2 * q ^ (p.2 * (p.2 + 1) / 2) * gb q (2 * m + 1) p.2 * (q ^ (m + 1)) ^ p.1 *
          (p.2 : K) := by
  have h := qbinom (Polynomial.C q) (2 * m + 1) (Polynomial.C (q ^ (m + 1))) Polynomial.X
  rw [← Finset.prod_range_mul_prod_Ico _ (by omega : m ≤ 2 * m + 1),
    Finset.prod_eq_prod_Ico_succ_bot (by omega : m < 2 * m + 1)] at h
  have hterm : ∀ p : ℕ × ℕ,
      (-1 : Polynomial K) ^ p.2 * Polynomial.C q ^ (p.2 * (p.2 + 1) / 2) *
          gb (Polynomial.C q) (2 * m + 1) p.2 * Polynomial.C (q ^ (m + 1)) ^ p.1 *
          Polynomial.X ^ p.2 =
        Polynomial.C ((-1) ^ p.2 * q ^ (p.2 * (p.2 + 1) / 2) * gb q (2 * m + 1) p.2 *
          (q ^ (m + 1)) ^ p.1) * Polynomial.X ^ p.2 := by
    intro p
    rw [gb_map Polynomial.C]; simp
  simp only [hterm] at h
  have h' := congrArg (fun F => Polynomial.eval 1 (Polynomial.derivative F)) h
  simp only [Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.derivative_sum, Polynomial.eval_finsetSum,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one,
    Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.derivative_sub,
    Polynomial.derivative_C, Polynomial.derivative_X, Polynomial.derivative_pow,
    zero_sub, one_mul, mul_zero, zero_mul,
    sub_self, add_zero, zero_add, Polynomial.eval_neg] at h'
  rw [← h']

private lemma anti_fold {α : Type*} [AddCommMonoid α] (F : ℕ × ℕ → α) (m : ℕ) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (2 * m + 1), F p =
      ∑ i ∈ Finset.range (m + 1), (F (m - i, m + 1 + i) + F (m + 1 + i, m - i)) := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    ← Finset.sum_range_add_sum_Ico (fun k => F (k, 2 * m + 1 - k))
      (show m + 1 ≤ (2 * m + 1).succ by omega), Finset.sum_add_distrib]
  congr 1
  · rw [← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl
    intro i hi
    have := Finset.mem_range.mp hi
    rw [show m + 1 - 1 - i = m - i by omega, show 2 * m + 1 - (m - i) = m + 1 + i by omega]
  · rw [Finset.sum_Ico_eq_sum_range, show (2 * m + 1).succ - (m + 1) = m + 1 by omega]
    apply Finset.sum_congr rfl
    intro i hi
    have := Finset.mem_range.mp hi
    rw [show 2 * m + 1 - (m + 1 + i) = m - i by omega]

private lemma ex1 (i d : ℕ) : (i + d + 1 + i) * (i + d + 1 + i + 1) / 2 + (i + d + 1) * d =
    (i + d) * (i + d + 1) / 2 + (i + d + 1) * (i + d + 1) + i * (i + 1) / 2 := by
  have h1 := tri_two (i + d + 1 + i)
  have h2 := tri_two (i + d)
  have h3 := tri_two i
  nlinarith

private lemma ex2 (i d : ℕ) : d * (d + 1) / 2 + (i + d + 1) * (i + d + 1 + i) =
    (i + d) * (i + d + 1) / 2 + (i + d + 1) * (i + d + 1) + i * (i + 1) / 2 := by
  have h1 := tri_two d
  have h2 := tri_two (i + d)
  have h3 := tri_two i
  nlinarith

private lemma star [IsDomain K] (q : K) (hq : q ≠ 0) (m : ℕ) :
    P q m ^ 2 = ∑ i ∈ Finset.range (m + 1), (-1) ^ i * q ^ (i * (i + 1) / 2) *
      (((m + 1 + i : ℕ) : K) * gb q (2 * m + 1) (m + 1 + i) -
        ((m - i : ℕ) : K) * gb q (2 * m + 1) (m - i)) := by
  have h := deriv_id q m
  rw [prodU, prodV, anti_fold] at h
  dsimp only at h
  have hs : ∀ i ∈ Finset.range (m + 1),
      ((-1) ^ (m + 1 + i) * q ^ ((m + 1 + i) * (m + 1 + i + 1) / 2) *
          gb q (2 * m + 1) (m + 1 + i) * (q ^ (m + 1)) ^ (m - i) * ((m + 1 + i : ℕ) : K) +
        (-1) ^ (m - i) * q ^ ((m - i) * (m - i + 1) / 2) * gb q (2 * m + 1) (m - i) *
          (q ^ (m + 1)) ^ (m + 1 + i) * ((m - i : ℕ) : K)) =
      ((-1) ^ (m + 1) * q ^ (m * (m + 1) / 2 + (m + 1) * (m + 1))) *
        ((-1) ^ i * q ^ (i * (i + 1) / 2) *
          (((m + 1 + i : ℕ) : K) * gb q (2 * m + 1) (m + 1 + i) -
            ((m - i : ℕ) : K) * gb q (2 * m + 1) (m - i))) := by
    intro i hi
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    simp only [Nat.add_sub_cancel_left]
    have hp1 : q ^ ((i + d + 1 + i) * (i + d + 1 + i + 1) / 2) * (q ^ (i + d + 1)) ^ d =
        q ^ ((i + d) * (i + d + 1) / 2 + (i + d + 1) * (i + d + 1)) * q ^ (i * (i + 1) / 2) := by
      rw [← pow_mul, ← pow_add, ← pow_add, ex1]
    have hp2 : q ^ (d * (d + 1) / 2) * (q ^ (i + d + 1)) ^ (i + d + 1 + i) =
        q ^ ((i + d) * (i + d + 1) / 2 + (i + d + 1) * (i + d + 1)) * q ^ (i * (i + 1) / 2) := by
      rw [← pow_mul, ← pow_add, ← pow_add, ex2]
    have hsq : (-1 : K) ^ i * (-1) ^ i = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; simp
    have hsgn : (-1 : K) ^ (i + d + 1 + i) = -(-1) ^ d := by
      rw [show i + d + 1 + i = 2 * i + d + 1 by ring, pow_succ, pow_add, pow_mul]; simp
    rw [hsgn]
    linear_combination
      (-(-1) ^ d * gb q (2 * (i + d) + 1) (i + d + 1 + i) *
        ((i + d + 1 + i : ℕ) : K)) * hp1 +
      ((-1) ^ d * gb q (2 * (i + d) + 1) d * ((d : ℕ) : K)) * hp2 +
      ((-1) ^ d * q ^ ((i + d) * (i + d + 1) / 2 + (i + d + 1) * (i + d + 1)) *
        q ^ (i * (i + 1) / 2) * (((i + d + 1 + i : ℕ) : K) * gb q (2 * (i + d) + 1) (i + d + 1 + i)
          - ((d : ℕ) : K) * gb q (2 * (i + d) + 1) d)) * hsq
  rw [Finset.sum_congr rfl hs, ← Finset.mul_sum] at h
  refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero (m + 1) (neg_ne_zero.mpr one_ne_zero))
    (pow_ne_zero (m * (m + 1) / 2 + (m + 1) * (m + 1)) hq)) ?_
  rw [← h]; ring

end QBinom

section JacobiMod2

private noncomputable def pr (n : ℕ) :
    (ZMod 2)⟦X⟧ →+* ((ZMod 2)⟦X⟧ ⧸ Ideal.span {(X : (ZMod 2)⟦X⟧) ^ (n + 1)}) :=
  Ideal.Quotient.mk _

private lemma pr_X_pow (n k : ℕ) (h : n < k) : pr n (X ^ k) = 0 := by
  rw [pr, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact pow_dvd_pow X h

private lemma pr_eq_iff (n : ℕ) (f g : (ZMod 2)⟦X⟧) :
    pr n f = pr n g ↔ ∀ k < n + 1, coeff k f = coeff k g := by
  rw [pr, Ideal.Quotient.eq, Ideal.mem_span_singleton, X_pow_dvd_iff]
  simp only [map_sub, sub_eq_zero]

private lemma pr_P (n : ℕ) : ∀ k : ℕ, n ≤ k → pr n (P X k) = pr n (P X n) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [P_succ, map_mul, ih, map_sub, map_one, pr_X_pow n (k + 1) (by omega), sub_zero, mul_one]

private lemma constantCoeff_P (n : ℕ) : constantCoeff (P (X : (ZMod 2)⟦X⟧) n) = 1 := by
  simp [P, map_prod]

private lemma isUnit_pr_P (n : ℕ) : IsUnit (pr n (P X n)) := by
  apply IsUnit.map
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_P]
  exact isUnit_one

private lemma pr_gb (n j r : ℕ) (hj : n ≤ j) (hr : n ≤ r) :
    pr n (gb X (j + r) j) * pr n (P X n) = 1 := by
  have h := congrArg (pr n) (gb_prod (X : (ZMod 2)⟦X⟧) (j + r) j r rfl)
  rw [map_mul, map_mul, pr_P n j hj, pr_P n r hr, pr_P n (j + r) (by omega)] at h
  exact (isUnit_pr_P n).mul_right_cancel (h.trans (one_mul _).symm)

private noncomputable def J (M : ℕ) : (ZMod 2)⟦X⟧ :=
  ∑ i ∈ Finset.range M, (-1) ^ i * ((2 * i + 1 : ℕ) : (ZMod 2)⟦X⟧) * X ^ (i * (i + 1) / 2)

private lemma le_tri (i : ℕ) : i ≤ i * (i + 1) / 2 := by
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  rcases i with _ | i
  · simp
  · nlinarith

private lemma pr_J (n : ℕ) : ∀ M : ℕ, n + 1 ≤ M → pr n (J M) = pr n (J (n + 1)) := by
  intro M hM
  induction M, hM using Nat.le_induction with
  | base => rfl
  | succ M hM ih =>
    have := le_tri M
    rw [J, Finset.sum_range_succ, map_add, map_mul, pr_X_pow n _ (by omega), mul_zero, add_zero]
    exact ih

private lemma jac (n : ℕ) : pr n (P X n) ^ 3 = pr n (J (n + 1)) := by
  rw [← pr_J n (2 * n + 1) (by omega)]
  have h := congrArg (pr n) (star (X : (ZMod 2)⟦X⟧) X_ne_zero (2 * n))
  rw [map_pow, pr_P n (2 * n) (by omega), map_sum] at h
  rw [show pr n (P X n) ^ 3 = pr n (P X n) ^ 2 * pr n (P X n) from pow_succ _ 2, h,
    Finset.sum_mul, J, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  by_cases hin : i ≤ n
  · have g1 := pr_gb n (2 * n + 1 + i) (2 * n - i) (by omega) (by omega)
    have g2 := pr_gb n (2 * n - i) (2 * n + 1 + i) (by omega) (by omega)
    rw [show 2 * n + 1 + i + (2 * n - i) = 2 * (2 * n) + 1 by omega] at g1
    rw [show 2 * n - i + (2 * n + 1 + i) = 2 * (2 * n) + 1 by omega] at g2
    have hc : ((2 * n + 1 + i : ℕ) : (ZMod 2)⟦X⟧ ⧸ Ideal.span {(X : (ZMod 2)⟦X⟧) ^ (n + 1)}) -
        ((2 * n - i : ℕ) : (ZMod 2)⟦X⟧ ⧸ Ideal.span {(X : (ZMod 2)⟦X⟧) ^ (n + 1)}) =
        ((2 * i + 1 : ℕ) : (ZMod 2)⟦X⟧ ⧸ Ideal.span {(X : (ZMod 2)⟦X⟧) ^ (n + 1)}) := by
      rw [← Nat.cast_sub (by omega)]; congr 1; omega
    simp only [map_mul, map_pow, map_neg, map_one, map_sub, map_natCast, mul_assoc, sub_mul,
      g1, g2, mul_one, hc]
    ring
  · have := le_tri i
    simp only [map_mul, pr_X_pow n (i * (i + 1) / 2) (by omega), mul_zero, zero_mul]

private lemma pr_pentagonal (n : ℕ) : pr n (pentagonalSeries (ZMod 2)) = pr n (P X n) := by
  let _ : TopologicalSpace (ZMod 2) := ⊥
  have _ : DiscreteTopology (ZMod 2) := ⟨rfl⟩
  have hprod : HasProd (fun i : ℕ => (1 - X ^ (i + 1) : (ZMod 2)⟦X⟧)) (pentagonalSeries (ZMod 2)) := by
    rw [← tprod_one_sub_X_pow (ZMod 2)]
    exact (multipliable_one_sub_X_pow (ZMod 2)).hasProd
  have htend : Filter.Tendsto (fun M : ℕ => P (X : (ZMod 2)⟦X⟧) M) Filter.atTop
      (nhds (pentagonalSeries (ZMod 2))) := by
    simpa [P] using hprod.tendsto_prod_nat
  rw [pr_eq_iff]
  intro k hk
  have hcoeff : Filter.Tendsto (fun M : ℕ => coeff k (P (X : (ZMod 2)⟦X⟧) M)) Filter.atTop
      (nhds (coeff k (pentagonalSeries (ZMod 2)))) :=
    ((continuous_coeff (ZMod 2) k).continuousAt.tendsto).comp htend
  have hev : Filter.Tendsto (fun M : ℕ => coeff k (P (X : (ZMod 2)⟦X⟧) M)) Filter.atTop
      (nhds (coeff k (P (X : (ZMod 2)⟦X⟧) n))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop n] with M hM
    exact ((pr_eq_iff n _ _).mp (pr_P n M hM) k hk).symm
  exact tendsto_nhds_unique hcoeff hev

private lemma coeff_cube_eq_zero_of_not_tri (n : ℕ) (h : ∀ i : ℕ, i * (i + 1) / 2 ≠ n) :
    coeff n (pentagonalSeries (ZMod 2) ^ 3) = 0 := by
  have hpr : pr n (pentagonalSeries (ZMod 2) ^ 3) = pr n (J (n + 1)) := by
    rw [map_pow, pr_pentagonal, jac]
  have hcoeff : coeff n (pentagonalSeries (ZMod 2) ^ 3) = coeff n (J (n + 1)) :=
    (pr_eq_iff n _ _).mp hpr n (Nat.lt_succ_self n)
  rw [hcoeff, J, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hc : (-1 : (ZMod 2)⟦X⟧) ^ i * ((2 * i + 1 : ℕ) : (ZMod 2)⟦X⟧) =
      C ((-1 : ZMod 2) ^ i * ((2 * i + 1 : ℕ) : ZMod 2)) := by
    rw [map_mul, map_pow, map_neg, map_one, map_natCast]
  rw [hc, coeff_C_mul, coeff_X_pow]
  simp [Ne.symm (h i)]

end JacobiMod2

private lemma partition_mul_pentagonal :
    (PowerSeries.mk fun n => (Nat.partitionNumber n : ZMod 2)) * pentagonalSeries (ZMod 2) = 1 := by
  let _ : TopologicalSpace (ZMod 2) := ⊥
  have _ : DiscreteTopology (ZMod 2) := ⟨rfl⟩
  have h1 : (PowerSeries.mk fun n => (Nat.partitionNumber n : ZMod 2)) =
      ∏' i, ∑' j : ℕ, (X ^ ((i + 1) * j) : (ZMod 2)⟦X⟧) := by
    simpa [Nat.Partition.restricted, Nat.partitionNumber] using
      Nat.Partition.powerSeriesMk_card_restricted_eq_tprod (ZMod 2) (fun _ => True)
  have hm : Multipliable (fun i : ℕ => ∑' j : ℕ, (X ^ ((i + 1) * j) : (ZMod 2)⟦X⟧)) := by
    simpa using Nat.Partition.multipliable_powerSeriesMk_card_restricted (ZMod 2) (fun _ => True)
  rw [← tprod_one_sub_X_pow, h1, ← hm.tprod_mul (multipliable_one_sub_X_pow _)]
  have h2 : ∀ i : ℕ, (∑' j : ℕ, (X ^ ((i + 1) * j) : (ZMod 2)⟦X⟧)) * (1 - X ^ (i + 1)) = 1 := fun i => by
    simpa [pow_mul] using tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (R := ZMod 2)
      (f := (X ^ (i + 1) : (ZMod 2)⟦X⟧)) (by simp)
  simp_rw [h2]
  exact tprod_one

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  revert a; decide

private lemma zmod2_mul_self (a : ZMod 2) : a * a = a := by
  revert a; decide

private lemma expand_two (f : (ZMod 2)⟦X⟧) : expand 2 (by decide) f = f ^ 2 := by
  ext n
  rw [sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_expand]
  let S := Finset.range (n + 1)
  let g : ℕ → ZMod 2 := fun a => coeff a f * coeff (n - a) f
  let S_eq := S.filter (fun a => 2 * a = n)
  let S_ne := S.filter (fun a => 2 * a ≠ n)
  let S_lt := S_ne.filter (fun a => 2 * a < n)
  let S_gt := S_ne.filter (fun a => ¬ 2 * a < n)
  have hsplit1 : ∑ a ∈ S, g a = (∑ a ∈ S_eq, g a) + ∑ a ∈ S_ne, g a := by
    simpa [S_eq, S_ne] using (Finset.sum_filter_add_sum_filter_not S (fun a => 2 * a = n) g).symm
  have hsplit2 : ∑ a ∈ S_ne, g a = (∑ a ∈ S_lt, g a) + ∑ a ∈ S_gt, g a := by
    simpa [S_lt, S_gt] using (Finset.sum_filter_add_sum_filter_not S_ne (fun a => 2 * a < n) g).symm
  have hswap : ∑ a ∈ S_lt, g a = ∑ a ∈ S_gt, g a := by
    refine Finset.sum_nbij (fun a => n - a) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [S_lt, S_gt, S_ne, S, Finset.mem_filter, Finset.mem_range] at ha ⊢
      omega
    · intro a₁ ha₁ a₂ ha₂ h
      simp only [S_lt, S_ne, S, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha₁ ha₂
      dsimp only at h
      omega
    · intro b hb
      simp only [S_gt, S_ne, S, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hb
      refine ⟨n - b, ?_, ?_⟩
      · simp only [S_lt, S_ne, S, Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
        omega
      · dsimp only
        omega
    · intro a ha
      simp only [S_lt, S_ne, S, Finset.mem_filter, Finset.mem_range] at ha
      dsimp only [g]
      rw [show n - (n - a) = a by omega, mul_comm]
  have hne0 : ∑ a ∈ S_ne, g a = 0 := by
    rw [hsplit2, hswap, zmod2_add_self]
  change (if 2 ∣ n then coeff (n / 2) f else 0) = ∑ a ∈ S, g a
  rw [hsplit1, hne0, add_zero]
  split_ifs with h2
  · have hSeq : S_eq = {n / 2} := by
      ext a
      simp only [S_eq, S, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      obtain ⟨k, rfl⟩ := h2
      omega
    rw [hSeq, Finset.sum_singleton]
    dsimp only [g]
    have hsub : n - n / 2 = n / 2 := by obtain ⟨k, rfl⟩ := h2; omega
    rw [hsub]
    exact (zmod2_mul_self _).symm
  · have hSeq : S_eq = ∅ := by
      ext a
      simp only [S_eq, S, Finset.mem_filter, Finset.mem_range, Finset.notMem_empty,
        iff_false, not_and]
      intro _ heq
      exact h2 ⟨a, by omega⟩
    rw [hSeq, Finset.sum_empty]

private lemma expand_four (f : (ZMod 2)⟦X⟧) : expand 4 (by decide) f = f ^ 4 := by
  have hcomp : expand 4 (by decide) f = expand 2 (by decide) (expand 2 (by decide) f) := by
    ext n
    simp only [coeff_expand]
    by_cases h4 : 4 ∣ n
    · have h2 : 2 ∣ n := dvd_trans (by decide : 2 ∣ 4) h4
      have h2' : 2 ∣ n / 2 := by obtain ⟨k, rfl⟩ := h4; exact ⟨k, by omega⟩
      rw [if_pos h4, if_pos h2, if_pos h2', Nat.div_div_eq_div_mul]
    · rw [if_neg h4]
      by_cases h2 : 2 ∣ n
      · have h2' : ¬ 2 ∣ n / 2 := by
          intro h
          apply h4
          obtain ⟨k, hk⟩ := h2
          obtain ⟨m, hm⟩ := h
          exact ⟨m, by omega⟩
        rw [if_pos h2, if_neg h2']
      · rw [if_neg h2]
  rw [hcomp, expand_two, expand_two]
  ring

private lemma expand_sixteen (f : (ZMod 2)⟦X⟧) : expand 16 (by decide) f = f ^ 16 := by
  have hcomp : expand 16 (by decide) f = expand 4 (by decide) (expand 4 (by decide) f) := by
    ext n
    simp only [coeff_expand]
    by_cases h16 : 16 ∣ n
    · have h4 : 4 ∣ n := dvd_trans (by decide : 4 ∣ 16) h16
      have h4' : 4 ∣ n / 4 := by obtain ⟨k, rfl⟩ := h16; exact ⟨k, by omega⟩
      rw [if_pos h16, if_pos h4, if_pos h4', Nat.div_div_eq_div_mul]
    · rw [if_neg h16]
      by_cases h4 : 4 ∣ n
      · have h4' : ¬ 4 ∣ n / 4 := by
          intro h
          apply h16
          obtain ⟨k, hk⟩ := h4
          obtain ⟨m, hm⟩ := h
          exact ⟨m, by omega⟩
        rw [if_pos h4, if_neg h4']
      · rw [if_neg h4]
  rw [hcomp, expand_four, expand_four]
  ring

private lemma mod9_tri_obstruction (i j : ℕ) :
    (i * (i + 1) / 2 + 4 * (j * (j + 1) / 2)) % 9 ≠ 2 := by
  have htab : ∀ r₁ r₂ : Fin 9, (r₁.val * (r₁.val + 1) + 4 * (r₂.val * (r₂.val + 1))) % 9 ≠ 4 := by
    decide
  intro hmod
  have h1 := tri_two i
  have h2 := tri_two j
  have h2n : (i * (i + 1) + 4 * (j * (j + 1))) % 9 = 4 := by
    have : i * (i + 1) + 4 * (j * (j + 1)) = 2 * (i * (i + 1) / 2 + 4 * (j * (j + 1) / 2)) := by
      omega
    rw [this]
    omega
  have hred : (i * (i + 1) + 4 * (j * (j + 1))) % 9 =
      ((i % 9) * ((i % 9) + 1) + 4 * ((j % 9) * ((j % 9) + 1))) % 9 := by
    simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
  rw [hred] at h2n
  exact htab ⟨i % 9, Nat.mod_lt i (by decide)⟩ ⟨j % 9, Nat.mod_lt j (by decide)⟩ h2n

private lemma main_proof : OMA.R_PartitionParity_ahlgren_even_R3.H1 := by
  intro n hn
  let E : (ZMod 2)⟦X⟧ := pentagonalSeries (ZMod 2)
  let Q : (ZMod 2)⟦X⟧ := PowerSeries.mk fun i => (Nat.partitionNumber i : ZMod 2)
  have hprod : expand 16 (by decide) E * Q = E ^ 3 * expand 4 (by decide) (E ^ 3) := by
    have hinv : E * Q = 1 := by
      rw [mul_comm]
      exact partition_mul_pentagonal
    rw [expand_sixteen, expand_four]
    calc
      E ^ 16 * Q = E ^ 15 * (E * Q) := by ring
      _ = E ^ 15 := by rw [hinv, mul_one]
      _ = E ^ 3 * (E ^ 3) ^ 4 := by ring
  change coeff n (expand 16 (by decide) E * Q) = 0
  rw [hprod, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_eq_zero fun a ha => ?_
  have han : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  by_cases hta : ∃ i : ℕ, i * (i + 1) / 2 = a
  · obtain ⟨i, hi⟩ := hta
    rw [coeff_expand]
    split_ifs with h4
    · by_cases htb : ∃ j : ℕ, j * (j + 1) / 2 = (n - a) / 4
      · obtain ⟨j, hj⟩ := htb
        exfalso
        have hsum : i * (i + 1) / 2 + 4 * (j * (j + 1) / 2) = n := by omega
        exact mod9_tri_obstruction i j (hsum.symm ▸ hn)
      · push Not at htb
        rw [coeff_cube_eq_zero_of_not_tri ((n - a) / 4) htb, mul_zero]
    · rw [mul_zero]
  · push Not at hta
    rw [coeff_cube_eq_zero_of_not_tri a hta, zero_mul]

end OMA.AhlgrenEvenR3H1

theorem OMA.solution : OMA.R_PartitionParity_ahlgren_even_R3.H1 :=
  OMA.AhlgrenEvenR3H1.main_proof

