import OMAStatements.S_oeis_a382237
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Nth
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Prime.Nth

/-! # Decimal numbers avoiding all positive digit-subset divisors -/
namespace Conjectures.DigitSubset
open Finset

export OMA.S_oeis_a382237 (sums admissible)

private theorem zero_mem (ds : List ℕ) : 0 ∈ sums ds := by
  induction ds with
  | nil => simp [sums]
  | cons d ds ih => exact mem_union_left _ ih

private theorem digit_mem {d : ℕ} {ds : List ℕ} (h : d ∈ ds) : d ∈ sums ds := by
  induction ds with
  | nil => simp at h
  | cons e ds ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact mem_union_right _ (mem_image.mpr ⟨0,zero_mem _,Nat.add_zero _⟩)
    · exact mem_union_left _ (ih h)

theorem no_one {n : ℕ} (h : admissible n) : 1 ∉ Nat.digits 10 n :=
  fun h1 => h.2 1 (digit_mem h1) (by decide) (one_dvd n)

private theorem sums_zeroes (k : ℕ) (ds : List ℕ) :
    sums (List.replicate k 0 ++ ds) = sums ds := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, sums, ih]

private theorem witness (k : ℕ) : admissible (3 + 10^(1+k)*2) := by
  have h := Nat.digits_append_zeroes_append_digits (b:=10) (k:=k) (n:=3) (m:=2)
    (by decide) (by decide)
  have h3 : Nat.digits 10 3 = [3] := by decide
  have h2 : Nat.digits 10 2 = [2] := by decide
  rw [h3,h2] at h
  change [3] ++ List.replicate k 0 ++ [2] = Nat.digits 10 (3+10^(1+k)*2) at h
  refine ⟨by positivity, ?_⟩
  rw [← h]
  intro s hs hp
  change s ∈ sums (List.replicate k 0 ++ [2]) ∪
    (sums (List.replicate k 0 ++ [2])).image (3+·) at hs
  rw [sums_zeroes] at hs
  have e : sums [2] ∪ (sums [2]).image (3+·) = {0,2,3,5} := by decide
  rw [e] at hs
  simp only [mem_insert, mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · contradiction
  · omega
  · have hmod : (3+10^(1+k)*2)%3=2 := by
      simp [Nat.mul_mod, Nat.pow_mod 10 _ 3]
    omega
  · rw [pow_add]; simp; omega

theorem infinite_admissible : (Set.ofPred admissible).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro k
  refine ⟨_,witness k,?_⟩
  have h : 1+k < 10^(1+k) := Nat.lt_pow_self (by decide)
  omega

/-- Values representable by a padded decimal string of length k without a one. -/
def words : ℕ → Finset ℕ
  | 0 => {0}
  | k+1 => ((words k) ×ˢ ((range 10).erase 1)).image (fun p => 10*p.1+p.2)

private theorem words_card (k : ℕ) : (words k).card ≤ 9^k := by
  induction k with
  | zero => simp [words]
  | succ k ih =>
    have hd : ((range 10).erase 1).card = 9 := by decide
    calc
      _ ≤ _ := Finset.card_image_le
      _ = (words k).card * 9 := by rw [card_product,hd]
      _ ≤ 9^(k+1) := by rw [pow_succ]; omega

private theorem word_of_no_one {n k : ℕ} (hn : n < 10^k) (h : 1 ∉ Nat.digits 10 n) :
    n ∈ words k := by
  induction k generalizing n with
  | zero =>
    have : n=0 := by simpa using hn
    subst n
    simp [words]
  | succ k ih =>
    have hq : n/10 < 10^k := by rw [Nat.div_lt_iff_lt_mul (by decide), ← pow_succ]; exact hn
    have hh : n%10 ≠ 1 ∧ 1 ∉ Nat.digits 10 (n/10) := by
      by_cases hn0 : n=0
      · simp [hn0]
      · rw [Nat.digits_eq_cons_digits_div (by decide) hn0,List.mem_cons,not_or] at h
        exact ⟨Ne.symm h.1,h.2⟩
    exact mem_image.mpr ⟨(n/10,n%10),mem_product.mpr
      ⟨ih hq hh.2,mem_erase.mpr ⟨hh.1,mem_range.mpr (Nat.mod_lt _ (by decide))⟩⟩,
      Nat.div_add_mod n 10⟩

theorem few (k : ℕ) : @Nat.count admissible (Classical.decPred _) (10^k) ≤ 9^k := by
  classical
  rw [Nat.count_eq_card_filter_range]
  exact (Finset.card_le_card (fun n hn => word_of_no_one (mem_range.mp (mem_filter.mp hn).1)
    (no_one (mem_filter.mp hn).2))).trans (words_card k)

end Conjectures.DigitSubset

/-! # Comparison of the prime count and nine-digit alphabets -/
namespace Conjectures.DigitSubset
open Filter Real Topology

theorem prime_blocks (t : ℕ) :
    ∀ᶠ d : ℕ in atTop, 9^(d+t) < Nat.primeCounting (10^d) := by
  have h₁ := tendsto_self_mul_const_pow_of_lt_one (r:=(9/10:ℝ)) (by norm_num) (by norm_num)
  have h₂ := tendsto_self_mul_const_pow_of_lt_one (r:=(1/10:ℝ)) (by norm_num) (by norm_num)
  have h₃ := tendsto_pow_atTop_nhds_zero_of_lt_one (r:=(1/10:ℝ)) (by norm_num) (by norm_num)
  have small : Tendsto (fun d : ℕ =>
      ((d:ℝ)*(9/10:ℝ)^d)*((9:ℝ)^t*log 10) +
      ((d:ℝ)*(1/10:ℝ)^d + (1/10:ℝ)^d)*log 10) atTop (𝓝 0) := by
    simpa using (h₁.mul_const ((9:ℝ)^t*log 10)).add ((h₂.add h₃).mul_const (log 10))
  filter_upwards [small.eventually_lt_const (log_pos (by norm_num : (1:ℝ)<2)),
    eventually_ge_atTop 1] with d hd hdpos
  have hpow : (0:ℝ)<10^d := by positivity
  have hten : (1:ℝ)<10^d := one_lt_pow₀ (by norm_num) (by omega)
  have hlog : log ((10:ℝ)^d+1) ≤ ((d:ℝ)+1)*log 10 := by
    rw [← Nat.cast_one (R:=ℝ), ← Nat.cast_add, ← Real.log_pow]
    apply Real.log_le_log (by positivity)
    rw [pow_succ]
    norm_num only [Nat.cast_one] at *
    linarith
  have hscaled := (mul_lt_mul_of_pos_right hd hpow)
  rw [div_pow,div_pow,one_pow] at hscaled
  field_simp at hscaled
  have hraw : (9:ℝ)^(d+t) * log (10^d) < (10:ℝ)^d*log 2-log ((10:ℝ)^d+1) := by
    rw [pow_add,Real.log_pow]
    nlinarith
  have hp := Chebyshev.pi_ge (10^d)
  push_cast at hp
  have hr := (lt_div_iff₀ (log_pos hten)).2 hraw |>.trans_le hp
  exact_mod_cast hr

end Conjectures.DigitSubset

/-! # Pimentel's digit-subset sequence outgrows the primes -/
namespace Conjectures.DigitSubset
open Filter Topology

theorem dominates (M : ℕ) :
    ∀ᶠ n : ℕ in atTop, M * Nat.nth Nat.Prime n < Nat.nth admissible n := by
  classical
  obtain ⟨D,hD⟩ := eventually_atTop.mp (prime_blocks (M+2))
  filter_upwards [eventually_ge_atTop (10^D)] with n hn
  let p := Nat.nth Nat.Prime n
  let d := Nat.log 10 p
  have pp : p.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n
  have hnp : n ≤ p := Nat.le_nth fun hf => (Nat.infinite_setOfPred_prime hf).elim
  have hDd : D ≤ d := calc
    D = Nat.log 10 (10^D) := (Nat.log_pow (by decide) D).symm
    _ ≤ d := Nat.log_mono_right (hn.trans hnp)
  have hcnt : Nat.primeCounting (10^d) ≤ n+1 := calc
    _ ≤ Nat.primeCounting p := Nat.monotone_primeCounting (Nat.pow_log_le_self _ pp.ne_zero)
    _ = n+1 := Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime n
  have hc := (few (d+(M+2))).trans_lt (hD d hDd)
  have hi : 10^(d+(M+2)) ≤ Nat.nth admissible n :=
    (Nat.count_le_iff_le_nth infinite_admissible).mp (by omega)
  have hp : p < 10^(d+1) := Nat.lt_pow_succ_log_self (by decide) _
  have hm : M < 10^(M+1) := lt_trans (Nat.lt_succ_self _) (Nat.lt_pow_self (by decide))
  calc
    _ ≤ (10^(M+1))*p := Nat.mul_le_mul_right _ hm.le
    _ < (10^(M+1))*10^(d+1) := Nat.mul_lt_mul_of_pos_left hp (by positivity)
    _ = 10^(d+(M+2)) := by rw [← pow_add]; congr 1; omega
    _ ≤ _ := hi

theorem ratio_tends_to_infinity :
    Tendsto (fun n : ℕ => (Nat.nth admissible n : ℝ) / Nat.nth Nat.Prime n) atTop atTop := by
  apply tendsto_atTop.2
  intro r
  obtain ⟨M,hM⟩ := exists_nat_gt r
  filter_upwards [dominates M] with n hn
  have hp := (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n).pos
  have hp' : (0:ℝ)<Nat.nth Nat.Prime n := by exact_mod_cast hp
  exact hM.le.trans ((le_div_iff₀ hp').mpr (by exact_mod_cast hn.le))

end Conjectures.DigitSubset

theorem OMA.solution : type_of% @OMA.S_oeis_a382237.main := ⟨Conjectures.DigitSubset.infinite_admissible, Conjectures.DigitSubset.ratio_tends_to_infinity⟩
