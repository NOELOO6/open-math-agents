import OMAReductions.R_Erdos1052_erdos_1052_R11_H2_R4
import Mathlib.Tactic

/-!
# Proof of `Erdos1052.erdos_1052.R11.H2.R4.H1`

For any unitary perfect number `n` divisible by `5` satisfying the exact `5`-adic valuation
conservation law `val_five_balance`, we establish:
1. `1 ≤ n.factorization 5`, from `5 ∣ n` and `n ≠ 0`.
2. `padicValNat 2 n % 4 = 2 ↔ 5 ∣ 2 ^ padicValNat 2 n + 1`, by periodicity of `2 ^ k mod 5`
   modulo `4`.
3. The count of primes `p ∈ (n.primeFactors.erase 2).erase 5` with `p ^ n.factorization p % 5 = 4`,
   plus `1` if `padicValNat 2 n % 4 = 2`, is at most `n.factorization 5`, since each such term
   contributes at least `1` to the `5`-adic valuation sum on the right-hand side of the balance
   identity.
-/

open scoped BigOperators

private lemma pow_two_mod_five_eq (k : ℕ) : 2 ^ k % 5 = 2 ^ (k % 4) % 5 := by
  conv_lhs => rw [← Nat.div_add_mod k 4]
  rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
  have h16 : 2 ^ 4 % 5 = 1 := by decide
  rw [h16, one_pow, Nat.one_mod, one_mul, Nat.mod_mod]

private lemma mod_four_eq_two_iff_five_dvd (a : ℕ) : a % 4 = 2 ↔ 5 ∣ 2 ^ a + 1 := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, pow_two_mod_five_eq a]
  have hlt : a % 4 < 4 := Nat.mod_lt a (by decide)
  interval_cases h : a % 4 <;> decide

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R11_H2_R4.H1 := by
  intro n hn h5 hbal
  have hn0 : n ≠ 0 := hn.2.ne'
  have hp5 : Nat.Prime 5 := by decide
  have hv5_pos : 1 ≤ n.factorization 5 :=
    Nat.succ_le_of_lt (hp5.factorization_pos_of_dvd hn0 h5)
  have hiff : padicValNat 2 n % 4 = 2 ↔ 5 ∣ 2 ^ padicValNat 2 n + 1 :=
    mod_four_eq_two_iff_five_dvd (padicValNat 2 n)
  refine ⟨hv5_pos, hiff, ?_⟩
  set S := (n.primeFactors.erase 2).erase 5
  set F := S.filter (fun p => p ^ n.factorization p % 5 = 4)
  have h2_le : (if padicValNat 2 n % 4 = 2 then 1 else 0) ≤
      (1 + 2 ^ padicValNat 2 n).factorization 5 := by
    split_ifs with ha
    · have hdvd : 5 ∣ 1 + 2 ^ padicValNat 2 n := by
        rw [add_comm]
        exact hiff.mp ha
      exact Nat.succ_le_of_lt (hp5.factorization_pos_of_dvd (by positivity) hdvd)
    · exact Nat.zero_le _
  have hF_le : F.card ≤ ∑ p ∈ S, (1 + p ^ n.factorization p).factorization 5 := by
    calc
      F.card = ∑ _p ∈ F, 1 := Finset.card_eq_sum_ones F
      _ ≤ ∑ p ∈ F, (1 + p ^ n.factorization p).factorization 5 := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hmod : p ^ n.factorization p % 5 = 4 := (Finset.mem_filter.mp hp).2
        have hdvd : 5 ∣ 1 + p ^ n.factorization p := by
          rw [Nat.dvd_iff_mod_eq_zero]
          omega
        exact Nat.succ_le_of_lt (hp5.factorization_pos_of_dvd (by positivity) hdvd)
      _ ≤ ∑ p ∈ S, (1 + p ^ n.factorization p).factorization 5 :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  rw [hbal]
  omega
