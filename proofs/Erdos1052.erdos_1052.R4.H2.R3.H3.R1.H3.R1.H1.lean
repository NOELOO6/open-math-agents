import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R3_H3_R1_H3_R1

-- Proof of Erdos1052.erdos_1052.R4.H2.R3.H3.R1.H3.R1.H1
-- Unitary divisor sum identity: IsUnitaryPerfect n ↔ 0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n.

namespace OMA.P_Erdos1052_R4_H2_R3_H3_R1_H3_R1_H1

open Finset
open scoped BigOperators

private lemma prod_primeFactors_pow_eq (n : ℕ) (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  rw [← Nat.support_factorization]
  exact Nat.factorization_prod_pow_eq_self hn

private lemma primeFactors_prod_pow (e : ℕ → ℕ) (T : Finset ℕ)
    (hp : ∀ p ∈ T, p.Prime) (he : ∀ p ∈ T, e p ≠ 0) :
    (∏ p ∈ T, p ^ e p).primeFactors = T := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have haP : a.Prime := hp a (mem_insert_self a S)
    have hSP : ∀ p ∈ S, p.Prime := fun p h => hp p (mem_insert_of_mem h)
    have hSe : ∀ p ∈ S, e p ≠ 0 := fun p h => he p (mem_insert_of_mem h)
    have hne1 : a ^ e a ≠ 0 := pow_ne_zero _ haP.ne_zero
    have hne2 : ∏ p ∈ S, p ^ e p ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p h => pow_ne_zero _ (hSP p h).ne_zero
    rw [Finset.prod_insert ha, Nat.primeFactors_mul hne1 hne2,
      Nat.primeFactors_pow _ (he a (mem_insert_self a S)), haP.primeFactors, ih hSP hSe]
    exact (Finset.insert_eq a S).symm

private lemma unitary_divisor_sum_eq (n : ℕ) (hn : 0 < n) :
    (∑ d ∈ Erdos1052.properUnitaryDivisors n, d) + n =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  classical
  have hn0 : n ≠ 0 := hn.ne'
  have hPrime : ∀ p ∈ n.primeFactors, p.Prime := fun _ h => Nat.prime_of_mem_primeFactors h
  have hExp : ∀ p ∈ n.primeFactors, n.factorization p ≠ 0 := fun _ h => by
    have hm := Nat.mem_primeFactors.mp h
    exact (hm.1.factorization_pos_of_dvd hm.2.2 hm.2.1).ne'
  let U : Finset ℕ := (Finset.Icc 1 n).filter (fun d => d ∣ n ∧ d.Coprime (n / d))
  have hU_eq : U = insert n (Erdos1052.properUnitaryDivisors n) := by
    dsimp only [U, Erdos1052.properUnitaryDivisors]
    rw [← Finset.Ico_insert_right hn, Finset.filter_insert,
      if_pos ⟨dvd_rfl, by rw [Nat.div_self hn]; exact Nat.coprime_one_right n⟩]
  have hnotmem : n ∉ Erdos1052.properUnitaryDivisors n := by
    simp [Erdos1052.properUnitaryDivisors]
  have hsumU : (∑ d ∈ Erdos1052.properUnitaryDivisors n, d) + n = ∑ d ∈ U, d := by
    rw [hU_eq, Finset.sum_insert hnotmem, add_comm]
  have hbij : ∑ T ∈ n.primeFactors.powerset, ∏ p ∈ T, p ^ n.factorization p = ∑ d ∈ U, d := by
    refine Finset.sum_nbij' (fun T => ∏ p ∈ T, p ^ n.factorization p) (fun d => d.primeFactors)
      ?_ ?_ ?_ ?_ ?_
    · intro T hT
      have hTsub : T ⊆ n.primeFactors := Finset.mem_powerset.mp hT
      have hsplit : (∏ p ∈ n.primeFactors \ T, p ^ n.factorization p) *
          (∏ p ∈ T, p ^ n.factorization p) = n := by
        rw [Finset.prod_sdiff hTsub, prod_primeFactors_pow_eq n hn0]
      have hdpos : 0 < ∏ p ∈ T, p ^ n.factorization p :=
        Finset.prod_pos fun p hp => pow_pos (hPrime p (hTsub hp)).pos _
      have hdvd : (∏ p ∈ T, p ^ n.factorization p) ∣ n := Dvd.intro_left _ hsplit
      have hquot : n / (∏ p ∈ T, p ^ n.factorization p) =
          ∏ p ∈ n.primeFactors \ T, p ^ n.factorization p :=
        Nat.div_eq_of_eq_mul_left hdpos hsplit.symm
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hdpos, Nat.le_of_dvd hn hdvd⟩, hdvd, ?_⟩
      rw [hquot]
      refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
      have hqm := Finset.mem_sdiff.mp hq
      exact Nat.coprime_pow_primes _ _ (hPrime p (hTsub hp)) (hPrime q hqm.1)
        (fun h => hqm.2 (h ▸ hp))
    · intro d hd
      have hdm := Finset.mem_filter.mp hd
      exact Finset.mem_powerset.mpr (Nat.primeFactors_mono hdm.2.1 hn0)
    · intro T hT
      have hTsub : T ⊆ n.primeFactors := Finset.mem_powerset.mp hT
      exact primeFactors_prod_pow n.factorization T
        (fun p hp => hPrime p (hTsub hp)) (fun p hp => hExp p (hTsub hp))
    · intro d hd
      obtain ⟨hdIcc, hdn, hcop⟩ := Finset.mem_filter.mp hd
      have hdpos : 0 < d := (Finset.mem_Icc.mp hdIcc).1
      have hd0 : d ≠ 0 := hdpos.ne'
      have hq0 : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn hdn) hdpos).ne'
      have hmul : n = d * (n / d) := (Nat.mul_div_cancel' hdn).symm
      have hfeq : ∀ p ∈ d.primeFactors, n.factorization p = d.factorization p := by
        intro p hp
        have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
        have hndvd : ¬ p ∣ n / d := by
          intro h
          have hg := Nat.dvd_gcd hpd h
          rw [hcop.gcd_eq_one] at hg
          exact hpp.not_dvd_one hg
        conv_lhs => rw [hmul]
        rw [Nat.factorization_mul hd0 hq0, Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd hndvd, add_zero]
      calc ∏ p ∈ d.primeFactors, p ^ n.factorization p
          = ∏ p ∈ d.primeFactors, p ^ d.factorization p :=
            Finset.prod_congr rfl fun p hp => by rw [hfeq p hp]
        _ = d := prod_primeFactors_pow_eq d hd0
    · intro _ _
      rfl
  rw [hsumU, ← hbij, Finset.prod_one_add]

theorem main_proof : OMA.R_Erdos1052_erdos_1052_R4_H2_R3_H3_R1_H3_R1.H1 := by
  intro n
  constructor
  · rintro ⟨hsum, hpos⟩
    refine ⟨hpos, ?_⟩
    rw [← unitary_divisor_sum_eq n hpos, hsum]
    ring
  · rintro ⟨hpos, hprod⟩
    refine ⟨?_, hpos⟩
    have h := unitary_divisor_sum_eq n hpos
    omega

end OMA.P_Erdos1052_R4_H2_R3_H3_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H2_R3_H3_R1_H3_R1.H1 :=
  OMA.P_Erdos1052_R4_H2_R3_H3_R1_H3_R1_H1.main_proof
