import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R2_H1_R1_H2_R1
import Mathlib

/-!
# Proof of `Erdos1052.erdos_1052.R5.H2.R2.H1.R1.H2.R1.H1`

Odd-prime Lifting-The-Exponent (LTE) formula splitting `v_q(1 + p^e)` into
`v_q(p^(q - 1) - 1) + v_q(e)`.
-/

-- Credit: @NOELOO6

namespace OMA_Proof_Erdos1052_R5_LTE

private lemma geom_sum_nat (a k : ℕ) (ha : 1 ≤ a) :
    a ^ k - 1 = (a - 1) * ∑ i ∈ Finset.range k, a ^ i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ← ih, Nat.sub_mul, one_mul, pow_succ']
    have h1 : 1 ≤ a ^ k := Nat.one_le_pow k a (by omega)
    have h2 : a ^ k ≤ a * a ^ k := Nat.le_mul_of_pos_left _ (by omega)
    omega

private lemma lte_coprime {q a k : ℕ} (hq : q.Prime) (ha : 2 ≤ a) (hqa : q ∣ a - 1)
    (hk : 0 < k) (hqk : ¬ q ∣ k) :
    (a ^ k - 1).factorization q = (a - 1).factorization q := by
  haveI : Fact q.Prime := ⟨hq⟩
  let S : ℕ := ∑ i ∈ Finset.range k, a ^ i
  have hprod : a ^ k - 1 = (a - 1) * S := geom_sum_nat a k (by omega)
  have ha1_ne : a - 1 ≠ 0 := by omega
  have hS_ne : S ≠ 0 := by
    have h0 : 0 ∈ Finset.range k := Finset.mem_range.mpr hk
    have hle : a ^ 0 ≤ S := Finset.single_le_sum (fun _ _ => Nat.zero_le _) h0
    simp only [pow_zero] at hle
    omega
  have hcast_a : (a : ZMod q) = 1 := by
    rcases hqa with ⟨c, hc⟩
    have ha_eq : a = 1 + q * c := by omega
    rw [ha_eq]
    push_cast
    simp
  have hcast_S : (S : ZMod q) = (k : ZMod q) := by
    dsimp only [S]
    rw [Nat.cast_sum]
    have hterm : ∀ i ∈ Finset.range k, ((a ^ i : ℕ) : ZMod q) = (1 : ZMod q) := by
      intro i _
      rw [Nat.cast_pow, hcast_a, one_pow]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have hq_not_S : ¬ q ∣ S := by
    intro hd
    have hz : (S : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff S q).mpr hd
    rw [hcast_S] at hz
    exact hqk ((ZMod.natCast_eq_zero_iff k q).mp hz)
  rw [hprod, Nat.factorization_mul ha1_ne hS_ne, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hq_not_S, add_zero]

private lemma lte_prime {q a : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (ha : 2 ≤ a) (hqa : q ∣ a - 1) :
    (a ^ q - 1).factorization q = (a - 1).factorization q + 1 := by
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  let m : ℕ := a - 1
  have hm_pos : 0 < m := by omega
  have hqm : q ∣ m := hqa
  have ha_eq : a = m + 1 := by omega
  have hbin : a ^ q = (∑ j ∈ Finset.range q, q.choose (j + 1) * m ^ (j + 1)) + 1 := by
    rw [ha_eq, add_pow]
    simp only [Nat.cast_id]
    have hrew : ∀ i ∈ Finset.range (q + 1),
        m ^ i * 1 ^ (q - i) * q.choose i = q.choose i * m ^ i := by
      intro i _; simp [mul_comm]
    rw [Finset.sum_congr rfl hrew, Finset.sum_range_succ']
    simp
  have hsub : a ^ q - 1 = m * ∑ j ∈ Finset.range q, q.choose (j + 1) * m ^ j := by
    rw [hbin, Nat.add_sub_cancel, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_succ']
    ring
  let T : ℕ := ∑ j ∈ Finset.range q, q.choose (j + 1) * m ^ j
  have hT_split : T = (∑ j ∈ Finset.range (q - 1), q.choose (j + 2) * m ^ (j + 1)) + q := by
    dsimp only [T]
    have hq_eq : q = (q - 1) + 1 := by omega
    conv_lhs => rw [hq_eq]
    rw [Finset.sum_range_succ']
    simp [Nat.choose_one_right, ← hq_eq]
  let R : ℕ := ∑ j ∈ Finset.range (q - 1), q.choose (j + 2) * m ^ (j + 1)
  have hq2_dvd_R : q ^ 2 ∣ R := by
    dsimp only [R]
    refine Finset.dvd_sum fun j hj => ?_
    have hjlt : j < q - 1 := Finset.mem_range.mp hj
    by_cases hlast : j + 2 < q
    · have h1 : q ∣ q.choose (j + 2) := hq.dvd_choose_self (by omega) hlast
      have h2 : q ∣ m ^ (j + 1) := dvd_pow hqm (by omega)
      rw [sq]
      exact mul_dvd_mul h1 h2
    · have hj_ge : 2 ≤ j + 1 := by omega
      have h2 : q ^ 2 ∣ m ^ (j + 1) :=
        dvd_trans (pow_dvd_pow_of_dvd hqm 2) (pow_dvd_pow m hj_ge)
      exact dvd_mul_of_dvd_right h2 _
  have hT_eq : T = R + q := hT_split
  have hT_ne : T ≠ 0 := by omega
  have hq_dvd_T : q ∣ T := by
    rw [hT_eq]
    exact dvd_add (dvd_trans (dvd_pow_self q (by norm_num)) hq2_dvd_R) (dvd_refl q)
  have hq2_not_T : ¬ q ^ 2 ∣ T := by
    intro hdiv
    rw [hT_eq] at hdiv
    have hqq : q ^ 2 ∣ q := (Nat.dvd_add_right hq2_dvd_R).mp hdiv
    have hle : q ^ 2 ≤ q := Nat.le_of_dvd hq.pos hqq
    nlinarith
  have hT_fac : T.factorization q = 1 := by
    have hge1 : 1 ≤ T.factorization q :=
      (hq.pow_dvd_iff_le_factorization hT_ne).mp (by rwa [pow_one])
    have hlt2 : T.factorization q < 2 := by
      by_contra hge2
      push Not at hge2
      exact hq2_not_T ((hq.pow_dvd_iff_le_factorization hT_ne).mpr hge2)
    omega
  change (a ^ q - 1).factorization q = m.factorization q + 1
  rw [hsub, Nat.factorization_mul (Nat.ne_of_gt hm_pos) hT_ne, Finsupp.add_apply, hT_fac]

private lemma lte_pow {q a : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (ha : 2 ≤ a) (hqa : q ∣ a - 1) :
    ∀ n : ℕ, 0 < n → (a ^ n - 1).factorization q = (a - 1).factorization q + n.factorization q := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hqn : q ∣ n
    · rcases hqn with ⟨k, rfl⟩
      have hk_pos : 0 < k := by
        rcases Nat.eq_zero_or_pos k with rfl | hpos
        · simp at hn
        · exact hpos
      have hk_lt : k < q * k := lt_mul_of_one_lt_left hk_pos hq.one_lt
      have hak_ge2 : 2 ≤ a ^ k :=
        le_trans ha (by simpa [pow_one] using Nat.pow_le_pow_right (by omega : 0 < a) hk_pos)
      have hq_ak : q ∣ a ^ k - 1 := by
        rw [geom_sum_nat a k (by omega)]
        exact dvd_mul_of_dvd_left hqa _
      have h1 : (a ^ (q * k) - 1).factorization q = (a ^ k - 1).factorization q + 1 := by
        rw [mul_comm, pow_mul]
        exact lte_prime hq hq2 hak_ge2 hq_ak
      have h2 := ih k hk_lt hk_pos
      have h3 : (q * k).factorization q = k.factorization q + 1 := by
        rw [Nat.factorization_mul hq.ne_zero (Nat.ne_of_gt hk_pos), Finsupp.add_apply,
            hq.factorization_self, add_comm]
      omega
    · rw [lte_coprime hq ha hqa hn hqn, Nat.factorization_eq_zero_of_not_dvd hqn, add_zero]

private theorem main_proved :
    OMA.R_Erdos1052_erdos_1052_R5_H2_R2_H1_R1_H2_R1.H1 := by
  intro p q e hp hq hq2 he hq_dvd
  haveI : Fact q.Prime := ⟨hq⟩
  have hq_not_p : ¬ q ∣ p := by
    intro hqp
    have hpe : q ∣ p ^ e := dvd_pow hqp (Nat.ne_of_gt he)
    have h1 : q ∣ 1 := (Nat.dvd_add_left hpe).mp hq_dvd
    exact hq.not_dvd_one h1
  have hp_ne0 : (p : ZMod q) ≠ 0 := fun h => hq_not_p ((ZMod.natCast_eq_zero_iff p q).mp h)
  have hfermat : (p : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hp_ne0
  have hpe_neg : (p : ZMod q) ^ e = -1 := by
    have hz : ((1 + p ^ e : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hq_dvd
    push_cast at hz
    exact eq_neg_of_add_eq_zero_right hz
  have hp2e_one : (p : ZMod q) ^ (2 * e) = 1 := by
    rw [mul_comm, pow_mul, hpe_neg]
    ring
  have hpe_ge1 : 1 ≤ p ^ e := Nat.one_le_pow e p hp.pos
  have hq_not_sub : ¬ q ∣ p ^ e - 1 := by
    intro hsub
    have hz : ((p ^ e - 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hsub
    rw [Nat.cast_sub hpe_ge1, Nat.cast_pow, Nat.cast_one, hpe_neg] at hz
    have h2z : ((2 : ℕ) : ZMod q) = 0 := by
      have : (-1 : ZMod q) - 1 = -((2 : ℕ) : ZMod q) := by push_cast; ring
      rw [this, neg_eq_zero] at hz
      exact hz
    have hq_dvd2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h2z
    have hle2 : q ≤ 2 := Nat.le_of_dvd (by norm_num) hq_dvd2
    have := hq.two_le
    omega
  have hdiff_sq : p ^ (2 * e) - 1 = (p ^ e - 1) * (1 + p ^ e) := by
    zify [hpe_ge1, Nat.one_le_pow (2 * e) p hp.pos]
    rw [mul_comm 2 e, pow_mul]
    ring
  have hpe_ge2 : 2 ≤ p ^ e :=
    le_trans hp.two_le (by simpa [pow_one] using Nat.pow_le_pow_right hp.pos he)
  have hfac_2e : (1 + p ^ e).factorization q = (p ^ (2 * e) - 1).factorization q := by
    rw [hdiff_sq, Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hq_not_sub, zero_add]
  let d : ℕ := orderOf (p : ZMod q)
  have hd_dvd_q1 : d ∣ q - 1 := orderOf_dvd_of_pow_eq_one hfermat
  have hd_dvd_2e : d ∣ 2 * e := orderOf_dvd_of_pow_eq_one hp2e_one
  have hq1_pos : 0 < q - 1 := by have := hq.two_le; omega
  have hd_pos : 0 < d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    rw [hd0, zero_dvd_iff] at hd_dvd_q1
    omega
  have hpd_ge1 : 1 ≤ p ^ d := Nat.one_le_pow d p hp.pos
  have hpd_ge2 : 2 ≤ p ^ d :=
    le_trans hp.two_le (by simpa [pow_one] using Nat.pow_le_pow_right hp.pos hd_pos)
  have hq_dvd_pd : q ∣ p ^ d - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hpd_ge1, Nat.cast_pow, Nat.cast_one]
    have h1 : (p : ZMod q) ^ d = 1 := pow_orderOf_eq_one (p : ZMod q)
    rw [h1, sub_self]
  rcases hd_dvd_q1 with ⟨m, hm⟩
  rcases hd_dvd_2e with ⟨k, hk⟩
  have hm_pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · simp at hm; omega
    · exact hpos
  have hk_pos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp at hk; omega
    · exact hpos
  have hfac_q1 : (p ^ (q - 1) - 1).factorization q = (p ^ d - 1).factorization q := by
    rw [hm, pow_mul, lte_pow hq hq2 hpd_ge2 hq_dvd_pd m hm_pos]
    have hq_not_m : ¬ q ∣ m := by
      intro hqm
      have hle : q ≤ m := Nat.le_of_dvd hm_pos hqm
      have hm_le : m ≤ q - 1 := by
        rw [hm]
        exact Nat.le_mul_of_pos_left m hd_pos
      omega
    rw [Nat.factorization_eq_zero_of_not_dvd hq_not_m, add_zero]
  have hfac_2e_lte : (p ^ (2 * e) - 1).factorization q =
      (p ^ d - 1).factorization q + k.factorization q := by
    rw [hk, pow_mul]
    exact lte_pow hq hq2 hpd_ge2 hq_dvd_pd k hk_pos
  have hk_fac : k.factorization q = e.factorization q := by
    have h1 : (d * k).factorization q = (2 * e).factorization q := by rw [← hk]
    rw [Nat.factorization_mul (Nat.ne_of_gt hd_pos) (Nat.ne_of_gt hk_pos),
        Nat.factorization_mul (by norm_num) (Nat.ne_of_gt he),
        Finsupp.add_apply, Finsupp.add_apply] at h1
    have hq_not_d : ¬ q ∣ d := by
      intro hqd
      have hle : q ≤ d := Nat.le_of_dvd hd_pos hqd
      have hd_le : d ≤ q - 1 := by
        rw [hm]
        exact Nat.le_mul_of_pos_right d hm_pos
      omega
    have hq_not_2 : ¬ q ∣ 2 := by
      intro hq_2
      have hle : q ≤ 2 := Nat.le_of_dvd (by norm_num) hq_2
      have := hq.two_le
      omega
    rw [Nat.factorization_eq_zero_of_not_dvd hq_not_d,
        Nat.factorization_eq_zero_of_not_dvd hq_not_2, zero_add, zero_add] at h1
    exact h1
  rw [hfac_2e, hfac_2e_lte, hfac_q1, hk_fac]

end OMA_Proof_Erdos1052_R5_LTE

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R5_H2_R2_H1_R1_H2_R1.H1 :=
  OMA_Proof_Erdos1052_R5_LTE.main_proved
