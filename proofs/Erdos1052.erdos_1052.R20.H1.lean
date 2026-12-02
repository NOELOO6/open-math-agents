import OMAReductions.R_Erdos1052_erdos_1052_R20
import Mathlib.Tactic

/-!
# Proof of `Erdos1052.erdos_1052.R20.H1`

Establishes the modulo-`5` divisibility criterion for `1 + p ^ e` (`p ≠ 5` prime, `1 ≤ e`)
and the resulting `5`-adic conservation law across the pentadic donor set `D₅(n)` for any
positive `n` satisfying `∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n`.
-/

open scoped BigOperators Finset

private lemma pow_four_mod_five_eq_one {a : ℕ} (ha : a % 5 ≠ 0) : (a ^ 4) % 5 = 1 := by
  have hlt : a % 5 < 5 := Nat.mod_lt a (by decide)
  rw [Nat.pow_mod]
  interval_cases h : a % 5 <;> simp_all

private lemma pow_mod_five_periodic {a e : ℕ} (ha : a % 5 ≠ 0) :
    (a ^ e) % 5 = (a ^ (e % 4)) % 5 := by
  conv_lhs => rw [← Nat.div_add_mod e 4]
  rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod, pow_four_mod_five_eq_one ha, one_pow,
    Nat.one_mod, one_mul, Nat.mod_mod]

private lemma five_dvd_one_add_pow_iff {p e : ℕ} (hp : p.Prime) (hp5 : p ≠ 5) (_he : 1 ≤ e) :
    5 ∣ 1 + p ^ e ↔ (p % 5 = 4 ∧ e % 2 = 1) ∨ ((p % 5 = 2 ∨ p % 5 = 3) ∧ e % 4 = 2) := by
  have hmod_ne : p % 5 ≠ 0 := by
    intro h0
    have hdvd : 5 ∣ p := Nat.dvd_of_mod_eq_zero h0
    exact hp5 ((Nat.prime_dvd_prime_iff_eq Nat.prime_five hp).mp hdvd).symm
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, pow_mod_five_periodic hmod_ne, ← Nat.add_mod,
    Nat.add_mod, Nat.pow_mod]
  have hp_lt : p % 5 < 5 := Nat.mod_lt p (by decide)
  have he_lt : e % 4 < 4 := Nat.mod_lt e (by decide)
  have he2 : e % 2 = (e % 4) % 2 := by omega
  rw [he2]
  interval_cases hp_m : p % 5 <;> interval_cases he_m : e % 4 <;> simp_all

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R20.H1 := by
  refine ⟨fun p e hp hp5 he => five_dvd_one_add_pow_iff hp hp5 he, ?_⟩
  intro n hn hbal
  dsimp only
  set D₅ : Finset ℕ := (n.primeFactors.erase 5).filter (fun p =>
    (p % 5 = 4 ∧ n.factorization p % 2 = 1) ∨
    ((p % 5 = 2 ∨ p % 5 = 3) ∧ n.factorization p % 4 = 2)) with hD₅_def
  have hD₅_sub : D₅ ⊆ n.primeFactors :=
    (Finset.filter_subset _ _).trans (Finset.erase_subset 5 n.primeFactors)
  have hfac_2n : (2 * n).factorization 5 = n.factorization 5 := by
    rw [Nat.factorization_mul (by decide) hn.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 5 ∣ 2), zero_add]
  have hfac_prod : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 5 =
      ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 5 := by
    rw [Nat.factorization_prod (fun p _ => by positivity), Finsupp.finsetSum_apply]
  have hmem_iff : ∀ p ∈ n.primeFactors, 5 ∣ 1 + p ^ n.factorization p ↔ p ∈ D₅ := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_pos : 1 ≤ n.factorization p :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hp))
    by_cases hp5 : p = 5
    · subst hp5
      have hnot_mem : 5 ∉ D₅ := by
        simp [hD₅_def]
      have hnot_dvd : ¬ 5 ∣ 1 + 5 ^ n.factorization 5 := by
        intro h5
        have hpow : 5 ∣ 5 ^ n.factorization 5 := dvd_pow_self 5 (by omega)
        have h1 : 5 ∣ 1 := (Nat.dvd_add_left hpow).mp h5
        omega
      exact ⟨fun h => absurd h hnot_dvd, fun h => absurd h hnot_mem⟩
    · rw [five_dvd_one_add_pow_iff hp_prime hp5 hp_pos]
      simp [hD₅_def, hp, hp5]
  have hsum : n.factorization 5 = ∑ p ∈ D₅, (1 + p ^ n.factorization p).factorization 5 := by
    rw [← hfac_2n, ← hbal, hfac_prod]
    symm
    refine Finset.sum_subset hD₅_sub fun p hp hpnot => ?_
    have hndvd : ¬ 5 ∣ 1 + p ^ n.factorization p := mt (hmem_iff p hp).mp hpnot
    exact Nat.factorization_eq_zero_of_not_dvd hndvd
  have hge1 : ∀ p ∈ D₅, 1 ≤ (1 + p ^ n.factorization p).factorization 5 := by
    intro p hp
    have hdvd : 5 ∣ 1 + p ^ n.factorization p := (hmem_iff p (hD₅_sub hp)).mpr hp
    exact (Nat.prime_five.dvd_iff_one_le_factorization (by positivity)).mp hdvd
  have hcard : D₅.card ≤ n.factorization 5 := by
    rw [hsum]
    calc D₅.card = ∑ _p ∈ D₅, 1 := by simp
      _ ≤ ∑ p ∈ D₅, (1 + p ^ n.factorization p).factorization 5 := Finset.sum_le_sum hge1
  have h5empty : ¬ 5 ∣ n ↔ D₅ = ∅ := by
    constructor
    · intro hndvd
      have h0 : n.factorization 5 = 0 := Nat.factorization_eq_zero_of_not_dvd hndvd
      exact Finset.card_eq_zero.mp (by omega)
    · intro hempty
      rw [hempty, Finset.sum_empty] at hsum
      intro hdvd
      have hpos := (Nat.prime_five.dvd_iff_one_le_factorization hn.ne').mp hdvd
      omega
  have hmod2 : padicValNat 2 n % 4 = 2 → 5 ∣ n := by
    intro hmod
    have h2eq : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
    have h2pos : n.factorization 2 ≠ 0 := by omega
    have h2mem : 2 ∈ n.primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]
      exact h2pos
    have h2D : 2 ∈ D₅ := by
      simp only [hD₅_def, Finset.mem_filter, Finset.mem_erase]
      refine ⟨⟨by decide, h2mem⟩, Or.inr ⟨Or.inl (by decide), by omega⟩⟩
    by_contra hndvd
    have hempty := h5empty.mp hndvd
    rw [hempty] at h2D
    simp at h2D
  have hfac1 : n.factorization 5 = 1 ↔
      ∃ p₀ : ℕ, D₅ = {p₀} ∧ (1 + p₀ ^ n.factorization p₀).factorization 5 = 1 := by
    constructor
    · intro h1
      have hne : D₅ ≠ ∅ := by
        intro hempty
        rw [hempty, Finset.sum_empty] at hsum
        omega
      have hpos : 0 < D₅.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
      have hc1 : D₅.card = 1 := by omega
      obtain ⟨p₀, hp₀⟩ := Finset.card_eq_one.mp hc1
      refine ⟨p₀, hp₀, ?_⟩
      rw [hp₀, Finset.sum_singleton] at hsum
      omega
    · rintro ⟨p₀, hp₀, hv1⟩
      rw [hsum, hp₀, Finset.sum_singleton, hv1]
  exact ⟨hsum, hcard, h5empty, hmod2, hfac1⟩
