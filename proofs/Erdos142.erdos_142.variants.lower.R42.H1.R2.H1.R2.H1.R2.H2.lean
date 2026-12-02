import OMAReductions.R_Erdos142_erdos_142_variants_lower_R42_H1_R2_H1_R2_H1_R2
import Mathlib.NumberTheory.Bertrand

/-!
# Prime-shift averaging in dyadic intervals (`Erdos142.erdos_142.variants.lower.R42.H1.R2.H1.R2.H1.R2.H2`)

Proves the prime-shift averaging bound using Erdős's central-binomial lower bound for the prime
count in `[2^j + 1, 4 * 2^j]`, Bertrand's postulate for small `j < 16`, and double counting over
shifts `t = p - s ∈ [1, 4 * 2^j]`.
-/

open Finset

private lemma four_pow_le_mul_centralBinom (m : ℕ) :
    4 ^ m ≤ (2 * m + 1) * (2 * m).choose m := by
  have hsum : ∑ k ∈ Finset.range (2 * m + 1), (2 * m).choose k = 4 ^ m := by
    rw [Nat.sum_range_choose, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  rw [← hsum]
  calc ∑ k ∈ Finset.range (2 * m + 1), (2 * m).choose k
      ≤ ∑ _k ∈ Finset.range (2 * m + 1), (2 * m).choose m := by
        refine Finset.sum_le_sum fun k _ => ?_
        simpa [Nat.mul_div_cancel_left m (by norm_num : 0 < 2)] using
          Nat.choose_le_middle k (2 * m)
    _ = (2 * m + 1) * (2 * m).choose m := by simp

private lemma choose_odd_le_four_pow (m : ℕ) :
    (2 * m + 1).choose m ≤ 4 ^ m := by
  have h1 : (2 * m + 1).choose m = (2 * m + 1).choose (m + 1) := by
    rw [← Nat.choose_symm (by omega : m ≤ 2 * m + 1)]
    congr 1
    omega
  have hsum : ∑ k ∈ Finset.range (2 * m + 2), (2 * m + 1).choose k = 2 * 4 ^ m := by
    rw [Nat.sum_range_choose, pow_succ, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm]
  have hmem1 : m ∈ Finset.range (2 * m + 2) := Finset.mem_range.mpr (by omega)
  have hmem2 : m + 1 ∈ Finset.range (2 * m + 2) := Finset.mem_range.mpr (by omega)
  have hsub : ({m, m + 1} : Finset ℕ) ⊆ Finset.range (2 * m + 2) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hle : ∑ k ∈ ({m, m + 1} : Finset ℕ), (2 * m + 1).choose k ≤
      ∑ k ∈ Finset.range (2 * m + 2), (2 * m + 1).choose k :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_pair (by omega : m ≠ m + 1), ← h1, hsum] at hle
  omega

private lemma prod_primes_Icc_le_four_pow (n : ℕ) :
    ∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, p ≤ 4 ^ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases le_or_gt n 2 with hsmall | hbig
    · interval_cases n
      · decide
      · decide
      · decide
    · rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have hm : 2 ≤ m := by omega
        have hnotp : ¬ Nat.Prime (m + m) := by
          intro hp
          have h2 : 2 ∣ m + m := ⟨m, by omega⟩
          rcases hp.eq_one_or_self_of_dvd 2 h2 with h1 | h2' <;> omega
        have heq : (Finset.Icc 1 (m + m)).filter Nat.Prime =
            (Finset.Icc 1 (m + m - 1)).filter Nat.Prime := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨h1, h2⟩, hp⟩
            have hne : p ≠ m + m := fun h => hnotp (h ▸ hp)
            exact ⟨⟨h1, by omega⟩, hp⟩
          · rintro ⟨⟨h1, h2⟩, hp⟩
            exact ⟨⟨h1, by omega⟩, hp⟩
        rw [heq]
        exact (ih (m + m - 1) (by omega)).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      · have hm : 1 ≤ m := by omega
        have hsplit : (Finset.Icc 1 (2 * m + 1)).filter Nat.Prime =
            (Finset.Icc 1 (m + 1)).filter Nat.Prime ∪
            (Finset.Icc (m + 2) (2 * m + 1)).filter Nat.Prime := by
          ext p
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨h1, h2⟩, hp⟩
            by_cases hle : p ≤ m + 1
            · exact Or.inl ⟨⟨h1, hle⟩, hp⟩
            · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
          · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩) <;> exact ⟨⟨by omega, by omega⟩, hp⟩
        have hdisj : Disjoint ((Finset.Icc 1 (m + 1)).filter Nat.Prime)
            ((Finset.Icc (m + 2) (2 * m + 1)).filter Nat.Prime) := by
          rw [Finset.disjoint_left]
          intro p h1 h2
          have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
          have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h2).1).1
          omega
        have hdvd_choose : ∀ p ∈ (Finset.Icc (m + 2) (2 * m + 1)).filter Nat.Prime,
            p ∣ (2 * m + 1).choose m := by
          intro p hp
          obtain ⟨hI, hpr⟩ := Finset.mem_filter.mp hp
          obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hI
          have hfac : (2 * m + 1).choose m * m.factorial * (m + 1).factorial =
              (2 * m + 1).factorial := by
            have := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m + 1)
            simpa [show 2 * m + 1 - m = m + 1 by omega] using this
          have hp_dvd : p ∣ (2 * m + 1).factorial := hpr.dvd_factorial.mpr hhi
          rw [← hfac] at hp_dvd
          have hnd1 : ¬ p ∣ m.factorial := by
            rw [hpr.dvd_factorial]; omega
          have hnd2 : ¬ p ∣ (m + 1).factorial := by
            rw [hpr.dvd_factorial]; omega
          rcases hpr.dvd_mul.mp hp_dvd with h12 | h3
          · rcases hpr.dvd_mul.mp h12 with h1 | h2
            · exact h1
            · exact absurd h2 hnd1
          · exact absurd h3 hnd2
        have hprod_dvd : ∏ p ∈ (Finset.Icc (m + 2) (2 * m + 1)).filter Nat.Prime, p ∣
            (2 * m + 1).choose m := by
          have hgen : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p ∣ (2 * m + 1).choose m) →
              ∏ p ∈ S, p ∣ (2 * m + 1).choose m := by
            intro S
            induction S using Finset.induction_on with
            | empty => intro _; simp
            | insert a s ha ih =>
              intro hS
              rw [Finset.prod_insert ha]
              have ha' := hS a (Finset.mem_insert_self a s)
              have hs' : ∏ p ∈ s, p ∣ (2 * m + 1).choose m :=
                ih (fun p hp => hS p (Finset.mem_insert_of_mem hp))
              have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
                refine Nat.Coprime.prod_right fun p hp => ?_
                have hp' := (hS p (Finset.mem_insert_of_mem hp)).1
                exact ha'.1.coprime_iff_not_dvd.mpr fun hdvd =>
                  ha ((Nat.prime_dvd_prime_iff_eq ha'.1 hp').mp hdvd ▸ hp)
              exact hcop.mul_dvd_of_dvd_of_dvd ha'.2 hs'
          exact hgen _ fun p hp => ⟨(Finset.mem_filter.mp hp).2, hdvd_choose p hp⟩
        have hprod_le : ∏ p ∈ (Finset.Icc (m + 2) (2 * m + 1)).filter Nat.Prime, p ≤
            (2 * m + 1).choose m :=
          Nat.le_of_dvd (Nat.choose_pos (by omega)) hprod_dvd
        rw [hsplit, Finset.prod_union hdisj]
        calc (∏ p ∈ (Finset.Icc 1 (m + 1)).filter Nat.Prime, p) *
              (∏ p ∈ (Finset.Icc (m + 2) (2 * m + 1)).filter Nat.Prime, p)
            ≤ 4 ^ (m + 1) * (2 * m + 1).choose m :=
              Nat.mul_le_mul (ih (m + 1) (by omega)) hprod_le
          _ ≤ 4 ^ (m + 1) * 4 ^ m :=
              Nat.mul_le_mul_left _ (choose_odd_le_four_pow m)
          _ = 4 ^ (2 * m + 1) := by rw [← pow_add]; congr 1; omega

private lemma factorization_choose_le_log {n k p : ℕ} (hp : p.Prime) (hk : k ≤ n) (hn : 0 < n) :
    (n.choose k).factorization p ≤ Nat.log p n := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.factorization_def _ hp]
  have hfac : n.choose k * k.factorial * (n - k).factorial = n.factorial :=
    Nat.choose_mul_factorial_mul_factorial hk
  have hcpos : n.choose k ≠ 0 := (Nat.choose_pos hk).ne'
  have hkpos : k.factorial ≠ 0 := Nat.factorial_ne_zero k
  have hnkpos : (n - k).factorial ≠ 0 := Nat.factorial_ne_zero (n - k)
  have hval : padicValNat p (n.choose k) + padicValNat p k.factorial +
      padicValNat p (n - k).factorial = padicValNat p n.factorial := by
    have h1 := congrArg (padicValNat p) hfac
    rw [padicValNat.mul (mul_ne_zero hcpos hkpos) hnkpos, padicValNat.mul hcpos hkpos] at h1
    exact h1
  let b := Nat.log p n + 1
  have hnb : Nat.log p n < b := Nat.lt_succ_self _
  have hkb : Nat.log p k < b := lt_of_le_of_lt (Nat.log_mono_right hk) hnb
  have hnkb : Nat.log p (n - k) < b := lt_of_le_of_lt (Nat.log_mono_right (Nat.sub_le n k)) hnb
  rw [padicValNat_factorial hnb, padicValNat_factorial hkb, padicValNat_factorial hnkb] at hval
  have hsum_le : ∑ i ∈ Finset.Ico 1 b, n / p ^ i ≤
      (∑ i ∈ Finset.Ico 1 b, k / p ^ i) + (∑ i ∈ Finset.Ico 1 b, (n - k) / p ^ i) +
      (Finset.Ico 1 b).card := by
    have hcard : (Finset.Ico 1 b).card = ∑ _i ∈ Finset.Ico 1 b, (1 : ℕ) := by simp
    rw [hcard, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    set m := p ^ i
    have hm : 0 < m := pow_pos hp.pos i
    have h1 := Nat.div_add_mod k m
    have h2 := Nat.div_add_mod (n - k) m
    have h3 := Nat.div_add_mod n m
    have hr1 : k % m < m := Nat.mod_lt k hm
    have hr2 : (n - k) % m < m := Nat.mod_lt (n - k) hm
    have hadd : m * (n / m) < m * (k / m + (n - k) / m + 2) := by
      have hn_eq : n = k + (n - k) := (Nat.add_sub_of_le hk).symm
      have hexp : m * (k / m + (n - k) / m + 2) = m * (k / m) + m * ((n - k) / m) + m + m := by
        ring
      omega
    have hdiv : n / m ≤ k / m + (n - k) / m + 1 := by
      by_contra hgt
      push Not at hgt
      have hmul : m * (k / m + (n - k) / m + 2) ≤ m * (n / m) := Nat.mul_le_mul_left m hgt
      omega
    exact hdiv
  have hcard : (Finset.Ico 1 b).card = Nat.log p n := by
    simp [b]
  omega

private lemma pow_factorization_choose_le {n k p : ℕ} (hp : p.Prime) (hk : k ≤ n) (hn : 0 < n) :
    p ^ ((n.choose k).factorization p) ≤ n := by
  exact (Nat.pow_le_pow_right hp.pos (factorization_choose_le_log hp hk hn)).trans
    (Nat.pow_log_le_self p hn.ne')

private lemma small_exp_bound (k : ℕ) (hk : 8 ≤ k) : 8 * k + 10 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ]
    omega

private lemma primes_dyadic_lower (j : ℕ) (hj : 16 ≤ j) :
    2 ^ j ≤ 2 * (j + 1) * ((Finset.Icc (2 ^ j + 1) (4 * 2 ^ j)).filter Nat.Prime).card := by
  set N := 2 ^ j
  have hNpos : 0 < N := by positivity
  set Q := (Finset.Icc (N + 1) (4 * N)).filter Nat.Prime
  set M := (4 * N).choose (2 * N)
  have hMpos : 0 < M := Nat.choose_pos (by omega)
  have hM_low : 4 ^ (2 * N) ≤ (4 * N + 1) * M := by
    simpa [M, show 2 * (2 * N) = 4 * N by ring] using four_pow_le_mul_centralBinom (2 * N)
  have hM_eq : M = ∏ p ∈ M.primeFactors, p ^ (M.factorization p) :=
    (Nat.prod_factorization_pow_eq_self hMpos.ne').symm
  set B := 4 * 2 ^ (j / 2)
  set F1 := M.primeFactors.filter (fun p => p ≤ B)
  set F2 := M.primeFactors.filter (fun p => B < p ∧ p ≤ N)
  set F3 := M.primeFactors.filter (fun p => N < p)
  have hsplit : M.primeFactors = F1 ∪ F2 ∪ F3 := by
    ext p
    simp only [F1, F2, F3, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hp
      by_cases h1 : p ≤ B
      · exact Or.inl (Or.inl ⟨hp, h1⟩)
      · by_cases h2 : p ≤ N
        · exact Or.inl (Or.inr ⟨hp, by omega, h2⟩)
        · exact Or.inr ⟨hp, by omega⟩
    · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
  have hd12 : Disjoint F1 F2 := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    have := (Finset.mem_filter.mp h1).2
    have := (Finset.mem_filter.mp h2).2.1
    omega
  have hd123 : Disjoint (F1 ∪ F2) F3 := by
    rw [Finset.disjoint_left]
    intro p h12 h3
    have hgt := (Finset.mem_filter.mp h3).2
    rcases Finset.mem_union.mp h12 with h1 | h2
    · have hpB := (Finset.mem_filter.mp h1).2
      have hBN : B ≤ N := by
        dsimp [B, N]
        have : 2 + j / 2 ≤ j := by omega
        calc 4 * 2 ^ (j / 2) = 2 ^ (2 + j / 2) := by rw [pow_add]; norm_num
          _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) this
      omega
    · have := (Finset.mem_filter.mp h2).2.2
      omega
  have hP1 : ∏ p ∈ F1, p ^ (M.factorization p) ≤ (4 * N) ^ B := by
    have hcard : F1.card ≤ B := by
      have hsub : F1 ⊆ Finset.Icc 1 B := by
        intro p hp
        obtain ⟨hpf, hpB⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hpf).pos, hpB⟩
      exact (Finset.card_le_card hsub).trans (by simp)
    calc ∏ p ∈ F1, p ^ (M.factorization p)
        ≤ ∏ _p ∈ F1, (4 * N) := Finset.prod_le_prod' fun p hp =>
          pow_factorization_choose_le (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
            (by omega) (by omega)
      _ = (4 * N) ^ F1.card := by simp
      _ ≤ (4 * N) ^ B := Nat.pow_le_pow_right (by omega) hcard
  have hP2 : ∏ p ∈ F2, p ^ (M.factorization p) ≤ 4 ^ N := by
    have hle1 : ∀ p ∈ F2, M.factorization p ≤ 1 := by
      intro p hp
      obtain ⟨hpf, hBlt, _⟩ := Finset.mem_filter.mp hp
      have hpr := Nat.prime_of_mem_primeFactors hpf
      have hlog := factorization_choose_le_log hpr (by omega : 2 * N ≤ 4 * N) (by omega)
      have hlt2 : 4 * N < p ^ 2 := by
        have hB2 : 4 * N < B ^ 2 := by
          dsimp [B, N]
          have hexp : j + 2 < 4 + 2 * (j / 2) := by omega
          calc 4 * 2 ^ j = 2 ^ (j + 2) := by rw [pow_add]; ring
            _ < 2 ^ (4 + 2 * (j / 2)) := Nat.pow_lt_pow_right (by norm_num) hexp
            _ = (4 * 2 ^ (j / 2)) ^ 2 := by
              rw [mul_pow, ← pow_mul, mul_comm (j / 2) 2, pow_add]; norm_num
        exact lt_of_lt_of_le hB2 (Nat.pow_le_pow_left hBlt.le 2)
      have hlog1 : Nat.log p (4 * N) < 2 := (Nat.log_lt_iff_lt_pow hpr.one_lt (by omega)).mpr hlt2
      change M.factorization p ≤ Nat.log p (4 * N) at hlog
      omega
    have hsub : F2 ⊆ (Finset.Icc 1 N).filter Nat.Prime := by
      intro p hp
      obtain ⟨hpf, _, hpN⟩ := Finset.mem_filter.mp hp
      have hpr := Nat.prime_of_mem_primeFactors hpf
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.pos, hpN⟩, hpr⟩
    calc ∏ p ∈ F2, p ^ (M.factorization p)
        ≤ ∏ p ∈ F2, p := Finset.prod_le_prod' fun p hp => by
          have h1 := hle1 p hp
          have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
          calc p ^ (M.factorization p) ≤ p ^ 1 := Nat.pow_le_pow_right hpr.pos h1
            _ = p := pow_one p
      _ ≤ ∏ p ∈ (Finset.Icc 1 N).filter Nat.Prime, p :=
          Finset.prod_le_prod_of_subset_of_one_le' hsub
            (fun p hp _ => (Finset.mem_filter.mp hp).2.pos)
      _ ≤ 4 ^ N := prod_primes_Icc_le_four_pow N
  have hP3 : ∏ p ∈ F3, p ^ (M.factorization p) ≤ (4 * N) ^ Q.card := by
    have hsub : F3 ⊆ Q := by
      intro p hp
      obtain ⟨hpf, hpN⟩ := Finset.mem_filter.mp hp
      have hpr := Nat.prime_of_mem_primeFactors hpf
      have hdvd : p ∣ M := Nat.dvd_of_mem_primeFactors hpf
      have hfac_dvd : p ∣ (4 * N).factorial := by
        have h := Nat.choose_mul_factorial_mul_factorial (by omega : 2 * N ≤ 4 * N)
        exact dvd_trans hdvd ⟨(2 * N).factorial * (4 * N - 2 * N).factorial, by
          calc (4 * N).factorial = M * (2 * N).factorial * (4 * N - 2 * N).factorial := h.symm
            _ = M * ((2 * N).factorial * (4 * N - 2 * N).factorial) := by ring⟩
      have hle4N : p ≤ 4 * N := hpr.dvd_factorial.mp hfac_dvd
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hle4N⟩, hpr⟩
    calc ∏ p ∈ F3, p ^ (M.factorization p)
        ≤ ∏ _p ∈ F3, (4 * N) := Finset.prod_le_prod' fun p hp =>
          pow_factorization_choose_le (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
            (by omega) (by omega)
      _ = (4 * N) ^ F3.card := by simp
      _ ≤ (4 * N) ^ Q.card := Nat.pow_le_pow_right (by omega) (Finset.card_le_card hsub)
  have hM_up : M ≤ (4 * N) ^ B * 4 ^ N * (4 * N) ^ Q.card := by
    rw [hM_eq, hsplit, Finset.prod_union hd123, Finset.prod_union hd12]
    exact Nat.mul_le_mul (Nat.mul_le_mul hP1 hP2) hP3
  have hcomb : 4 ^ N * 4 ^ N ≤ 4 ^ N * ((4 * N + 1) * (4 * N) ^ (B + Q.card)) := by
    calc 4 ^ N * 4 ^ N = 4 ^ (2 * N) := by rw [← pow_add, two_mul]
      _ ≤ (4 * N + 1) * M := hM_low
      _ ≤ (4 * N + 1) * ((4 * N) ^ B * 4 ^ N * (4 * N) ^ Q.card) := Nat.mul_le_mul_left _ hM_up
      _ = 4 ^ N * ((4 * N + 1) * (4 * N) ^ (B + Q.card)) := by rw [pow_add]; ring
  have hcancel : 4 ^ N ≤ (4 * N + 1) * (4 * N) ^ (B + Q.card) :=
    Nat.le_of_mul_le_mul_left hcomb (by positivity)
  have h4N1 : 4 * N + 1 ≤ 2 ^ (j + 3) := by
    dsimp [N]
    have hpow : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
    calc 4 * 2 ^ j + 1 ≤ 8 * 2 ^ j := by omega
      _ = 2 ^ (j + 3) := by rw [pow_add]; ring
  have h4N_eq : 4 * N = 2 ^ (j + 2) := by
    dsimp [N]; rw [pow_add]; ring
  have hpow2 : 2 ^ (2 * N) ≤ 2 ^ ((j + 3) + (j + 2) * (B + Q.card)) := by
    calc 2 ^ (2 * N) = 4 ^ N := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
      _ ≤ (4 * N + 1) * (4 * N) ^ (B + Q.card) := hcancel
      _ ≤ 2 ^ (j + 3) * (2 ^ (j + 2)) ^ (B + Q.card) :=
        Nat.mul_le_mul h4N1 (by rw [h4N_eq])
      _ = 2 ^ ((j + 3) + (j + 2) * (B + Q.card)) := by rw [← pow_mul, ← pow_add]
  have hexp : 2 * N ≤ (j + 3) + (j + 2) * (B + Q.card) :=
    (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hpow2
  have hrem : (j + 3) + (j + 2) * B ≤ N := by
    set k := j - j / 2
    have hk8 : 8 ≤ k := by omega
    have hsmall := small_exp_bound k hk8
    have hj_le : j ≤ 2 * k := by omega
    have hB_le : (j + 3) + (j + 2) * B ≤ (4 * (j + 2) + 1) * 2 ^ (j / 2) := by
      have h1 : j + 3 ≤ 2 ^ (j / 2) := by
        have h2 : j / 2 ≥ 8 := by omega
        have := small_exp_bound (j / 2) h2
        omega
      dsimp [B]
      nlinarith
    have hcoeff : 4 * (j + 2) + 1 ≤ 2 ^ k := by omega
    calc (j + 3) + (j + 2) * B ≤ (4 * (j + 2) + 1) * 2 ^ (j / 2) := hB_le
      _ ≤ 2 ^ k * 2 ^ (j / 2) := Nat.mul_le_mul_right _ hcoeff
      _ = N := by dsimp [N]; rw [← pow_add, show k + j / 2 = j by omega]
  have hQ : N ≤ (j + 2) * Q.card := by
    have : (j + 2) * (B + Q.card) = (j + 2) * B + (j + 2) * Q.card := Nat.mul_add _ _ _
    omega
  have hj2 : j + 2 ≤ 2 * (j + 1) := by omega
  calc N ≤ (j + 2) * Q.card := hQ
    _ ≤ 2 * (j + 1) * Q.card := Nat.mul_le_mul_right _ hj2

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R42_H1_R2_H1_R2_H1_R2.H2 := by
  refine ⟨131072, by norm_num, ?_⟩
  intro j S hS
  set N := 2 ^ j
  have hNpos : 0 < N := by positivity
  set Q := (Finset.Icc (N + 1) (4 * N)).filter Nat.Prime
  set T := Finset.Icc 1 (4 * N)
  let Pt : ℕ → Finset ℕ := fun t => Q.filter (fun p => ∃ s ∈ S, p = t + s)
  have hdouble : S.card * Q.card ≤ ∑ t ∈ T, (Pt t).card := by
    have hcard_prod : (S ×ˢ Q).card = S.card * Q.card := Finset.card_product S Q
    rw [← hcard_prod, ← Finset.card_sigma]
    refine Finset.card_le_card_of_injOn (fun x : ℕ × ℕ => (⟨x.2 - x.1, x.2⟩ : Σ _ : ℕ, ℕ)) ?_ ?_
    · intro x hx
      obtain ⟨hs, hq⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hx)
      obtain ⟨hs1, hsN⟩ := Finset.mem_Icc.mp (hS hs)
      obtain ⟨hqI, _⟩ := Finset.mem_filter.mp hq
      obtain ⟨hq1, hq4N⟩ := Finset.mem_Icc.mp hqI
      rw [Finset.mem_coe, Finset.mem_sigma]
      dsimp only
      refine ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      exact Finset.mem_filter.mpr ⟨hq, x.1, hs, by omega⟩
    · intro x hx y hy heq
      obtain ⟨hsx, hqx⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hx)
      obtain ⟨hsy, hqy⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hy)
      have hx1 : x.1 ≤ x.2 := le_trans (Finset.mem_Icc.mp (hS hsx)).2
        (by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hqx).1).1; omega)
      have hy1 : y.1 ≤ y.2 := le_trans (Finset.mem_Icc.mp (hS hsy)).2
        (by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hqy).1).1; omega)
      have hfst : x.2 - x.1 = y.2 - y.1 := congrArg Sigma.fst heq
      have hsnd : x.2 = y.2 := by
        simpa using congrArg Sigma.snd heq
      ext
      · omega
      · exact hsnd
  have hTne : T.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  obtain ⟨t, htT, htmax⟩ := Finset.exists_max_image T (fun t => (Pt t).card) hTne
  have hsum_le : ∑ u ∈ T, (Pt u).card ≤ T.card * (Pt t).card := by
    calc ∑ u ∈ T, (Pt u).card ≤ ∑ _u ∈ T, (Pt t).card := Finset.sum_le_sum fun u hu => htmax u hu
      _ = T.card * (Pt t).card := by simp
  have hTcard : T.card = 4 * N := by simp [T]
  have havg : S.card * Q.card ≤ 4 * N * (Pt t).card := by
    rw [← hTcard]
    exact hdouble.trans hsum_le
  refine ⟨t, Pt t, ?_, ?_⟩
  · intro p hp
    obtain ⟨hq, s, hs, hpeq⟩ := Finset.mem_filter.mp hp
    obtain ⟨hI, hpr⟩ := Finset.mem_filter.mp hq
    exact ⟨hpr, (Finset.mem_Icc.mp hI).2, s, hs, hpeq⟩
  · have hnat : S.card ≤ 131072 * (Pt t).card * (j + 1) := by
      by_cases hj : 16 ≤ j
      · have hQ := primes_dyadic_lower j hj
        have hmul : S.card * N ≤ 8 * (Pt t).card * (j + 1) * N := by
          calc S.card * N ≤ S.card * (2 * (j + 1) * Q.card) := Nat.mul_le_mul_left _ hQ
            _ = 2 * (j + 1) * (S.card * Q.card) := by ring
            _ ≤ 2 * (j + 1) * (4 * N * (Pt t).card) := Nat.mul_le_mul_left _ havg
            _ = 8 * (Pt t).card * (j + 1) * N := by ring
        have h8 := Nat.le_of_mul_le_mul_right hmul hNpos
        nlinarith
      · obtain ⟨p, hpr, hgt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul N hNpos.ne'
        have hpQ : p ∈ Q := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hpr⟩
        have hQpos : 1 ≤ Q.card := Finset.card_pos.mpr ⟨p, hpQ⟩
        have hNsmall : 4 * N ≤ 131072 := by
          dsimp [N]
          have : 2 ^ j ≤ 2 ^ 15 := Nat.pow_le_pow_right (by norm_num) (by omega)
          norm_num at this ⊢
          omega
        calc S.card = S.card * 1 := (mul_one _).symm
          _ ≤ S.card * Q.card := Nat.mul_le_mul_left _ hQpos
          _ ≤ 4 * N * (Pt t).card := havg
          _ ≤ 131072 * (Pt t).card := Nat.mul_le_mul_right _ hNsmall
          _ ≤ 131072 * (Pt t).card * (j + 1) := Nat.le_mul_of_pos_right _ (by omega)
    exact_mod_cast hnat
