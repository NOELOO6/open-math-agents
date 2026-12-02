import OMAReductions.R_oeis_a292794_R1

/-!
# Proof of `oeis-a292794.R1.H1`: Fibonacci lcm non-congruence for divisor or large `F_{k+1}`

Let `L = fibLcm n = lcm(F_1, ..., F_n)` with `n ≥ 4` and `k ≥ 2`, and assume
`L ≡ F_k (mod F_{k+1})`.

1. **Divisor case (`∃ d ∈ [3, n], d ∣ k + 1`)**: Then `F_d` divides both `L` and `F_{k+1}`,
   so `F_d ∣ F_k` as well. Since `gcd(F_k, F_{k+1}) = 1` and `F_d ≥ F_3 = 2`, this is impossible.
2. **Large-modulus case (`L < F_{k+1}`)**: Since also `F_k < F_{k+1}`, the congruence forces
   `L = F_k`. Because `n, n - 1 ∈ [3, n]`, both `F_n` and `F_{n-1}` divide `F_k`, so `n ∣ k`
   and `(n - 1) ∣ k` by `Nat.fib_gcd`, giving `n * (n - 1) ≤ k`. On the other hand,
   `L ≤ ∏_{i=1}^n F_i ≤ F_{n(n+1)/2} < F_{n(n-1)} ≤ F_k = L`, a contradiction.
-/

private lemma fib_pos_of_pos : ∀ {n : ℕ}, 0 < n → 0 < Nat.fib n
  | 0, h => by omega
  | 1, _ => by simp
  | n + 2, _ => by
    rw [Nat.fib_add_two]
    have := fib_pos_of_pos (show 0 < n + 1 by omega)
    omega

private lemma fib_le_succ : ∀ n : ℕ, Nat.fib n ≤ Nat.fib (n + 1)
  | 0 => by simp
  | 1 => by simp
  | n + 2 => by
    have h : Nat.fib (n + 1 + 2) = Nat.fib (n + 1) + Nat.fib (n + 2) := Nat.fib_add_two
    have heq : n + 2 + 1 = n + 1 + 2 := by omega
    rw [heq, h]
    omega

private lemma fib_lt_succ {a : ℕ} (ha : 2 ≤ a) : Nat.fib a < Nat.fib (a + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, a = m + 1 := ⟨a - 1, by omega⟩
  rw [Nat.fib_add_two]
  have hpos : 0 < Nat.fib m := fib_pos_of_pos (by omega)
  omega

private lemma fib_strictMono_from_two {a b : ℕ} (ha : 2 ≤ a) (hab : a < b) :
    Nat.fib a < Nat.fib b := by
  induction b, hab using Nat.le_induction with
  | base => exact fib_lt_succ ha
  | succ m hm ih => exact lt_trans ih (fib_lt_succ (by omega))

private lemma fib_coprime_succ : ∀ k : ℕ, Nat.Coprime (Nat.fib k) (Nat.fib (k + 1))
  | 0 => by simp
  | k + 1 => by
    rw [Nat.fib_add_two]
    refine Nat.coprime_of_dvd fun p hp h1 h2 => ?_
    have h3 : p ∣ Nat.fib k := (Nat.dvd_add_left h1).mp h2
    exact hp.not_dvd_one ((fib_coprime_succ k).gcd_eq_one ▸ Nat.dvd_gcd h3 h1)

private lemma fib_add_eq (a : ℕ) : ∀ b : ℕ,
    Nat.fib (a + b + 1) = Nat.fib a * Nat.fib b + Nat.fib (a + 1) * Nat.fib (b + 1)
  | 0 => by simp
  | 1 => by rw [Nat.fib_add_two]; simp
  | b + 2 => by
    have h1 := fib_add_eq a b
    have h2 := fib_add_eq a (b + 1)
    have hstep : Nat.fib (a + (b + 2) + 1) = Nat.fib (a + b + 1) + Nat.fib (a + (b + 1) + 1) := by
      have heq : a + (b + 2) + 1 = (a + b + 1) + 2 := by omega
      have hfib : Nat.fib ((a + b + 1) + 2) = Nat.fib (a + b + 1) + Nat.fib ((a + b + 1) + 1) :=
        Nat.fib_add_two
      have heq2 : (a + b + 1) + 1 = a + (b + 1) + 1 := by omega
      rw [heq, hfib, heq2]
    have hf1 : Nat.fib (b + 1 + 1) = Nat.fib b + Nat.fib (b + 1) := Nat.fib_add_two
    have hf3 : Nat.fib (b + 2 + 1) = Nat.fib (b + 1) + Nat.fib (b + 1 + 1) := by
      have heq : b + 2 + 1 = (b + 1) + 2 := by omega
      rw [heq, Nat.fib_add_two]
    rw [hstep, h1, h2, hf3, hf1]
    ring

private lemma fib_mul_le_fib_add {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    Nat.fib a * Nat.fib b ≤ Nat.fib (a + b) := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  rw [show a' + 1 + b = a' + b + 1 by omega, fib_add_eq]
  have h1 : Nat.fib (a' + 1) * Nat.fib b ≤ Nat.fib (a' + 1) * Nat.fib (b + 1) :=
    Nat.mul_le_mul_left _ (fib_le_succ b)
  omega

private lemma prod_fib_le {n : ℕ} (hn : 1 ≤ n) :
    ∏ i ∈ Finset.Icc 1 n, Nat.fib i ≤ Nat.fib (n * (n + 1) / 2) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hsplit, Finset.prod_insert (by simp)]
    have htri : m * (m + 1) / 2 + (m + 1) = (m + 1) * (m + 2) / 2 := by
      rw [show (m + 1) * (m + 2) = m * (m + 1) + 2 * (m + 1) by ring,
        Nat.add_mul_div_left _ _ (by norm_num)]
    calc
      Nat.fib (m + 1) * ∏ i ∈ Finset.Icc 1 m, Nat.fib i
          ≤ Nat.fib (m + 1) * Nat.fib (m * (m + 1) / 2) := Nat.mul_le_mul_left _ ih
      _ ≤ Nat.fib ((m + 1) + m * (m + 1) / 2) := fib_mul_le_fib_add (by omega) _
      _ = Nat.fib ((m + 1) * (m + 2) / 2) := by rw [Nat.add_comm, htri]

private lemma dvd_of_fib_dvd {m k : ℕ} (hm : 3 ≤ m) (hd : Nat.fib m ∣ Nat.fib k) : m ∣ k := by
  have hgcd : Nat.fib (Nat.gcd m k) = Nat.fib m := by
    rw [Nat.fib_gcd, Nat.gcd_eq_left hd]
  have hle : Nat.gcd m k ≤ m := Nat.gcd_le_left k (by omega)
  have heq : Nat.gcd m k = m := by
    by_contra hne
    have hlt : Nat.gcd m k < m := lt_of_le_of_ne hle hne
    by_cases hg2 : 2 ≤ Nat.gcd m k
    · exact ne_of_lt (fib_strictMono_from_two hg2 hlt) hgcd
    · have hsmall : Nat.fib (Nat.gcd m k) ≤ 1 := by
        have h01 : Nat.gcd m k = 0 ∨ Nat.gcd m k = 1 := by omega
        rcases h01 with h | h <;> simp [h]
      have hbig : 2 ≤ Nat.fib m := by
        calc
          2 = Nat.fib 3 := by rfl
          _ ≤ Nat.fib m := Nat.fib_mono hm
      omega
  exact heq ▸ Nat.gcd_dvd_right m k

theorem OMA.solution : OMA.R_oeis_a292794_R1.H1 := by
  intro n hn k hk hcase hmod
  rcases hcase with ⟨d, hd3, hdn, hdk⟩ | hlt
  · have hd_mem : d ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, hdn⟩
    have hd_lcm : Nat.fib d ∣ OMA.S_oeis_a292794.fibLcm n := Finset.dvd_lcm hd_mem
    have hd_fk1 : Nat.fib d ∣ Nat.fib (k + 1) := Nat.fib_dvd d (k + 1) hdk
    have hmod_d : OMA.S_oeis_a292794.fibLcm n ≡ Nat.fib k [MOD Nat.fib d] :=
      hmod.of_dvd hd_fk1
    have hd_fk : Nat.fib d ∣ Nat.fib k := by
      have h0 : OMA.S_oeis_a292794.fibLcm n % Nat.fib d = 0 := Nat.mod_eq_zero_of_dvd hd_lcm
      change OMA.S_oeis_a292794.fibLcm n % Nat.fib d = Nat.fib k % Nat.fib d at hmod_d
      exact Nat.dvd_of_mod_eq_zero (hmod_d.symm.trans h0)
    have hd_one : Nat.fib d ∣ 1 :=
      (fib_coprime_succ k).gcd_eq_one ▸ Nat.dvd_gcd hd_fk hd_fk1
    have hd_ge2 : 2 ≤ Nat.fib d := by
      calc
        2 = Nat.fib 3 := by rfl
        _ ≤ Nat.fib d := Nat.fib_mono hd3
    have hd_le1 : Nat.fib d ≤ 1 := Nat.le_of_dvd (by norm_num) hd_one
    omega
  · have hfk_lt : Nat.fib k < Nat.fib (k + 1) := fib_lt_succ hk
    have heq : OMA.S_oeis_a292794.fibLcm n = Nat.fib k := by
      have h1 : OMA.S_oeis_a292794.fibLcm n % Nat.fib (k + 1) = OMA.S_oeis_a292794.fibLcm n :=
        Nat.mod_eq_of_lt hlt
      have h2 : Nat.fib k % Nat.fib (k + 1) = Nat.fib k := Nat.mod_eq_of_lt hfk_lt
      change OMA.S_oeis_a292794.fibLcm n % Nat.fib (k + 1) = Nat.fib k % Nat.fib (k + 1) at hmod
      omega
    have hn_dvd : n ∣ k := by
      apply dvd_of_fib_dvd (by omega)
      rw [← heq]
      exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    have hn1_dvd : (n - 1) ∣ k := by
      apply dvd_of_fib_dvd (by omega)
      rw [← heq]
      exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hcop : Nat.Coprime n (n - 1) := by
      refine Nat.coprime_of_dvd fun p hp h1 h2 => ?_
      have hsub : p ∣ n - (n - 1) := Nat.dvd_sub h1 h2
      rw [show n - (n - 1) = 1 by omega] at hsub
      exact hp.not_dvd_one hsub
    have hmul_dvd : n * (n - 1) ∣ k := hcop.mul_dvd_of_dvd_of_dvd hn_dvd hn1_dvd
    have hmul_le_k : n * (n - 1) ≤ k := Nat.le_of_dvd (by omega) hmul_dvd
    have hlcm_le_prod : OMA.S_oeis_a292794.fibLcm n ≤ ∏ i ∈ Finset.Icc 1 n, Nat.fib i := by
      refine Nat.le_of_dvd ?_ (Finset.lcm_dvd fun i hi => Finset.dvd_prod_of_mem _ hi)
      exact Finset.prod_pos fun i hi => fib_pos_of_pos (by simp only [Finset.mem_Icc] at hi; omega)
    have hlcm_le_tri : OMA.S_oeis_a292794.fibLcm n ≤ Nat.fib (n * (n + 1) / 2) :=
      le_trans hlcm_le_prod (prod_fib_le (by omega))
    have htri_lt : n * (n + 1) / 2 < n * (n - 1) := by
      obtain ⟨r, rfl⟩ : ∃ r, n = r + 4 := ⟨n - 4, by omega⟩
      rw [Nat.div_lt_iff_lt_mul (by norm_num)]
      have : r + 4 - 1 = r + 3 := by omega
      rw [this]
      nlinarith
    have htri_ge2 : 2 ≤ n * (n + 1) / 2 := by
      obtain ⟨r, rfl⟩ : ∃ r, n = r + 4 := ⟨n - 4, by omega⟩
      have : 4 ≤ (r + 4) * (r + 4 + 1) := by nlinarith
      omega
    have hstrict : Nat.fib (n * (n + 1) / 2) < Nat.fib k :=
      fib_strictMono_from_two htri_ge2 (lt_of_lt_of_le htri_lt hmul_le_k)
    omega
