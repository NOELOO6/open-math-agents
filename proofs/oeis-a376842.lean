import OMAStatements.S_oeis_a376842

/-!
Credit: @NOELOO6
Marco Ripà formulated the conjecture in the appendix of "Graham's number
stable digits: An exact solution." The LTE, tower-valuation and phase-digit calculations
adapt xor2k's proof of the different fixed-height problem A376446, PR 70002.
The first-height argument below proves the claimed classification directly from the
stable-speed definition, including the case of simultaneous 2- and 5-adic equality.
-/

open OMA.S_oeis_a376842
namespace A376842Proof
local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

lemma ten_pow (k : ℕ) : 10 ^ k = 2 ^ k * 5 ^ k := by
  rw [← mul_pow]; rfl

/-! ### Part 1: Elementary Lifting-The-Exponent (LTE) lemmas for p = 2, 5, and 10 -/

lemma modEq_cancel_pow_mul {p k a b : ℕ} (hp : 0 < p)
    (h : 1 + p ^ k * a ≡ 1 + p ^ k * b [MOD p ^ (k + 1)]) :
    a ≡ b [MOD p] := by
  have h1 : p ^ k * a ≡ p ^ k * b [MOD p ^ (k + 1)] := Nat.ModEq.add_left_cancel' 1 h
  have hpk : 0 < p ^ k := pow_pos hp k
  rw [Nat.ModEq] at h1 ⊢
  rw [pow_succ, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at h1
  exact Nat.eq_of_mul_eq_mul_left hpk h1

lemma exists_one_add_pow_mul_of_modEq {p k x u : ℕ} (hp : 0 < p) (hx : 1 ≤ x)
    (h : x ≡ 1 + p ^ k * u [MOD p ^ (k + 1)]) :
    ∃ q, x = 1 + p ^ k * q ∧ q ≡ u [MOD p] := by
  have h1 : x ≡ 1 [MOD p ^ k] := by
    have hdvd : p ^ k ∣ p ^ (k + 1) := pow_dvd_pow p (Nat.le_succ k)
    exact (h.of_dvd hdvd).trans (by simp [Nat.ModEq])
  have hdvd : p ^ k ∣ x - 1 := (Nat.modEq_iff_dvd' hx).mp h1.symm
  rcases hdvd with ⟨q, hq⟩
  have hxeq : x = 1 + p ^ k * q := by omega
  refine ⟨q, hxeq, modEq_cancel_pow_mul hp (hxeq ▸ h)⟩

lemma pow_coprime_mod {p c u : ℕ} (hc : 1 ≤ c) :
    ∀ w : ℕ, (1 + p ^ c * u) ^ w ≡ 1 + p ^ c * (u * w) [MOD p ^ (c + 1)] := by
  intro w
  induction w with
  | zero => simp [Nat.ModEq]
  | succ w ih =>
    have hmul : (1 + p ^ c * u) ^ (w + 1) ≡
        (1 + p ^ c * (u * w)) * (1 + p ^ c * u) [MOD p ^ (c + 1)] := by
      rw [pow_succ]
      exact ih.mul_right _
    refine hmul.trans ?_
    have hexp : (1 + p ^ c * (u * w)) * (1 + p ^ c * u) =
        1 + p ^ c * (u * (w + 1)) + p ^ (c + 1) * (p ^ (c - 1) * (u * u * w)) := by
      have hp : p ^ c * p ^ c = p ^ (c + 1) * p ^ (c - 1) := by
        rw [← pow_add, ← pow_add]
        congr 1
        omega
      calc (1 + p ^ c * (u * w)) * (1 + p ^ c * u)
          = 1 + p ^ c * (u * (w + 1)) + (p ^ c * p ^ c) * (u * u * w) := by ring
        _ = 1 + p ^ c * (u * (w + 1)) + p ^ (c + 1) * (p ^ (c - 1) * (u * u * w)) := by
          rw [hp]; ring
    rw [hexp]
    simp [Nat.ModEq]

lemma pow_five_mod {c u : ℕ} (hc : 1 ≤ c) :
    (1 + 5 ^ c * u) ^ 5 ≡ 1 + 5 ^ (c + 1) * u [MOD 5 ^ (c + 2)] := by
  have hexp : (1 + 5 ^ c * u) ^ 5 =
      1 + 5 ^ (c + 1) * u +
        5 ^ (c + 2) * (2 * 5 ^ (c - 1) * u ^ 2 + 2 * 5 ^ (2 * c - 1) * u ^ 3 +
          5 ^ (3 * c - 1) * u ^ 4 + 5 ^ (4 * c - 2) * u ^ 5) := by
    have h1 : 5 * 5 ^ c = 5 ^ (c + 1) := by rw [pow_succ, mul_comm]
    have h2 : 10 * (5 ^ c) ^ 2 = 5 ^ (c + 2) * (2 * 5 ^ (c - 1)) := by
      have : 5 ^ (c + 2) * 5 ^ (c - 1) = 5 * (5 ^ c) ^ 2 := by
        rw [← pow_add, ← pow_mul, ← pow_succ']
        congr 1; omega
      linarith
    have h3 : 10 * (5 ^ c) ^ 3 = 5 ^ (c + 2) * (2 * 5 ^ (2 * c - 1)) := by
      have : 5 ^ (c + 2) * 5 ^ (2 * c - 1) = 5 * (5 ^ c) ^ 3 := by
        rw [← pow_add, ← pow_mul, ← pow_succ']
        congr 1; omega
      linarith
    have h4 : 5 * (5 ^ c) ^ 4 = 5 ^ (c + 2) * 5 ^ (3 * c - 1) := by
      rw [← pow_add, ← pow_mul, ← pow_succ']
      congr 1; omega
    have h5 : (5 ^ c) ^ 5 = 5 ^ (c + 2) * 5 ^ (4 * c - 2) := by
      rw [← pow_add, ← pow_mul]
      congr 1; omega
    calc (1 + 5 ^ c * u) ^ 5
        = 1 + (5 * 5 ^ c) * u + (10 * (5 ^ c) ^ 2) * u ^ 2 + (10 * (5 ^ c) ^ 3) * u ^ 3 +
            (5 * (5 ^ c) ^ 4) * u ^ 4 + (5 ^ c) ^ 5 * u ^ 5 := by ring
      _ = 1 + 5 ^ (c + 1) * u +
            5 ^ (c + 2) * (2 * 5 ^ (c - 1) * u ^ 2 + 2 * 5 ^ (2 * c - 1) * u ^ 3 +
              5 ^ (3 * c - 1) * u ^ 4 + 5 ^ (4 * c - 2) * u ^ 5) := by
          rw [h1, h2, h3, h4, h5]; ring
  rw [hexp]
  simp [Nat.ModEq]

lemma pow_two_mod {c u : ℕ} (hc : 2 ≤ c) :
    (1 + 2 ^ c * u) ^ 2 ≡ 1 + 2 ^ (c + 1) * u [MOD 2 ^ (c + 2)] := by
  have hexp : (1 + 2 ^ c * u) ^ 2 =
      1 + 2 ^ (c + 1) * u + 2 ^ (c + 2) * (2 ^ (c - 2) * u ^ 2) := by
    have h1 : 2 * 2 ^ c = 2 ^ (c + 1) := by rw [pow_succ, mul_comm]
    have h2 : (2 ^ c) ^ 2 = 2 ^ (c + 2) * 2 ^ (c - 2) := by
      rw [← pow_add, ← pow_mul]; congr 1; omega
    calc (1 + 2 ^ c * u) ^ 2
        = 1 + (2 * 2 ^ c) * u + (2 ^ c) ^ 2 * u ^ 2 := by ring
      _ = 1 + 2 ^ (c + 1) * u + 2 ^ (c + 2) * (2 ^ (c - 2) * u ^ 2) := by rw [h1, h2]; ring
  rw [hexp]
  simp [Nat.ModEq]

lemma lte_five_pow {c u : ℕ} (hc : 1 ≤ c) :
    ∀ t : ℕ, ∃ q, (1 + 5 ^ c * u) ^ (5 ^ t) = 1 + 5 ^ (c + t) * q ∧ q ≡ u [MOD 5] := by
  intro t
  induction t with
  | zero => exact ⟨u, by simp, Nat.ModEq.refl u⟩
  | succ t ih =>
    rcases ih with ⟨q, hq_eq, hq_mod⟩
    rw [pow_succ, pow_mul, hq_eq]
    have hmod := pow_five_mod (c := c + t) (u := q) (by omega)
    obtain ⟨q', hq'_eq, hq'_mod⟩ :=
      exists_one_add_pow_mul_of_modEq (p := 5) (k := c + t + 1) (by omega)
        (Nat.one_le_pow _ _ (by omega)) hmod
    refine ⟨q', ?_, hq'_mod.trans hq_mod⟩
    rw [show c + (t + 1) = c + t + 1 by omega]
    exact hq'_eq

lemma lte_two_pow {c u : ℕ} (hc : 2 ≤ c) :
    ∀ t : ℕ, ∃ q, (1 + 2 ^ c * u) ^ (2 ^ t) = 1 + 2 ^ (c + t) * q ∧ q ≡ u [MOD 2] := by
  intro t
  induction t with
  | zero => exact ⟨u, by simp, Nat.ModEq.refl u⟩
  | succ t ih =>
    rcases ih with ⟨q, hq_eq, hq_mod⟩
    rw [pow_succ, pow_mul, hq_eq]
    have hmod := pow_two_mod (c := c + t) (u := q) (by omega)
    obtain ⟨q', hq'_eq, hq'_mod⟩ :=
      exists_one_add_pow_mul_of_modEq (p := 2) (k := c + t + 1) (by omega)
        (Nat.one_le_pow _ _ (by omega)) hmod
    refine ⟨q', ?_, hq'_mod.trans hq_mod⟩
    rw [show c + (t + 1) = c + t + 1 by omega]
    exact hq'_eq

lemma lte_five_exists {c u : ℕ} (hc : 1 ≤ c) (t w : ℕ) :
    ∃ q, (1 + 5 ^ c * u) ^ (5 ^ t * w) = 1 + 5 ^ (c + t) * q ∧ q ≡ u * w [MOD 5] := by
  obtain ⟨q1, hq1_eq, hq1_mod⟩ := lte_five_pow hc t
  rw [pow_mul, hq1_eq]
  have hmod := pow_coprime_mod (p := 5) (c := c + t) (u := q1) (by omega) w
  obtain ⟨q2, hq2_eq, hq2_mod⟩ :=
    exists_one_add_pow_mul_of_modEq (p := 5) (k := c + t) (by omega)
      (Nat.one_le_pow _ _ (by omega)) hmod
  exact ⟨q2, hq2_eq, hq2_mod.trans (hq1_mod.mul_right w)⟩

lemma lte_two_exists {c u : ℕ} (hc : 2 ≤ c) (t w : ℕ) :
    ∃ q, (1 + 2 ^ c * u) ^ (2 ^ t * w) = 1 + 2 ^ (c + t) * q ∧ q ≡ u * w [MOD 2] := by
  obtain ⟨q1, hq1_eq, hq1_mod⟩ := lte_two_pow hc t
  rw [pow_mul, hq1_eq]
  have hmod := pow_coprime_mod (p := 2) (c := c + t) (u := q1) (by omega) w
  obtain ⟨q2, hq2_eq, hq2_mod⟩ :=
    exists_one_add_pow_mul_of_modEq (p := 2) (k := c + t) (by omega)
      (Nat.one_le_pow _ _ (by omega)) hmod
  exact ⟨q2, hq2_eq, hq2_mod.trans (hq1_mod.mul_right w)⟩

lemma padicValNat_eq_of_eq_mul_not_dvd {p k q x : ℕ} [Fact p.Prime]
    (hx : x = p ^ k * q) (hq : ¬ p ∣ q) : padicValNat p x = k := by
  have hq0 : q ≠ 0 := fun h => hq (h ▸ dvd_zero p)
  have hpk0 : p ^ k ≠ 0 := pow_ne_zero k (Fact.out : Nat.Prime p).ne_zero
  rw [hx, padicValNat.mul hpk0 hq0, padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hq, add_zero]

lemma lte_five_val {c u : ℕ} (hc : 1 ≤ c) (hu : ¬ 5 ∣ u) {m : ℕ} (hm : 0 < m) :
    padicValNat 5 ((1 + 5 ^ c * u) ^ m - 1) = c + padicValNat 5 m := by
  let t := padicValNat 5 m
  have hdvd : 5 ^ t ∣ m := pow_padicValNat_dvd
  let w := m / 5 ^ t
  have hm_eq : m = 5 ^ t * w := (Nat.mul_div_cancel' hdvd).symm
  have hw : ¬ 5 ∣ w := by
    intro h5w
    have h1 : 5 ^ (t + 1) ∣ m := by
      rcases h5w with ⟨r, hr⟩
      refine ⟨r, ?_⟩
      rw [hm_eq, hr, pow_succ]; ring
    exact pow_succ_padicValNat_not_dvd hm.ne' h1
  obtain ⟨q, hq_eq, hq_mod⟩ := lte_five_exists hc t w
  have hsub : (1 + 5 ^ c * u) ^ m - 1 = 5 ^ (c + t) * q := by
    rw [hm_eq, hq_eq]; omega
  have hq : ¬ 5 ∣ q := by
    intro h5q
    have h0 : u * w % 5 = 0 := by
      have := hq_mod.symm
      rw [Nat.ModEq, Nat.dvd_iff_mod_eq_zero.mp h5q] at this
      exact this
    have hd : 5 ∣ u * w := Nat.dvd_of_mod_eq_zero h0
    rcases (Nat.prime_five.dvd_mul).mp hd with h | h
    · exact hu h
    · exact hw h
  exact padicValNat_eq_of_eq_mul_not_dvd hsub hq

lemma lte_two_val {c u : ℕ} (hc : 2 ≤ c) (hu : ¬ 2 ∣ u) {m : ℕ} (hm : 0 < m) :
    padicValNat 2 ((1 + 2 ^ c * u) ^ m - 1) = c + padicValNat 2 m := by
  let t := padicValNat 2 m
  have hdvd : 2 ^ t ∣ m := pow_padicValNat_dvd
  let w := m / 2 ^ t
  have hm_eq : m = 2 ^ t * w := (Nat.mul_div_cancel' hdvd).symm
  have hw : ¬ 2 ∣ w := by
    intro h2w
    have h1 : 2 ^ (t + 1) ∣ m := by
      rcases h2w with ⟨r, hr⟩
      refine ⟨r, ?_⟩
      rw [hm_eq, hr, pow_succ]; ring
    exact pow_succ_padicValNat_not_dvd hm.ne' h1
  obtain ⟨q, hq_eq, hq_mod⟩ := lte_two_exists hc t w
  have hsub : (1 + 2 ^ c * u) ^ m - 1 = 2 ^ (c + t) * q := by
    rw [hm_eq, hq_eq]; omega
  have hq : ¬ 2 ∣ q := by
    intro h2q
    have h0 : u * w % 2 = 0 := by
      have := hq_mod.symm
      rw [Nat.ModEq, Nat.dvd_iff_mod_eq_zero.mp h2q] at this
      exact this
    have hd : 2 ∣ u * w := Nat.dvd_of_mod_eq_zero h0
    rcases (Nat.prime_two.dvd_mul).mp hd with h | h
    · exact hu h
    · exact hw h
  exact padicValNat_eq_of_eq_mul_not_dvd hsub hq

lemma lte_ten_exists {a m : ℕ} (ha : 2 ≤ a) (r w : ℕ) :
    ∃ q, (1 + 10 ^ a * m) ^ (10 ^ r * w) = 1 + 10 ^ (a + r) * q ∧ q ≡ m * w [MOD 10] := by
  have h10a := ten_pow a
  have h10r := ten_pow r
  have h10ar := ten_pow (a + r)
  obtain ⟨q2, hq2_eq, hq2_mod⟩ :=
    lte_two_exists (c := a) (u := 5 ^ a * m) ha r (5 ^ r * w)
  obtain ⟨q5, hq5_eq, hq5_mod⟩ :=
    lte_five_exists (c := a) (u := 2 ^ a * m) (by omega) r (2 ^ r * w)
  have hbase2 : 1 + 10 ^ a * m = 1 + 2 ^ a * (5 ^ a * m) := by rw [h10a]; ring
  have hbase5 : 1 + 10 ^ a * m = 1 + 5 ^ a * (2 ^ a * m) := by rw [h10a]; ring
  have hexp2 : 10 ^ r * w = 2 ^ r * (5 ^ r * w) := by rw [h10r]; ring
  have hexp5 : 10 ^ r * w = 5 ^ r * (2 ^ r * w) := by rw [h10r]; ring
  have hx2 : (1 + 10 ^ a * m) ^ (10 ^ r * w) = 1 + 2 ^ (a + r) * q2 := by
    rw [hbase2, hexp2]; exact hq2_eq
  have hx5 : (1 + 10 ^ a * m) ^ (10 ^ r * w) = 1 + 5 ^ (a + r) * q5 := by
    rw [hbase5, hexp5]; exact hq5_eq
  have hd2 : 2 ^ (a + r) ∣ (1 + 10 ^ a * m) ^ (10 ^ r * w) - 1 := ⟨q2, by omega⟩
  have hd5 : 5 ^ (a + r) ∣ (1 + 10 ^ a * m) ^ (10 ^ r * w) - 1 := ⟨q5, by omega⟩
  have hcop : Nat.Coprime (2 ^ (a + r)) (5 ^ (a + r)) :=
    (by decide : Nat.Coprime 2 5).pow _ _
  have hd10 : 10 ^ (a + r) ∣ (1 + 10 ^ a * m) ^ (10 ^ r * w) - 1 := by
    rw [h10ar]
    exact hcop.mul_dvd_of_dvd_of_dvd hd2 hd5
  rcases hd10 with ⟨q, hq⟩
  have h1le : 1 ≤ (1 + 10 ^ a * m) ^ (10 ^ r * w) := Nat.one_le_pow _ _ (by omega)
  have hxeq : (1 + 10 ^ a * m) ^ (10 ^ r * w) = 1 + 10 ^ (a + r) * q := by omega
  have hq2_val : q2 = 5 ^ (a + r) * q := by
    have : 2 ^ (a + r) * q2 = 2 ^ (a + r) * (5 ^ (a + r) * q) := by
      have : 1 + 2 ^ (a + r) * q2 = 1 + 2 ^ (a + r) * (5 ^ (a + r) * q) := by
        rw [← hx2, hxeq, h10ar]; ring
      omega
    exact Nat.eq_of_mul_eq_mul_left (by positivity) this
  have hq5_val : q5 = 2 ^ (a + r) * q := by
    have : 5 ^ (a + r) * q5 = 5 ^ (a + r) * (2 ^ (a + r) * q) := by
      have : 1 + 5 ^ (a + r) * q5 = 1 + 5 ^ (a + r) * (2 ^ (a + r) * q) := by
        rw [← hx5, hxeq, h10ar]; ring
      omega
    exact Nat.eq_of_mul_eq_mul_left (by positivity) this
  have hmod2 : q ≡ m * w [MOD 2] := by
    have h5mod : 5 ^ (a + r) ≡ 1 [MOD 2] := by
      have : 5 ≡ 1 [MOD 2] := by decide
      simpa using this.pow (a + r)
    have h1 : 5 ^ (a + r) * q ≡ 5 ^ (a + r) * (m * w) [MOD 2] := by
      rw [← hq2_val]
      refine hq2_mod.trans ?_
      rw [show 5 ^ a * m * (5 ^ r * w) = 5 ^ (a + r) * (m * w) by rw [pow_add]; ring]
    simpa using (h5mod.mul_right q).symm.trans (h1.trans (h5mod.mul_right (m * w)))
  have hmod5 : q ≡ m * w [MOD 5] := by
    have h1 : 2 ^ (a + r) * q ≡ 2 ^ (a + r) * (m * w) [MOD 5] := by
      rw [← hq5_val]
      refine hq5_mod.trans ?_
      rw [show 2 ^ a * m * (2 ^ r * w) = 2 ^ (a + r) * (m * w) by rw [pow_add]; ring]
    exact Nat.ModEq.cancel_left_of_coprime ((by decide : Nat.Coprime 5 2).pow_right _) h1
  have hmod10 : q ≡ m * w [MOD 10] := by
    rw [Nat.ModEq] at hmod2 hmod5 ⊢
    omega
  exact ⟨q, hxeq, hmod10⟩

/-! ### Part 2: Basic properties of tetration `tet n k` and `P n k := tet n (k + 1) - tet n k` -/

def P (n k : ℕ) : ℕ := tet n (k + 1) - tet n k

lemma tet_pos {n : ℕ} (hn : 2 ≤ n) (k : ℕ) : 0 < tet n k := by
  induction k with
  | zero => simp [tet]
  | succ k _ =>
    simp only [tet]
    exact pow_pos (by omega) _

lemma tet_lt_succ {n : ℕ} (hn : 2 ≤ n) (k : ℕ) : tet n k < tet n (k + 1) := by
  induction k with
  | zero => simp [tet]; omega
  | succ k ih =>
    simp only [tet]
    exact Nat.pow_lt_pow_right (by omega) ih

lemma tet_ge_succ {n : ℕ} (hn : 2 ≤ n) (k : ℕ) : k + 1 ≤ tet n k := by
  induction k with
  | zero => simp [tet]
  | succ k ih =>
    have hlt := tet_lt_succ hn k
    omega

lemma P_pos {n : ℕ} (hn : 2 ≤ n) (k : ℕ) : 0 < P n k := by
  unfold P
  have := tet_lt_succ hn k
  omega

lemma P_succ_eq {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    P n (k + 1) = tet n (k + 1) * (n ^ P n k - 1) := by
  unfold P
  have hle : tet n k ≤ tet n (k + 1) := (tet_lt_succ hn k).le
  have hadd : tet n (k + 1) = tet n k + (tet n (k + 1) - tet n k) := (Nat.add_sub_of_le hle).symm
  change n ^ tet n (k + 1) - n ^ tet n k = n ^ tet n k * (n ^ (tet n (k + 1) - tet n k) - 1)
  conv_lhs => rw [hadd, pow_add]
  rw [Nat.mul_sub_left_distrib, mul_one]

lemma tet_mod_two {n : ℕ} (hn : 2 ≤ n) {k : ℕ} (hk : 1 ≤ k) :
    tet n k % 2 = n % 2 := by
  cases k with
  | zero => omega
  | succ k' =>
    change n ^ tet n k' % 2 = n % 2
    have hpos : 0 < tet n k' := tet_pos hn k'
    rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
    · have h2 : 2 ∣ n ^ tet n k' := dvd_pow ⟨m, by omega⟩ hpos.ne'
      omega
    · have hodd : Odd (n ^ tet n k') := Odd.pow ⟨m, hm⟩
      rcases hodd with ⟨r, hr⟩
      omega

lemma two_dvd_P {n : ℕ} (hn : 2 ≤ n) {k : ℕ} (hk : 1 ≤ k) : 2 ∣ P n k := by
  unfold P
  have h1 := tet_mod_two hn hk
  have h2 := tet_mod_two hn (show 1 ≤ k + 1 by omega)
  have hle := (tet_lt_succ hn k).le
  omega

lemma tet_mod_four_of_odd {n : ℕ} (hn : 2 ≤ n) (hodd : n % 2 = 1) {k : ℕ} (hk : 1 ≤ k) :
    tet n k % 4 = n % 4 := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp [tet]
    | succ k' =>
      have ht_odd : tet n (k' + 1) % 2 = 1 := by
        rw [tet_mod_two hn (by omega), hodd]
      rcases Nat.odd_iff.mpr ht_odd with ⟨m, hm⟩
      change n ^ tet n (k' + 1) % 4 = n % 4
      rw [hm, pow_add, pow_one, pow_mul]
      have hsq : n ^ 2 % 4 = 1 := by
        have h : n % 4 = 1 ∨ n % 4 = 3 := by omega
        rcases h with h | h <;> simp [pow_two, Nat.mul_mod, h]
      rw [Nat.mul_mod, Nat.pow_mod, hsq]
      simp

lemma four_dvd_tet_of_even {n : ℕ} (hn : 2 ≤ n) (heven : n % 2 = 0) {k : ℕ} (hk : 2 ≤ k) :
    4 ∣ tet n k := by
  cases k with
  | zero => omega
  | succ k' =>
    have hge : 2 ≤ tet n k' := by have := tet_ge_succ hn k'; omega
    change 4 ∣ n ^ tet n k'
    have h2n : 2 ∣ n := Nat.dvd_of_mod_eq_zero heven
    have h4 : 2 ^ 2 ∣ n ^ tet n k' := (pow_dvd_pow_of_dvd h2n 2).trans (pow_dvd_pow n hge)
    simpa using h4

lemma four_dvd_P_of_odd {n : ℕ} (hn : 2 ≤ n) (hodd : n % 2 = 1) {k : ℕ} (hk : 1 ≤ k) :
    4 ∣ P n k := by
  unfold P
  have h1 := tet_mod_four_of_odd hn hodd hk
  have h2 := tet_mod_four_of_odd hn hodd (show 1 ≤ k + 1 by omega)
  have hle := (tet_lt_succ hn k).le
  omega

lemma four_dvd_P_of_even {n : ℕ} (hn : 2 ≤ n) (heven : n % 2 = 0) {k : ℕ} (hk : 2 ≤ k) :
    4 ∣ P n k := by
  unfold P
  have h1 := four_dvd_tet_of_even hn heven hk
  have h2 := four_dvd_tet_of_even hn heven (show 2 ≤ k + 1 by omega)
  exact Nat.dvd_sub h2 h1

lemma four_dvd_P {n : ℕ} (hn : 2 ≤ n) {k : ℕ} (hk : 2 ≤ k) : 4 ∣ P n k := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · exact four_dvd_P_of_even hn h hk
  · exact four_dvd_P_of_odd hn h (by omega)

lemma tet_mod_five_const {n : ℕ} (hn : 2 ≤ n) (h5 : n % 5 ≠ 0) {k : ℕ} (hk : 2 ≤ k) :
    tet n (k + 1) % 5 = tet n 3 % 5 := by
  have hmod4 : tet n k % 4 = tet n 2 % 4 := by
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · have h1 := four_dvd_tet_of_even hn h hk
      have h2 := four_dvd_tet_of_even hn h (le_refl 2)
      omega
    · rw [tet_mod_four_of_odd hn h (by omega), tet_mod_four_of_odd hn h (by omega)]
  have hpow4 : n ^ 4 % 5 = 1 := by
    have h : n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
    rcases h with h | h | h | h <;> simp [Nat.pow_mod, h]
  have hpow_eq : ∀ a : ℕ, n ^ a % 5 = n ^ (a % 4) % 5 := by
    intro a
    conv_lhs => rw [← Nat.div_add_mod a 4]
    rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod, hpow4]
    simp
  change n ^ tet n k % 5 = n ^ tet n 2 % 5
  rw [hpow_eq (tet n k), hpow_eq (tet n 2), hmod4]

/-! ### Part 3: Exact 2-adic and 5-adic valuations of `P n k` -/

lemma v2_P_odd_one_mod4 {n : ℕ} (hn : 2 ≤ n) (h4 : n % 4 = 1) :
    ∀ k : ℕ, 1 ≤ k → padicValNat 2 (P n k) = (k + 1) * padicValNat 2 (n - 1) := by
  let a := padicValNat 2 (n - 1)
  have ha : 2 ≤ a := by
    have hd4 : 2 ^ 2 ∣ n - 1 := by omega
    exact (padicValNat_dvd_iff_le (by omega : n - 1 ≠ 0)).mp hd4
  have hdvd : 2 ^ a ∣ n - 1 := pow_padicValNat_dvd
  let u := (n - 1) / 2 ^ a
  have hdiv : 2 ^ a * u = n - 1 := Nat.mul_div_cancel' hdvd
  have hn_eq : n = 1 + 2 ^ a * u := by omega
  have hu : ¬ 2 ∣ u := by
    intro h2u
    have h1 : 2 ^ (a + 1) ∣ n - 1 := by
      rcases h2u with ⟨r, hr⟩
      refine ⟨r, ?_⟩
      rw [← hdiv, hr, pow_succ]; ring
    exact pow_succ_padicValNat_not_dvd (by omega : n - 1 ≠ 0) h1
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      have hP1 : P n 1 = n * (n ^ (n - 1) - 1) := by
        have h := P_succ_eq hn 0
        simpa [P, tet] using h
      rw [hP1, padicValNat.mul (by omega) (by
        have : 1 < n ^ (n - 1) := Nat.one_lt_pow (by omega) (by omega)
        omega)]
      have h2n : padicValNat 2 n = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
      rw [h2n, zero_add, hn_eq, lte_two_val ha hu (by omega)]
      have : padicValNat 2 (1 + 2 ^ a * u - 1) = a := by rw [← hn_eq]
      rw [this]
      ring
    | succ k' =>
      rw [P_succ_eq hn (k' + 1)]
      have htet_odd : ¬ 2 ∣ tet n (k' + 1 + 1) := by
        have := tet_mod_two hn (show 1 ≤ k' + 1 + 1 by omega)
        omega
      have hP_pos := P_pos hn (k' + 1)
      have hpow_pos : n ^ P n (k' + 1) - 1 ≠ 0 := by
        have : 1 < n ^ P n (k' + 1) := Nat.one_lt_pow hP_pos.ne' (by omega)
        omega
      rw [padicValNat.mul (tet_pos hn _).ne' hpow_pos,
        padicValNat.eq_zero_of_not_dvd htet_odd, zero_add]
      have hstep := lte_two_val ha hu hP_pos
      rw [← hn_eq] at hstep
      rw [hstep, ih (by omega)]
      ring

lemma v2_P_odd_three_mod4 {n : ℕ} (hn : 2 ≤ n) (h4 : n % 4 = 3) :
    ∀ k : ℕ, 1 ≤ k → padicValNat 2 (P n k) = k * padicValNat 2 (n + 1) + 1 := by
  let a := padicValNat 2 (n + 1)
  have ha : 2 ≤ a := by
    have hd4 : 2 ^ 2 ∣ n + 1 := by omega
    exact (padicValNat_dvd_iff_le (by omega : n + 1 ≠ 0)).mp hd4
  have hnsq_ge4 : 4 ≤ n ^ 2 := by nlinarith
  have hsq_val : padicValNat 2 (n ^ 2 - 1) = a + 1 := by
    have hfac : n ^ 2 - 1 = (n - 1) * (n + 1) := by
      zify [show 1 ≤ n by omega, show 1 ≤ n ^ 2 by omega]; ring
    rw [hfac, padicValNat.mul (by omega) (by omega)]
    have hv1 : padicValNat 2 (n - 1) = 1 := by
      apply padicValNat_eq_of_eq_mul_not_dvd (q := (n - 1) / 2) <;> omega
    omega
  have hdvd : 2 ^ (a + 1) ∣ n ^ 2 - 1 := by
    rw [← hsq_val]; exact pow_padicValNat_dvd
  let u := (n ^ 2 - 1) / 2 ^ (a + 1)
  have hdiv : 2 ^ (a + 1) * u = n ^ 2 - 1 := Nat.mul_div_cancel' hdvd
  have hnsq_eq : n ^ 2 = 1 + 2 ^ (a + 1) * u := by omega
  have hu : ¬ 2 ∣ u := by
    intro h2u
    have h1 : 2 ^ (a + 1 + 1) ∣ n ^ 2 - 1 := by
      rcases h2u with ⟨r, hr⟩
      refine ⟨r, ?_⟩
      rw [← hdiv, hr, pow_succ]; ring
    rw [← hsq_val] at h1
    exact pow_succ_padicValNat_not_dvd (by omega : n ^ 2 - 1 ≠ 0) h1
  have hv2_even_pow : ∀ {m : ℕ}, 0 < m → 2 ∣ m →
      padicValNat 2 (n ^ m - 1) = a + padicValNat 2 m := by
    intro m hm h2m
    rcases h2m with ⟨q, rfl⟩
    have hq_pos : 0 < q := by omega
    rw [pow_mul, hnsq_eq, lte_two_val (by omega) hu hq_pos,
      padicValNat.mul (by omega) hq_pos.ne', padicValNat_self]
    omega
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      have hP1 : P n 1 = n * (n ^ (n - 1) - 1) := by
        have h := P_succ_eq hn 0
        simpa [P, tet] using h
      rw [hP1, padicValNat.mul (by omega) (by
        have : 1 < n ^ (n - 1) := Nat.one_lt_pow (by omega) (by omega)
        omega), padicValNat.eq_zero_of_not_dvd (by omega), zero_add]
      rw [hv2_even_pow (by omega) (by omega)]
      have hv1 : padicValNat 2 (n - 1) = 1 := by
        apply padicValNat_eq_of_eq_mul_not_dvd (q := (n - 1) / 2) <;> omega
      rw [hv1]
      ring
    | succ k' =>
      rw [P_succ_eq hn (k' + 1)]
      have htet_odd : ¬ 2 ∣ tet n (k' + 1 + 1) := by
        have := tet_mod_two hn (show 1 ≤ k' + 1 + 1 by omega)
        omega
      have hP_pos := P_pos hn (k' + 1)
      have hpow_pos : n ^ P n (k' + 1) - 1 ≠ 0 := by
        have : 1 < n ^ P n (k' + 1) := Nat.one_lt_pow hP_pos.ne' (by omega)
        omega
      rw [padicValNat.mul (tet_pos hn _).ne' hpow_pos,
        padicValNat.eq_zero_of_not_dvd htet_odd, zero_add]
      rw [hv2_even_pow hP_pos (two_dvd_P hn (by omega)), ih (by omega)]
      ring

lemma v2_P_even {n : ℕ} (hn : 2 ≤ n) (heven : n % 2 = 0) {k : ℕ} (hk : 1 ≤ k) :
    padicValNat 2 (P n k) = padicValNat 2 n * tet n (k - 1) := by
  cases k with
  | zero => omega
  | succ k' =>
    rw [P_succ_eq hn k']
    have hP_pos := P_pos hn k'
    have hpow_odd : ¬ 2 ∣ (n ^ P n k' - 1) := by
      have h2 : 2 ∣ n ^ P n k' := dvd_pow (Nat.dvd_of_mod_eq_zero heven) hP_pos.ne'
      have h1 : 1 ≤ n ^ P n k' := Nat.one_le_pow _ _ (by omega)
      omega
    have hpow_ne : n ^ P n k' - 1 ≠ 0 := by
      have : 1 < n ^ P n k' := Nat.one_lt_pow hP_pos.ne' (by omega)
      omega
    rw [padicValNat.mul (tet_pos hn _).ne' hpow_ne,
      padicValNat.eq_zero_of_not_dvd hpow_odd, add_zero]
    simp only [tet, Nat.add_sub_cancel, padicValNat.pow, mul_comm]

lemma v5_P_div5 {n : ℕ} (hn : 2 ≤ n) (h5 : n % 5 = 0) {k : ℕ} (hk : 1 ≤ k) :
    padicValNat 5 (P n k) = padicValNat 5 n * tet n (k - 1) := by
  cases k with
  | zero => omega
  | succ k' =>
    rw [P_succ_eq hn k']
    have hP_pos := P_pos hn k'
    have hpow_ndvd : ¬ 5 ∣ (n ^ P n k' - 1) := by
      have h5d : 5 ∣ n ^ P n k' := dvd_pow (Nat.dvd_of_mod_eq_zero h5) hP_pos.ne'
      have h1 : 1 ≤ n ^ P n k' := Nat.one_le_pow _ _ (by omega)
      omega
    have hpow_ne : n ^ P n k' - 1 ≠ 0 := by
      have : 1 < n ^ P n k' := Nat.one_lt_pow hP_pos.ne' (by omega)
      omega
    rw [padicValNat.mul (tet_pos hn _).ne' hpow_ne,
      padicValNat.eq_zero_of_not_dvd hpow_ndvd, add_zero]
    simp only [tet, Nat.add_sub_cancel, padicValNat.pow, mul_comm]

def ord5 (n : ℕ) : ℕ :=
  if n % 5 = 1 then 1 else if n % 5 = 4 then 2 else 4

lemma ord5_dvd_four (n : ℕ) : ord5 n ∣ 4 := by
  unfold ord5; split_ifs <;> decide

lemma ord5_not_dvd_five (n : ℕ) : ¬ 5 ∣ ord5 n := by
  unfold ord5; split_ifs <;> decide

lemma ord5_pos (n : ℕ) : 0 < ord5 n := by
  unfold ord5; split_ifs <;> omega

lemma five_dvd_pow_ord5_sub_one {n : ℕ} (hn : 2 ≤ n) (h5 : n % 5 ≠ 0) :
    5 ∣ n ^ ord5 n - 1 := by
  have h : n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  have h1 : 1 ≤ n ^ ord5 n := Nat.one_le_pow _ _ (by omega)
  have hmod : n ^ ord5 n % 5 = 1 := by
    rcases h with h | h | h | h <;> simp [ord5, h, Nat.pow_mod]
  omega

lemma v5_P_step {n : ℕ} (hn : 2 ≤ n) (h5 : n % 5 ≠ 0) {k : ℕ}
    (he : ord5 n ∣ P n k) :
    padicValNat 5 (P n (k + 1)) = padicValNat 5 (n ^ ord5 n - 1) + padicValNat 5 (P n k) := by
  let e := ord5 n
  let c := padicValNat 5 (n ^ e - 1)
  have h1lt : 1 < n ^ e := Nat.one_lt_pow (ord5_pos n).ne' (by omega)
  have hc : 1 ≤ c := one_le_padicValNat_of_dvd (by omega) (five_dvd_pow_ord5_sub_one hn h5)
  have hdvd : 5 ^ c ∣ n ^ e - 1 := pow_padicValNat_dvd
  let u := (n ^ e - 1) / 5 ^ c
  have hdiv : 5 ^ c * u = n ^ e - 1 := Nat.mul_div_cancel' hdvd
  have hne_eq : n ^ e = 1 + 5 ^ c * u := by omega
  have hu : ¬ 5 ∣ u := by
    intro h5u
    have h1 : 5 ^ (c + 1) ∣ n ^ e - 1 := by
      rcases h5u with ⟨r, hr⟩
      refine ⟨r, ?_⟩
      rw [← hdiv, hr, pow_succ]; ring
    exact pow_succ_padicValNat_not_dvd (by omega : n ^ e - 1 ≠ 0) h1
  rw [P_succ_eq hn k]
  have htet_ndvd : ¬ 5 ∣ tet n (k + 1) := by
    simp only [tet]
    exact fun hd => h5 (Nat.dvd_iff_mod_eq_zero.mp (Nat.prime_five.dvd_of_dvd_pow hd))
  have hP_pos := P_pos hn k
  have hpow_ne : n ^ P n k - 1 ≠ 0 := by
    have : 1 < n ^ P n k := Nat.one_lt_pow hP_pos.ne' (by omega)
    omega
  rw [padicValNat.mul (tet_pos hn _).ne' hpow_ne,
    padicValNat.eq_zero_of_not_dvd htet_ndvd, zero_add]
  rcases he with ⟨q, hq⟩
  have hq_pos : 0 < q := by
    by_contra h0
    have : q = 0 := by omega
    rw [this, mul_zero] at hq
    omega
  rw [hq, pow_mul, hne_eq, lte_five_val hc hu hq_pos,
    padicValNat.mul (ord5_pos n).ne' hq_pos.ne',
    padicValNat.eq_zero_of_not_dvd (ord5_not_dvd_five n), zero_add, ← hne_eq]

lemma v5_P_one_cases {n : ℕ} (hn : 2 ≤ n) (h5 : n % 5 ≠ 0) :
    let c := padicValNat 5 (n ^ ord5 n - 1)
    (n % 5 = 1 → padicValNat 5 (P n 1) = 2 * c) ∧
    (n % 5 = 4 → n % 2 = 1 → padicValNat 5 (P n 1) = c) ∧
    ((n % 5 = 2 ∨ n % 5 = 3) → n % 4 = 1 → padicValNat 5 (P n 1) = c) ∧
    ((n % 5 = 2 ∨ n % 5 = 3) → n % 4 = 3 → padicValNat 5 (P n 1) = 0) ∧
    (n % 2 = 0 → n % 5 ≠ 1 → padicValNat 5 (P n 1) = 0) := by
  intro c
  have hP1 : P n 1 = n * (n ^ (n - 1) - 1) := by
    have h := P_succ_eq hn 0
    simpa [P, tet] using h
  have hnd5 : ¬ 5 ∣ n := fun hd => h5 (Nat.dvd_iff_mod_eq_zero.mp hd)
  have hpow_ne : n ^ (n - 1) - 1 ≠ 0 := by
    have : 1 < n ^ (n - 1) := Nat.one_lt_pow (by omega) (by omega)
    omega
  have hred : padicValNat 5 (P n 1) = padicValNat 5 (n ^ (n - 1) - 1) := by
    rw [hP1, padicValNat.mul (by omega) hpow_ne, padicValNat.eq_zero_of_not_dvd hnd5, zero_add]
  have hv_of_dvd : ord5 n ∣ n - 1 → padicValNat 5 (P n 1) = c + padicValNat 5 (n - 1) := by
    intro hd
    have h1 := v5_P_step hn h5 (k := 0) (by simpa [P, tet] using hd)
    simpa [P, tet] using h1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hm1
    have he1 : ord5 n = 1 := by simp [ord5, hm1]
    have h := hv_of_dvd (by rw [he1]; exact one_dvd _)
    have hc_eq : c = padicValNat 5 (n - 1) := by simp [c, he1]
    omega
  · intro hm4 hodd
    have he2 : ord5 n = 2 := by simp [ord5, hm4]
    have h := hv_of_dvd (by rw [he2]; omega)
    have hv0 : padicValNat 5 (n - 1) = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
    omega
  · intro hm23 h41
    have he4 : ord5 n = 4 := by rcases hm23 with h | h <;> simp [ord5, h]
    have h := hv_of_dvd (by rw [he4]; omega)
    have hv0 : padicValNat 5 (n - 1) = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
    omega
  · intro hm23 h43
    rw [hred]
    apply padicValNat.eq_zero_of_not_dvd
    have hmod : n ^ (n - 1) % 5 = 4 := by
      have h1 : n - 1 = 4 * ((n - 1) / 4) + 2 := by omega
      rw [h1, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
      rcases hm23 with h | h <;> simp [Nat.pow_mod, h]
    have h1 : 1 ≤ n ^ (n - 1) := Nat.one_le_pow _ _ (by omega)
    omega
  · intro hev hne1
    rw [hred]
    apply padicValNat.eq_zero_of_not_dvd
    have h1 : 1 ≤ n ^ (n - 1) := Nat.one_le_pow _ _ (by omega)
    have hmod_ne1 : n ^ (n - 1) % 5 ≠ 1 := by
      have h1' : n - 1 = 4 * ((n - 1) / 4) + (n - 1) % 4 := (Nat.div_add_mod _ _).symm
      have hr : (n - 1) % 4 = 1 ∨ (n - 1) % 4 = 3 := by omega
      rw [h1', pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
      have hm : n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
      rcases hm with hm | hm | hm <;> rcases hr with hr | hr <;> simp [Nat.pow_mod, hm, hr]
    omega

/-! ### Part 4: Growth bounds (for `2 ∣ n` and `5 ∣ n`) -/

lemma two_mul_lt_two_pow : ∀ m : ℕ, 4 ≤ m → 2 * m < 2 ^ m := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ihm =>
    by_cases hm3 : m = 3
    · subst hm3; norm_num
    · have := ihm (by omega); rw [pow_succ]; omega

lemma tet_ge_four_of_ge4 {n : ℕ} (hn : 4 ≤ n) {j : ℕ} (hj : 1 ≤ j) : 4 ≤ tet n j := by
  cases j with
  | zero => omega
  | succ j' =>
    change 4 ≤ n ^ tet n j'
    have h1 : n ≤ n ^ tet n j' := Nat.le_self_pow (tet_pos (by omega) j').ne' n
    omega

lemma tet_gt_lin_even {n c : ℕ} (hn : 4 ≤ n) (hc : 5 ^ c ≤ n ^ 2 + 1) :
    ∀ k : ℕ, 3 ≤ k → (k + 1) * c < tet n (k - 1) := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk2 : k = 2
    · subst hk2
      have h5c : 4 * c < 4 * 5 ^ c := by
        have : c < 5 ^ c := Nat.lt_pow_self (by norm_num)
        omega
      have hsq : 4 * (n ^ 2 + 1) ≤ n ^ 4 := by
        have h16 : 16 ≤ n ^ 2 := by nlinarith
        have h1 : 4 * n ^ 2 + 4 ≤ n ^ 2 * n ^ 2 := by nlinarith
        calc 4 * (n ^ 2 + 1) = 4 * n ^ 2 + 4 := by ring
          _ ≤ n ^ 2 * n ^ 2 := h1
          _ = n ^ 4 := by ring
      have hpow : n ^ 4 ≤ n ^ n := Nat.pow_le_pow_right (by omega) hn
      have htet2 : tet n 2 = n ^ n := by simp [tet]
      rw [show 2 + 1 - 1 = 2 by omega, htet2]
      omega
    · have hk3 : 3 ≤ k := by omega
      have hprev := ih hk3
      have hsub : k + 1 - 1 = k := by omega
      rw [hsub]
      have htet_step : tet n (k - 1) + c < tet n k := by
        have hk_eq : k = (k - 1) + 1 := by omega
        conv_rhs => rw [hk_eq, tet]
        have hge4 : 4 ≤ tet n (k - 1) := tet_ge_four_of_ge4 hn (by omega)
        have h2pow := two_mul_lt_two_pow (tet n (k - 1)) hge4
        have hnpow : 2 ^ tet n (k - 1) ≤ n ^ tet n (k - 1) := Nat.pow_le_pow_left (by omega) _
        have hc_lt : c < tet n (k - 1) := by nlinarith
        omega
      nlinarith

lemma tet_gt_lin_two : ∀ k : ℕ, 3 ≤ k → k - 2 < tet 2 (k - 1) := by
  intro k hk
  have := tet_ge_succ (n := 2) (by omega) (k - 1)
  omega

lemma tet_gt_lin_div5 {n c : ℕ} (hn : 5 ≤ n) (hc : 2 ^ c ≤ n ^ 2 - 1) :
    ∀ k : ℕ, 3 ≤ k → (k + 1) * c < tet n (k - 1) := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk2 : k = 2
    · subst hk2
      have h2c : 4 * c < 4 * 2 ^ c := by
        have : c < 2 ^ c := Nat.lt_pow_self (by norm_num)
        omega
      have hsq : 4 * (n ^ 2 - 1) ≤ n ^ 4 := by
        have h25 : 25 ≤ n ^ 2 := by nlinarith
        have h1 : 4 * n ^ 2 ≤ n ^ 2 * n ^ 2 := by nlinarith
        calc 4 * (n ^ 2 - 1) ≤ 4 * n ^ 2 := by omega
          _ ≤ n ^ 2 * n ^ 2 := h1
          _ = n ^ 4 := by ring
      have hpow : n ^ 4 ≤ n ^ n := Nat.pow_le_pow_right (by omega) (by omega)
      have htet2 : tet n 2 = n ^ n := by simp [tet]
      rw [show 2 + 1 - 1 = 2 by omega, htet2]
      omega
    · have hk3 : 3 ≤ k := by omega
      have hprev := ih hk3
      have hsub : k + 1 - 1 = k := by omega
      rw [hsub]
      have htet_step : tet n (k - 1) + c < tet n k := by
        have hk_eq : k = (k - 1) + 1 := by omega
        conv_rhs => rw [hk_eq, tet]
        have hge4 : 4 ≤ tet n (k - 1) := tet_ge_four_of_ge4 (by omega) (by omega)
        have h2pow := two_mul_lt_two_pow (tet n (k - 1)) hge4
        have hnpow : 2 ^ tet n (k - 1) ≤ n ^ tet n (k - 1) := Nat.pow_le_pow_left (by omega) _
        have hc_lt : c < tet n (k - 1) := by nlinarith
        omega
      nlinarith

/-! ### Part 5: Phase digit characterization and finite `decide` membership lemmas -/

lemma phaseDigit_eq_five_of_v2_lt_v5 {n k : ℕ} (hn : 2 ≤ n)
    (hlt : padicValNat 2 (P n k) < padicValNat 5 (P n k)) :
    phaseDigit n k = 5 := by
  unfold phaseDigit
  change (10 - (P n k / 10 ^ min (padicValNat 2 (P n k)) (padicValNat 5 (P n k))) % 10) % 10 = 5
  have hmin : min (padicValNat 2 (P n k)) (padicValNat 5 (P n k)) = padicValNat 2 (P n k) :=
    Nat.min_eq_left hlt.le
  rw [hmin]
  set d := padicValNat 2 (P n k)
  have hP0 : P n k ≠ 0 := (P_pos hn k).ne'
  have hd2 : 2 ^ d ∣ P n k := pow_padicValNat_dvd
  have hd5 : 5 ^ (d + 1) ∣ P n k := (padicValNat_dvd_iff_le hP0).mpr hlt
  have hcop : Nat.Coprime (2 ^ d) (5 ^ d) := (by decide : Nat.Coprime 2 5).pow _ _
  have hd10 : 10 ^ d ∣ P n k := by
    rw [ten_pow d]
    exact hcop.mul_dvd_of_dvd_of_dvd hd2 ((pow_dvd_pow 5 (Nat.le_succ d)).trans hd5)
  let q := P n k / 10 ^ d
  have hPeq : P n k = 10 ^ d * q := (Nat.mul_div_cancel' hd10).symm
  have h2nd : ¬ 2 ∣ q := by
    intro h2q
    have h2succ : 2 ^ (d + 1) ∣ P n k := by
      rcases h2q with ⟨r, hr⟩
      refine ⟨5 ^ d * r, ?_⟩
      rw [hPeq, hr, ten_pow d, pow_succ]
      ring
    exact pow_succ_padicValNat_not_dvd hP0 h2succ
  have h5d : 5 ∣ q := by
    have h1 : 5 ^ (d + 1) ∣ 2 ^ d * (5 ^ d * q) := by
      rwa [show 2 ^ d * (5 ^ d * q) = P n k by rw [hPeq, ten_pow d]; ring]
    have hcop' : Nat.Coprime (5 ^ (d + 1)) (2 ^ d) := (by decide : Nat.Coprime 5 2).pow _ _
    have h2 : 5 ^ (d + 1) ∣ 5 ^ d * q := hcop'.dvd_of_dvd_mul_left h1
    rcases h2 with ⟨r, hr⟩
    refine ⟨r, ?_⟩
    have : 5 ^ d * q = 5 ^ d * (5 * r) := by rw [hr, pow_succ]; ring
    exact Nat.eq_of_mul_eq_mul_left (by positivity) this
  have hqmod : q % 10 = 5 := by omega
  change (10 - q % 10) % 10 = 5
  rw [hqmod]

lemma phaseDigit_even_of_v5_lt_v2 {n k : ℕ} (hn : 2 ≤ n)
    (hlt : padicValNat 5 (P n k) < padicValNat 2 (P n k)) :
    let d := padicValNat 5 (P n k)
    phaseDigit n k % 2 = 0 ∧ phaseDigit n k % 5 ≠ 0 ∧
      phaseDigit n k < 10 ∧
      (phaseDigit n k + (P n k / 10 ^ d)) % 5 = 0 := by
  intro d
  have hmin : min (padicValNat 2 (P n k)) (padicValNat 5 (P n k)) = d :=
    Nat.min_eq_right hlt.le
  have hP0 : P n k ≠ 0 := (P_pos hn k).ne'
  have hd5 : 5 ^ d ∣ P n k := pow_padicValNat_dvd
  have hd2 : 2 ^ (d + 1) ∣ P n k := (padicValNat_dvd_iff_le hP0).mpr hlt
  have hcop : Nat.Coprime (2 ^ d) (5 ^ d) := (by decide : Nat.Coprime 2 5).pow _ _
  have hd10 : 10 ^ d ∣ P n k := by
    rw [ten_pow d]
    exact hcop.mul_dvd_of_dvd_of_dvd ((pow_dvd_pow 2 (Nat.le_succ d)).trans hd2) hd5
  let q := P n k / 10 ^ d
  have hPeq : P n k = 10 ^ d * q := (Nat.mul_div_cancel' hd10).symm
  have h5nd : ¬ 5 ∣ q := by
    intro h5q
    have h5succ : 5 ^ (d + 1) ∣ P n k := by
      rcases h5q with ⟨r, hr⟩
      refine ⟨2 ^ d * r, ?_⟩
      rw [hPeq, hr, ten_pow d, pow_succ]
      ring
    exact pow_succ_padicValNat_not_dvd hP0 h5succ
  have h2d : 2 ∣ q := by
    have h1 : 2 ^ (d + 1) ∣ 5 ^ d * (2 ^ d * q) := by
      rwa [show 5 ^ d * (2 ^ d * q) = P n k by rw [hPeq, ten_pow d]; ring]
    have hcop' : Nat.Coprime (2 ^ (d + 1)) (5 ^ d) := (by decide : Nat.Coprime 2 5).pow _ _
    have h2 : 2 ^ (d + 1) ∣ 2 ^ d * q := hcop'.dvd_of_dvd_mul_left h1
    rcases h2 with ⟨r, hr⟩
    refine ⟨r, ?_⟩
    have : 2 ^ d * q = 2 ^ d * (2 * r) := by rw [hr, pow_succ]; ring
    exact Nat.eq_of_mul_eq_mul_left (by positivity) this
  have hph : phaseDigit n k = (10 - q % 10) % 10 := by
    unfold phaseDigit
    change (10 - (P n k / 10 ^ min (padicValNat 2 (P n k)) (padicValNat 5 (P n k))) % 10) % 10 = _
    rw [hmin]
  rw [hph]
  omega

lemma phaseDigit_even_geom_step {n : ℕ} (hn : 2 ≤ n) (h5 : n % 5 ≠ 0) :
    ∃ r : ℕ, r % 5 ≠ 0 ∧ ∀ k : ℕ, ord5 n ∣ P n k → tet n (k + 1) ≡ tet n 3 [MOD 5] →
      padicValNat 5 (P n k) < padicValNat 2 (P n k) →
      padicValNat 5 (P n (k + 1)) < padicValNat 2 (P n (k + 1)) →
      phaseDigit n (k + 1) ≡ r * phaseDigit n k [MOD 5] := by
  let e := ord5 n
  let c := padicValNat 5 (n ^ e - 1)
  have h1lt : 1 < n ^ e := Nat.one_lt_pow (ord5_pos n).ne' (by omega)
  have hc : 1 ≤ c := one_le_padicValNat_of_dvd (by omega) (five_dvd_pow_ord5_sub_one hn h5)
  have hdvd : 5 ^ c ∣ n ^ e - 1 := pow_padicValNat_dvd
  let u := (n ^ e - 1) / 5 ^ c
  have hdiv : 5 ^ c * u = n ^ e - 1 := Nat.mul_div_cancel' hdvd
  have hne_eq : n ^ e = 1 + 5 ^ c * u := by omega
  have hu : ¬ 5 ∣ u := by
    intro h5u
    have h1 : 5 ^ (c + 1) ∣ n ^ e - 1 := by
      rcases h5u with ⟨r, hr⟩
      refine ⟨r, ?_⟩
      rw [← hdiv, hr, pow_succ]; ring
    exact pow_succ_padicValNat_not_dvd (by omega : n ^ e - 1 ≠ 0) h1
  have hcop_e2 : Nat.Coprime (e * 2 ^ c) 5 := by
    have he5 : Nat.Coprime e 5 := by
      have := ord5_dvd_four n
      have h45 : Nat.Coprime 4 5 := by decide
      exact h45.coprime_dvd_left this
    exact he5.mul_left ((by decide : Nat.Coprime 2 5).pow_left c)
  have hinv_ex : ∃ inv : ℕ, (e * 2 ^ c) * inv ≡ 1 [MOD 5] := by
    refine ⟨(e * 2 ^ c) ^ 3, ?_⟩
    have hnd : ¬ 5 ∣ e * 2 ^ c := fun hd => by
      have := Nat.dvd_gcd hd (dvd_refl 5)
      rw [hcop_e2.gcd_eq_one] at this
      omega
    have hm : (e * 2 ^ c) % 5 = 1 ∨ (e * 2 ^ c) % 5 = 2 ∨ (e * 2 ^ c) % 5 = 3 ∨ (e * 2 ^ c) % 5 = 4 := by
      omega
    rcases hm with hm | hm | hm | hm <;>
      simp [Nat.ModEq, Nat.mul_mod, Nat.pow_mod, hm]
  rcases hinv_ex with ⟨inv, hinv⟩
  let r := tet n 3 * u * inv
  have hr_ne : r % 5 ≠ 0 := by
    have htet3 : ¬ 5 ∣ tet n 3 := by
      simp only [tet]
      exact fun hd => h5 (Nat.dvd_iff_mod_eq_zero.mp (Nat.prime_five.dvd_of_dvd_pow hd))
    have hinv_nd : ¬ 5 ∣ inv := by
      intro h5i
      rw [Nat.ModEq, Nat.mul_mod, Nat.dvd_iff_mod_eq_zero.mp h5i] at hinv
      simp at hinv
    intro hr0
    have hd : 5 ∣ tet n 3 * u * inv := Nat.dvd_of_mod_eq_zero hr0
    rcases Nat.prime_five.dvd_mul.mp hd with h1 | h1
    · rcases Nat.prime_five.dvd_mul.mp h1 with h2 | h2
      · exact htet3 h2
      · exact hu h2
    · exact hinv_nd h1
  refine ⟨r, hr_ne, fun k he_dvd hconst hlt1 hlt2 => ?_⟩
  let t := padicValNat 5 (P n k)
  have hv5_next : padicValNat 5 (P n (k + 1)) = c + t := v5_P_step hn h5 he_dvd
  have hP_pos := P_pos hn k
  have hP1_pos := P_pos hn (k + 1)
  have hd10_k : 10 ^ t ∣ P n k := by
    rw [ten_pow t]
    exact ((by decide : Nat.Coprime 2 5).pow _ _).mul_dvd_of_dvd_of_dvd
      ((padicValNat_dvd_iff_le hP_pos.ne').mpr hlt1.le) pow_padicValNat_dvd
  have hd10_k1 : 10 ^ (c + t) ∣ P n (k + 1) := by
    rw [ten_pow (c + t)]
    have hlt2' : c + t ≤ padicValNat 2 (P n (k + 1)) := by omega
    exact ((by decide : Nat.Coprime 2 5).pow _ _).mul_dvd_of_dvd_of_dvd
      ((padicValNat_dvd_iff_le hP1_pos.ne').mpr hlt2')
      (by rw [← hv5_next]; exact pow_padicValNat_dvd)
  let Qk := P n k / 10 ^ t
  let Qk1 := P n (k + 1) / 10 ^ (c + t)
  have hPk_eq : P n k = 10 ^ t * Qk := (Nat.mul_div_cancel' hd10_k).symm
  have hPk1_eq : P n (k + 1) = 10 ^ (c + t) * Qk1 := (Nat.mul_div_cancel' hd10_k1).symm
  rcases he_dvd with ⟨m, hm⟩
  have hd5m : 5 ^ t ∣ m := by
    have h1 : 5 ^ t ∣ e * m := by rw [← hm]; exact pow_padicValNat_dvd
    have hcop : Nat.Coprime (5 ^ t) e :=
      ((by decide : Nat.Coprime 5 4).coprime_dvd_right (ord5_dvd_four n)).pow_left t
    exact hcop.dvd_of_dvd_mul_left h1
  let w := m / 5 ^ t
  have hm_eq : m = 5 ^ t * w := (Nat.mul_div_cancel' hd5m).symm
  have hew_eq : e * w = 2 ^ t * Qk := by
    have : 5 ^ t * (e * w) = 5 ^ t * (2 ^ t * Qk) := by
      calc 5 ^ t * (e * w) = e * (5 ^ t * w) := by ring
        _ = P n k := by rw [← hm_eq, ← hm]
        _ = 5 ^ t * (2 ^ t * Qk) := by rw [hPk_eq, ten_pow t]; ring
    exact Nat.eq_of_mul_eq_mul_left (by positivity) this
  obtain ⟨q, hq_eq, hq_mod⟩ := lte_five_exists hc t w
  have hpow_sub : n ^ P n k - 1 = 5 ^ (c + t) * q := by
    rw [hm, hm_eq, pow_mul, hne_eq, hq_eq]
    omega
  have hPk1_eq2 : P n (k + 1) = 5 ^ (c + t) * (tet n (k + 1) * q) := by
    rw [P_succ_eq hn k, hpow_sub]
    ring
  have hrel : 2 ^ (c + t) * Qk1 = tet n (k + 1) * q := by
    have : 5 ^ (c + t) * (2 ^ (c + t) * Qk1) = 5 ^ (c + t) * (tet n (k + 1) * q) := by
      calc 5 ^ (c + t) * (2 ^ (c + t) * Qk1)
          = 10 ^ (c + t) * Qk1 := by rw [ten_pow (c + t)]; ring
        _ = P n (k + 1) := hPk1_eq.symm
        _ = 5 ^ (c + t) * (tet n (k + 1) * q) := hPk1_eq2
    exact Nat.eq_of_mul_eq_mul_left (by positivity) this
  have hQ_mod : Qk1 ≡ r * Qk [MOD 5] := by
    have hstep1 : e * 2 ^ (c + t) * Qk1 ≡ e * (tet n (k + 1) * (u * w)) [MOD 5] := by
      rw [mul_assoc, hrel]
      exact (hq_mod.mul_left (tet n (k + 1))).mul_left e
    have hstep2 : e * (tet n (k + 1) * (u * w)) ≡ tet n 3 * u * (2 ^ t * Qk) [MOD 5] := by
      have hre : e * (tet n (k + 1) * (u * w)) = tet n (k + 1) * u * (e * w) := by ring
      rw [hre, hew_eq]
      exact (hconst.mul_right u).mul_right (2 ^ t * Qk)
    have hstep3 : 2 ^ t * ((e * 2 ^ c) * Qk1) ≡ 2 ^ t * (tet n 3 * u * Qk) [MOD 5] := by
      have h1 : 2 ^ t * ((e * 2 ^ c) * Qk1) = e * 2 ^ (c + t) * Qk1 := by rw [pow_add]; ring
      have h2 : 2 ^ t * (tet n 3 * u * Qk) = tet n 3 * u * (2 ^ t * Qk) := by ring
      rw [h1, h2]
      exact hstep1.trans hstep2
    have hstep4 : (e * 2 ^ c) * Qk1 ≡ tet n 3 * u * Qk [MOD 5] :=
      Nat.ModEq.cancel_left_of_coprime ((by decide : Nat.Coprime 5 2).pow_right t) hstep3
    have hstep5 : (e * 2 ^ c) * inv * Qk1 ≡ r * Qk [MOD 5] := by
      have h1 : (e * 2 ^ c) * inv * Qk1 = inv * ((e * 2 ^ c) * Qk1) := by ring
      have h2 : r * Qk = inv * (tet n 3 * u * Qk) := by dsimp [r]; ring
      rw [h1, h2]
      exact hstep4.mul_left inv
    have hstep6 : Qk1 ≡ (e * 2 ^ c) * inv * Qk1 [MOD 5] := by
      simpa using (hinv.symm.mul_right Qk1)
    exact hstep6.trans hstep5
  have hph1 := (phaseDigit_even_of_v5_lt_v2 hn hlt1).2.2.2
  have hph2 := (phaseDigit_even_of_v5_lt_v2 hn hlt2).2.2.2
  rw [hv5_next] at hph2
  change (phaseDigit n k + Qk) % 5 = 0 at hph1
  change (phaseDigit n (k + 1) + Qk1) % 5 = 0 at hph2
  rw [Nat.ModEq] at hQ_mod ⊢
  have hmul : (r * (phaseDigit n k + Qk)) % 5 = 0 := by rw [Nat.mul_mod, hph1]; simp
  rw [mul_add, Nat.add_mod] at hmul
  omega

def evenStep (r x : ℕ) : ℕ :=
  let y := (r * x) % 5
  if y % 2 = 0 then y else y + 5

lemma eq_evenStep_of_even_mod5 {r x z : ℕ}
    (hz2 : z % 2 = 0) (hzlt : z < 10) (hmod : z % 5 = (r * x) % 5) :
    z = evenStep r x := by
  unfold evenStep
  dsimp only
  split_ifs <;> omega

lemma compressDigits_even_geom_mem :
    ∀ (s1 : Fin 10) (r : Fin 5),
      s1.val % 2 = 0 → s1.val % 5 ≠ 0 → r.val ≠ 0 →
      (compressDigits s1.val (evenStep r.val s1.val)
        (evenStep r.val (evenStep r.val s1.val))
        (evenStep r.val (evenStep r.val (evenStep r.val s1.val))) : ℕ) ∈ conjecturedSet := by
  decide


def Window (n b : ℕ) : Prop :=
  compressDigits (phaseDigit n b) (phaseDigit n (b+1)) (phaseDigit n (b+2))
    (phaseDigit n (b+3)) ∈ conjecturedSet

lemma case_all_five {n b : ℕ} (hn : 2 ≤ n)
    (hlt : ∀ j : ℕ, j < 4 → padicValNat 2 (P n (b + j)) < padicValNat 5 (P n (b + j))) :
    Window n b := by
  unfold Window
  have h0 : phaseDigit n b = 5 := phaseDigit_eq_five_of_v2_lt_v5 hn (hlt 0 (by omega))
  have h1 : phaseDigit n (b + 1) = 5 := phaseDigit_eq_five_of_v2_lt_v5 hn (hlt 1 (by omega))
  have h2 : phaseDigit n (b + 2) = 5 := phaseDigit_eq_five_of_v2_lt_v5 hn (hlt 2 (by omega))
  have h3 : phaseDigit n (b + 3) = 5 := phaseDigit_eq_five_of_v2_lt_v5 hn (hlt 3 (by omega))
  simp only [h0, h1, h2, h3]
  decide

lemma case_all_even {n b : ℕ} (hn : 2 ≤ n) (h5 : n % 5 ≠ 0)
    (hb : 1 ≤ b) (early : b = 1 → ord5 n ∣ P n 1 ∧ tet n 2 ≡ tet n 3 [MOD 5])
    (hlt : ∀ j : ℕ, j < 4 → padicValNat 5 (P n (b + j)) < padicValNat 2 (P n (b + j))) :
    Window n b := by
  unfold Window
  obtain ⟨r, hr_ne, hgeom⟩ := phaseDigit_even_geom_step hn h5
  have h0 := phaseDigit_even_of_v5_lt_v2 hn (hlt 0 (by omega))
  have h1 := phaseDigit_even_of_v5_lt_v2 hn (hlt 1 (by omega))
  have h2 := phaseDigit_even_of_v5_lt_v2 hn (hlt 2 (by omega))
  have h3 := phaseDigit_even_of_v5_lt_v2 hn (hlt 3 (by omega))
  have hbase : ord5 n ∣ P n b ∧ tet n (b+1) ≡ tet n 3 [MOD 5] := by
    by_cases h : b=1
    · subst b; exact early rfl
    · exact ⟨(ord5_dvd_four n).trans (four_dvd_P hn (by omega)), tet_mod_five_const hn h5 (by omega)⟩
  have hg01 := hgeom b hbase.1 hbase.2 (hlt 0 (by omega)) (hlt 1 (by omega))
  have hg12 := hgeom (b + 1) ((ord5_dvd_four n).trans (four_dvd_P hn (by omega))) (tet_mod_five_const hn h5 (by omega)) (hlt 1 (by omega)) (hlt 2 (by omega))
  have hg23 := hgeom (b + 2) ((ord5_dvd_four n).trans (four_dvd_P hn (by omega))) (tet_mod_five_const hn h5 (by omega)) (hlt 2 (by omega)) (hlt 3 (by omega))
  dsimp only at h0 h1 h2 h3
  let r5 : Fin 5 := ⟨r % 5, Nat.mod_lt r (by omega)⟩
  have hmod_r : ∀ x : ℕ, (r * x) % 5 = (r5.val * x) % 5 := fun x => by
    dsimp only [r5]
    simp [Nat.mul_mod]
  have hs1 : phaseDigit n (b + 1) = evenStep r5.val (phaseDigit n b) :=
    eq_evenStep_of_even_mod5 h1.1 h1.2.2.1 (by rw [Nat.ModEq] at hg01; rw [hg01, hmod_r])
  have hs2 : phaseDigit n (b + 2) =
      evenStep r5.val (evenStep r5.val (phaseDigit n b)) := by
    rw [← hs1]
    exact eq_evenStep_of_even_mod5 h2.1 h2.2.2.1 (by rw [Nat.ModEq] at hg12; rw [hg12, hmod_r])
  have hs3 : phaseDigit n (b + 3) =
      evenStep r5.val (evenStep r5.val (evenStep r5.val (phaseDigit n b))) := by
    rw [← hs2]
    exact eq_evenStep_of_even_mod5 h3.1 h3.2.2.1 (by rw [Nat.ModEq] at hg23; rw [hg23, hmod_r])
  rw [hs1, hs2, hs3]
  exact compressDigits_even_geom_mem
    ⟨phaseDigit n b, h0.2.2.1⟩ r5 h0.1 h0.2.1 hr_ne




theorem first_of_eventual {n s K : ℕ} (late : ∀ k, K ≤ k → speed n k = s) :
    ∃ b, FirstStable n b ∧ speed n b = s := by
  classical
  have ex : ∃ b, StableFrom n b := by
    refine ⟨K+1, by omega, fun k hk => (late k (by omega)).trans (late (K+1) (by omega)).symm⟩
  let b := Nat.find ex
  have hs : StableFrom n b := Nat.find_spec ex
  refine ⟨b, ⟨hs, fun h hh => Nat.find_min' ex hh⟩, ?_⟩
  exact (hs.2 (max b K) (le_max_left _ _)).symm.trans (late _ (le_max_right _ _))

/-- For two affine valuation functions with unequal eventual values, constancy of the
speed forces the smaller line to be strictly smaller at every height in the window.
The last hypothesis on the intercept handles the height-one speed convention. -/
theorem affine_lane {n x a y c : ℕ} (apos : 0<a) (slope : a≤c)
    (ordered : ∃ K, x+K*a < y+K*c) (early : x=a → x<y)
    (values : ∀ t, stableDigits n (t+1) = min (x+t*a) (y+t*c)) :
    ∃ b, FirstStable n b ∧ ∀ t, b≤t+1 → x+t*a<y+t*c := by
  obtain ⟨K, hK⟩ := ordered
  have late_lt (k : ℕ) (hk : K≤k) : x+k*a < y+k*c := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    have h := Nat.mul_le_mul_left j slope
    simp only [add_mul]
    omega
  have ds (k : ℕ) (hk : K≤k) : stableDigits n (k+1) = x+k*a := by
    rw [values, min_eq_left (late_lt k hk).le]
  have ss : ∀ k, K+2≤k → speed n k = a := by
    intro k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show 2≤k by omega)
    have h0 : 2+j = (j+1)+1 := by omega
    have h1 : 2+j-1 = j+1 := by omega
    rw [speed, if_neg (by omega), h0, show j+1+1-1=j+1 by omega,
      ds (j+1) (by omega), ds j (by omega), add_mul, one_mul]
    omega
  obtain ⟨b, hfirst, hs⟩ := first_of_eventual ss
  have fixed (t : ℕ) (ht : b≤t+2) : stableDigits n (t+1) = x+t*a := by
    have inc (j : ℕ) : stableDigits n ((t+j+1)+1) = stableDigits n (t+j+1)+a := by
      have h := (hfirst.1.2 ((t+j+1)+1) (by omega)).trans hs
      rw [speed, if_neg (by omega), show t+j+1+1-1=t+j+1 by omega] at h
      omega
    have all (j : ℕ) : stableDigits n ((t+j)+1) = stableDigits n (t+1)+j*a := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [show t+(j+1)+1=(t+j+1)+1 by omega, inc j, ih, Nat.succ_mul, Nat.add_assoc]
    have h := all K
    rw [ds (t+K) (by omega), add_mul] at h
    omega
  refine ⟨b,hfirst,fun t ht => ?_⟩
  cases t with
  | zero =>
    simp only [Nat.zero_add, zero_mul, add_zero]
    have hb : b=1 := by have := hfirst.1.1; omega
    have hd := fixed 0 (by omega)
    simp only [zero_add, zero_mul, add_zero] at hd
    rw [hb, speed, if_pos rfl, hd] at hs
    exact early hs
  | succ t =>
    have h := fixed t (by omega)
    rw [values] at h
    have hl : x+t*a ≤ y+t*c := by omega
    by_cases ac : a=c
    · subst c
      simp only [Nat.succ_mul]
      omega
    · rw [Nat.succ_mul,Nat.succ_mul]
      omega


theorem balanced {n : ℕ} (hn : 2 ≤ n) (h4 : n % 4 = 1) (h5 : n % 5 = 1)
    (heq_val : padicValNat 2 (n - 1) = padicValNat 5 (n - 1)) :
    ∃ b, FirstStable n b ∧ Window n b := by
  have h10 : n % 10 ≠ 0 := by omega
  let a := padicValNat 2 (n - 1)
  have ha : 2 ≤ a := by
    have hd4 : 2 ^ 2 ∣ n - 1 := by omega
    exact (padicValNat_dvd_iff_le (by omega : n - 1 ≠ 0)).mp hd4
  have hd2 : 2 ^ a ∣ n - 1 := pow_padicValNat_dvd
  have hd5 : 5 ^ a ∣ n - 1 := by rw [show a = padicValNat 5 (n - 1) from heq_val]; exact pow_padicValNat_dvd
  have hd10 : 10 ^ a ∣ n - 1 := by
    rw [ten_pow a]
    exact ((by decide : Nat.Coprime 2 5).pow _ _).mul_dvd_of_dvd_of_dvd hd2 hd5
  let m := (n - 1) / 10 ^ a
  have hdiv : 10 ^ a * m = n - 1 := Nat.mul_div_cancel' hd10
  have hn_eq : n = 1 + 10 ^ a * m := by omega
  have hm2 : m % 2 = 1 := by
    by_contra h2
    have h2m : 2 ∣ m := by omega
    rcases h2m with ⟨r, hr⟩
    have h1 : 2 ^ (a + 1) ∣ n - 1 := by
      refine ⟨5 ^ a * r, ?_⟩
      rw [← hdiv, hr, ten_pow a, pow_succ]
      ring
    exact pow_succ_padicValNat_not_dvd (by omega : n - 1 ≠ 0) h1
  have hm5 : m % 5 ≠ 0 := by
    intro h5m
    have h5d : 5 ∣ m := Nat.dvd_of_mod_eq_zero h5m
    rcases h5d with ⟨r, hr⟩
    have h1 : 5 ^ (a + 1) ∣ n - 1 := by
      refine ⟨2 ^ a * r, ?_⟩
      rw [← hdiv, hr, ten_pow a, pow_succ]
      ring
    rw [show a = padicValNat 5 (n - 1) from heq_val] at h1
    exact pow_succ_padicValNat_not_dvd (by omega : n - 1 ≠ 0) h1
  have hP_ten : ∀ k : ℕ, 1 ≤ k →
      ∃ q, P n k = 10 ^ ((k + 1) * a) * q ∧ q ≡ m ^ (k + 1) [MOD 10] := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero =>
        have hP1 : P n 1 = n * (n ^ (n - 1) - 1) := by
          have h := P_succ_eq hn 0
          simpa [P, tet] using h
        obtain ⟨q, hq_eq, hq_mod⟩ := lte_ten_exists ha a m
        have hpow_sub : n ^ (n - 1) - 1 = 10 ^ (a + a) * q := by
          rw [← hdiv]; conv_lhs => rw [hn_eq]
          rw [hq_eq]; omega
        refine ⟨n * q, ?_, ?_⟩
        · rw [hP1, hpow_sub, show (1 + 1) * a = a + a by ring]; ring
        · have hn10 : n ≡ 1 [MOD 10] := by
            have : 10 ∣ 10 ^ a := dvd_pow_self 10 (by omega)
            rw [hn_eq]; rcases this with ⟨r, hr⟩; rw [hr]; simp [Nat.ModEq, Nat.mul_assoc]
          have h1 : n * q ≡ 1 * (m * m) [MOD 10] := hn10.mul hq_mod
          simpa [pow_two] using h1
      | succ k' =>
        rcases ih (by omega) with ⟨q, hq_eq, hq_mod⟩
        obtain ⟨q', hq'_eq, hq'_mod⟩ := lte_ten_exists ha ((k' + 2) * a) q
        have hpow_sub : n ^ P n (k' + 1) - 1 = 10 ^ (a + (k' + 2) * a) * q' := by
          rw [hq_eq]; conv_lhs => rw [hn_eq]
          rw [hq'_eq]; omega
        refine ⟨tet n (k' + 2) * q', ?_, ?_⟩
        · rw [P_succ_eq hn (k' + 1), hpow_sub, show (k' + 1 + 1 + 1) * a = a + (k' + 2) * a by ring]
          ring
        · have htet10 : tet n (k' + 2) ≡ 1 [MOD 10] := by
            change n ^ tet n (k' + 1) ≡ 1 [MOD 10]
            have hn10 : n ≡ 1 [MOD 10] := by
              have : 10 ∣ 10 ^ a := dvd_pow_self 10 (by omega)
              rw [hn_eq]; rcases this with ⟨r, hr⟩; rw [hr]; simp [Nat.ModEq, Nat.mul_assoc]
            simpa using hn10.pow (tet n (k' + 1))
          have h1 : tet n (k' + 2) * q' ≡ 1 * (m * q) [MOD 10] := htet10.mul hq'_mod
          have h2 : m * q ≡ m * m ^ (k' + 2) [MOD 10] := hq_mod.mul_left m
          have h3 : m * m ^ (k' + 2) = m ^ (k' + 1 + 1 + 1) := by
            rw [← pow_succ']
          rw [h3] at h2
          simpa using h1.trans (by simpa using h2)
  have hph : ∀ k : ℕ, 1 ≤ k → stableDigits n k = (k+1)*a ∧ phaseDigit n k = (10 - (m ^ (k + 1)) % 10) % 10 := by
    intro k hk
    rcases hP_ten k hk with ⟨q, hq_eq, hq_mod⟩
    have hv2 : padicValNat 2 (P n k) = (k + 1) * a := v2_P_odd_one_mod4 hn h4 k hk
    have hv5 : padicValNat 5 (P n k) = (k + 1) * a := by
      have hq5 : ¬ 5 ∣ q := by
        intro h5q
        have h0 : m ^ (k + 1) % 5 = 0 := by
          have := hq_mod.symm
          rw [Nat.ModEq] at this
          omega
        have : 5 ∣ m ^ (k + 1) := Nat.dvd_of_mod_eq_zero h0
        exact hm5 (Nat.dvd_iff_mod_eq_zero.mp (Nat.prime_five.dvd_of_dvd_pow this))
      rw [hq_eq, ten_pow ((k + 1) * a)]
      have hne1 : 2 ^ ((k + 1) * a) ≠ 0 := by positivity
      have hne2 : 5 ^ ((k + 1) * a) ≠ 0 := by positivity
      have hq0 : q ≠ 0 := fun h0 => hq5 (h0 ▸ dvd_zero 5)
      rw [mul_assoc, padicValNat.mul hne1 (mul_ne_zero hne2 hq0),
        padicValNat.mul hne2 hq0, padicValNat.pow,
        padicValNat.eq_zero_of_not_dvd (by decide : ¬ 5 ∣ 2), mul_zero, zero_add,
        padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hq5, add_zero]
    constructor
    · change min (padicValNat 2 (P n k)) (padicValNat 5 (P n k)) = _
      rw [hv2,hv5,min_self]
    · unfold phaseDigit
      change (10 - (P n k / 10 ^ min (padicValNat 2 (P n k)) (padicValNat 5 (P n k))) % 10) % 10 = _
      rw [hv2, hv5, min_self, hq_eq, Nat.mul_div_cancel_left q (by positivity)]
      rw [Nat.ModEq] at hq_mod
      rw [hq_mod]
  have s2 : ∀ k, 2≤k → speed n k=a := by
    intro k hk
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [speed, if_neg (by omega), (hph _ (by omega)).1, (hph _ (by omega)).1,
      show 2+t-1+1=2+t by omega, Nat.add_mul, one_mul]
    omega
  have s1 : speed n 1=2*a := by simpa [speed] using (hph 1 (by decide)).1
  refine ⟨2, ⟨⟨by decide, fun k hk => (s2 k hk).trans (s2 2 le_rfl).symm⟩, ?_⟩, ?_⟩
  · intro h hh
    have hp := hh.1
    by_contra! small
    have v := hh.2 2 (by omega)
    have h1 : h=1 := by omega
    rw [h1,s1,s2 2 le_rfl] at v
    omega
  · unfold Window
    rw [(hph 2 (by decide)).2,(hph 3 (by decide)).2,(hph 4 (by decide)).2,(hph 5 (by decide)).2]
    have all (z : Fin 10) (h2 : z.val % 2 = 1) (h5 : z.val % 5 ≠ 0) :
        compressDigits ((10-z.val^3%10)%10) ((10-z.val^4%10)%10)
          ((10-z.val^5%10)%10) ((10-z.val^6%10)%10) ∈ conjecturedSet :=
      (by decide : ∀ z : Fin 10, z.val%2=1 → z.val%5≠0 →
          compressDigits ((10-z.val^3%10)%10) ((10-z.val^4%10)%10)
            ((10-z.val^5%10)%10) ((10-z.val^6%10)%10) ∈ conjecturedSet) z h2 h5
    have p (i : ℕ) : m^i%10=(m%10)^i%10 := Nat.pow_mod _ _ _
    simpa only [←p] using all ⟨m%10,Nat.mod_lt _ (by decide)⟩ (by dsimp; omega) (by dsimp; omega)



lemma affine_eventual {x y a c : ℕ} (o : a < c ∨ a = c ∧ x < y) :
    ∃ K, x+K*a<y+K*c := by
  rcases o with h|⟨rfl,h⟩
  · refine ⟨x+1,?_⟩
    have := Nat.mul_le_mul_left (x+1) (show a+1≤c by omega)
    rw [Nat.mul_add, Nat.mul_one] at this
    omega
  · exact ⟨0,by simpa⟩

theorem odd_unit_phase {n : ℕ} (hn : 2≤n) (hodd : n%2=1) (h5 : n%5≠0) :
    ∃ b, FirstStable n b ∧ Window n b := by
  let c := padicValNat 5 (n ^ ord5 n - 1)
  have hc : 0<c := one_le_padicValNat_of_dvd (by
    have : 1<n^ord5 n := Nat.one_lt_pow (ord5_pos n).ne' (by omega)
    omega) (five_dvd_pow_ord5_sub_one hn h5)
  let a := if n%4=1 then padicValNat 2 (n-1) else padicValNat 2 (n+1)
  let x := if n%4=1 then 2*a else a+1
  let y := padicValNat 5 (P n 1)
  have ha : 2≤a := by
    dsimp [a]
    split
    · exact (padicValNat_dvd_iff_le (by omega : n-1≠0)).mp (by omega : 4 ∣ n-1)
    · exact (padicValNat_dvd_iff_le (by omega : n+1≠0)).mp (by omega : 4 ∣ n+1)
  have hax : a<x := by unfold x; split <;> omega
  have v2 (t : ℕ) : padicValNat 2 (P n (t+1)) = x+t*a := by
    by_cases hh : n%4=1
    · rw [v2_P_odd_one_mod4 hn hh (t+1) (by omega)]
      simp only [x,a,if_pos hh]
      ring
    · rw [v2_P_odd_three_mod4 hn (by omega) (t+1) (by omega)]
      simp only [x,a,if_neg hh]
      ring
  have v5 (t : ℕ) : padicValNat 5 (P n (t+1)) = y+t*c := by
    induction t with
    | zero => simp [y]
    | succ t ih =>
      rw [v5_P_step hn h5 ((ord5_dvd_four n).trans (four_dvd_P_of_odd hn hodd (by omega))), ih,
        Nat.succ_mul]
      dsimp [c]
      omega
  have values (t : ℕ) : stableDigits n (t+1)=min (x+t*a) (y+t*c) := by
    change min (padicValNat 2 (P n (t+1))) (padicValNat 5 (P n (t+1))) = _
    rw [v2,v5]
  by_cases eq : a=c ∧ x=y
  · have hc4 : n%4=1 := by
      by_contra h
      have h4 : n%4=3 := by omega
      have hxx : x=a+1 := if_neg h
      have yy : y=2*c ∨ y=c ∨ y=0 := by
        have h := v5_P_one_cases hn h5
        rcases (show n%5=1 ∨ n%5=4 ∨ n%5=2 ∨ n%5=3 by omega) with h1|h4'|h2|h3
        · exact Or.inl (h.1 h1)
        · exact Or.inr (Or.inl (h.2.1 h4' hodd))
        · exact Or.inr (Or.inr (h.2.2.2.1 (Or.inl h2) h4))
        · exact Or.inr (Or.inr (h.2.2.2.1 (Or.inr h3) h4))
      omega
    have hc5 : n%5=1 := by
      by_contra h
      have hxx : x=2*a := if_pos hc4
      have hh := v5_P_one_cases hn h5
      have hyy : y=c := by
        by_cases r : n%5=4
        · exact hh.2.1 r hodd
        · exact hh.2.2.1 (by omega) hc4
      omega
    apply balanced hn hc4 hc5
    simpa [a,c,ord5,hc4,hc5] using eq.1
  · by_cases o : a<c ∨ a=c ∧ x<y
    · obtain ⟨b, first, strict⟩ := affine_lane (by omega : 0<a) (by omega : a≤c)
        (affine_eventual o) (by omega : x=a → x<y) values
      refine ⟨b,first,case_all_five hn fun j _ => ?_⟩
      have hb := first.1.1
      let t := b+j-1
      have k : b+j=t+1 := by dsimp [t]; omega
      rw [k,v2,v5]
      exact strict t (by omega)
    · have o' : c<a ∨ c=a ∧ y<x := by omega
      have swap (t : ℕ) : stableDigits n (t+1)=min (y+t*c) (x+t*a) :=
        (values t).trans (min_comm _ _)
      obtain ⟨b, first, strict⟩ := affine_lane hc (by omega : c≤a) (affine_eventual o')
        (by omega : y=c → y<x) swap
      refine ⟨b,first,case_all_even hn h5 first.1.1 (fun _ => ?_) fun j _ => ?_⟩
      · refine ⟨(ord5_dvd_four n).trans (four_dvd_P_of_odd hn hodd (by decide)), ?_⟩
        have h := four_dvd_P_of_odd hn hodd (k:=1) (by decide)
        obtain ⟨q,hq⟩ := h
        have le : tet n 1 < tet n 2 := tet_lt_succ hn 1
        change tet n 2 - tet n 1 = 4*q at hq
        have ht : tet n 2=tet n 1+4*q := by omega
        have hw : n^4 %5=1 := by
          rcases (show n%5=1 ∨ n%5=2 ∨ n%5=3 ∨ n%5=4 by omega) with h|h|h|h <;>
            simp [Nat.pow_mod,h]
        change n^(tet n 1) %5=n^(tet n 2) %5
        rw [ht,pow_add,pow_mul,Nat.mul_mod, Nat.pow_mod (n^4), hw]
        simp
      · have hb := first.1.1
        let t := b+j-1
        have k : b+j=t+1 := by dsimp [t]; omega
        rw [k,v5,v2]
        exact strict t (by omega)


private theorem exists_first_of_tail {n d t : ℕ} (ht : 1 ≤ t)
    (h : ∀ k, t ≤ k → speed n k = d) : ∃ b, FirstStable n b := by
  classical
  have hex : ∃ b, StableFrom n b :=
    ⟨t, ht, fun k hk => (h k hk).trans (h t le_rfl).symm⟩
  exact ⟨Nat.find hex, Nat.find_spec hex, fun j hj => Nat.find_min' hex hj⟩

private lemma triple_lt_of_two_pow {n a : ℕ} (hn : 15 ≤ n) (hp : 2 ^ a ≤ n + 1) :
    3 * a < n := by
  by_cases ha : 4 ≤ a
  · have haux : ∀ j : ℕ, 4 ≤ j → 3 * j + 1 < 2 ^ j := by
      intro j h
      induction j, h using Nat.le_induction with
      | base => decide
      | succ j hj ih => rw [pow_succ]; omega
    have := haux a ha
    omega
  · omega

private lemma five_shapes {n : ℕ} (hn : 2 ≤ n) (ho : n % 2 = 1) :
    ∃ a e : ℕ, 0 < a ∧ 0 < e ∧ e ≤ a ∧ 2^a ≤ n+1 ∧
      ∀ k, 1 ≤ k → padicValNat 2 (P n k) = k*a+e := by
  by_cases h : n % 4 = 1
  · let a := padicValNat 2 (n-1)
    have ha : 1 ≤ a := one_le_padicValNat_of_dvd (by omega) (by omega)
    have hpow : 2^a ≤ n-1 := Nat.le_of_dvd (by omega) pow_padicValNat_dvd
    exact ⟨a,a,ha,ha,le_rfl,by omega,fun k hk => by
      rw [v2_P_odd_one_mod4 hn h k hk]; change (k+1)*a=k*a+a; ring⟩
  · have h3 : n % 4 = 3 := by omega
    let a := padicValNat 2 (n+1)
    have ha : 1 ≤ a := one_le_padicValNat_of_dvd (by omega) (by omega)
    exact ⟨a,1,ha,by decide,ha,Nat.le_of_dvd (by omega) pow_padicValNat_dvd,
      fun k hk => v2_P_odd_three_mod4 hn h3 k hk⟩

theorem multiple_five_window {n : ℕ} (hn : 2 ≤ n) (h10 : n % 10 ≠ 0) (h5 : n % 5 = 0) :
    ∃ b, FirstStable n b ∧ Window n b := by
  have hn5 : 5 ≤ n := by omega
  obtain ⟨a,e,ha,he,hea,hpow,hval⟩ := five_shapes hn (by omega)
  have hvn : 1 ≤ padicValNat 5 n :=
    one_le_padicValNat_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero h5)
  have hgt : ∀ k, 3 ≤ k → padicValNat 2 (P n k) < padicValNat 5 (P n k) := by
    intro k hk
    rw [hval k (by omega), v5_P_div5 hn h5 (by omega)]
    have hpow' : 2^a ≤ n^2-1 := by
      have : n+2 ≤ n^2 := by nlinarith
      omega
    have ht := tet_gt_lin_div5 hn5 hpow' k hk
    have hm := Nat.le_mul_of_pos_left (tet n (k-1)) hvn
    rw [Nat.add_mul, one_mul] at ht
    omega
  have hstab : ∀ k, 3 ≤ k → stableDigits n k = k*a+e := by
    intro k hk
    change min (padicValNat 2 (P n k)) (padicValNat 5 (P n k)) = _
    rw [min_eq_left (hgt k hk).le, hval k (by omega)]
  have hs : ∀ k, 4 ≤ k → speed n k = a := by
    intro k hk
    rw [speed, if_neg (by omega), hstab k (by omega), hstab (k-1) (by omega)]
    have h : k = (k-1)+1 := by omega
    conv_lhs => lhs; rw [h, Nat.add_mul, one_mul]
    omega
  obtain ⟨b,hb⟩ := exists_first_of_tail (by decide : 1 ≤ 4) hs
  have hb1 := hb.1.1
  have hspeed : ∀ k, b ≤ k → speed n k = a := by
    intro k hk
    exact (hb.1.2 _ hk).trans ((hb.1.2 (max b 4) (le_max_left ..)).symm.trans
      (hs _ (le_max_right ..)))
  have hb2 : 2 ≤ b := by
    by_contra hf
    have h1 := hspeed 1 (by omega)
    have h2 := hspeed 2 (by omega)
    have h3 := hspeed 3 (by omega)
    change stableDigits n 1 = a at h1
    change stableDigits n 2 - stableDigits n 1 = a at h2
    change stableDigits n 3 - stableDigits n 2 = a at h3
    rw [hstab 3 (by omega)] at h3
    omega
  refine ⟨b,hb,case_all_five hn (fun j _ => ?_)⟩
  by_cases h3 : 3 ≤ b+j
  · exact hgt _ h3
  · have hbv : b=2 := by omega
    have hj : j=0 := by omega
    subst b; subst j
    change padicValNat 2 (P n 2) < padicValNat 5 (P n 2)
    by_cases hn15 : 15 ≤ n
    · have hbound := triple_lt_of_two_pow hn15 hpow
      rw [hval 2 (by omega), v5_P_div5 hn h5 (by omega)]
      simp only [Nat.reduceSub, tet, pow_one]
      have hm := Nat.le_mul_of_pos_left n hvn
      omega
    · have hn' : n=5 := by omega
      subst n
      have h2 := hspeed 2 le_rfl
      have ha2 : a=2 := by
        have h31 := hval 3 (by omega)
        have h41 := hval 4 (by omega)
        rw [v2_P_odd_one_mod4 (by decide : 2 ≤ 5) (by decide) _ (by omega)] at h31 h41
        have hv : padicValNat 2 (5-1) = 2 := by
          apply padicValNat_eq_of_eq_mul_not_dvd (q:=1) <;> decide
        rw [hv] at h31 h41
        omega
      have hsmall (k : ℕ) (hk : k=1 ∨ k=2) : stableDigits 5 k = if k=1 then 1 else 5 := by
        change min (padicValNat 2 (P 5 k)) (padicValNat 5 (P 5 k)) = _
        rw [v2_P_odd_one_mod4 (by decide) (by decide) _ (by omega),
          v5_P_div5 (by decide) (by decide) (by omega)]
        have hv : padicValNat 2 (5-1) = 2 := by
          apply padicValNat_eq_of_eq_mul_not_dvd (q:=1) <;> decide
        rw [hv, padicValNat_self]
        rcases hk with rfl|rfl <;> decide
      simp [speed, hsmall 1 (Or.inl rfl), hsmall 2 (Or.inr rfl),ha2] at h2

private noncomputable def comparisonHeight (n : ℕ) : ℕ :=
  if n % 5 = 1 then padicValNat 5 (n - 1) + 2
  else if n % 5 = 2 ∨ n % 5 = 3 then padicValNat 5 (n ^ 2 + 1) + 2
  else if n % 5 = 4 then padicValNat 5 (n + 1) + 2
  else padicValNat 2 (n ^ 2 - 1) + 1

private lemma comparisonHeight_eq_v5_add_two {n : ℕ} (hn : 2 ≤ n) (h5 : n % 5 ≠ 0) :
    comparisonHeight n = padicValNat 5 (n ^ ord5 n - 1) + 2 := by
  unfold comparisonHeight ord5
  have hnsq : 4 ≤ n ^ 2 := by nlinarith
  have hn4 : 1 ≤ n ^ 4 := Nat.one_le_pow _ _ (by omega)
  have h : n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  rcases h with h | h | h | h
  · simp [h]
  · simp only [h, show ¬ (2 = 1) by omega, show ¬ (2 = 4) by omega, ↓reduceIte, true_or]
    have hfac : n ^ 4 - 1 = (n ^ 2 - 1) * (n ^ 2 + 1) := by
      zify [show 1 ≤ n ^ 2 by omega, hn4]; ring
    have hnd : ¬ 5 ∣ (n ^ 2 - 1) := by
      have : n ^ 2 % 5 = 4 := by simp [Nat.pow_mod, h]
      omega
    rw [hfac, padicValNat.mul (by omega) (by omega),
      padicValNat.eq_zero_of_not_dvd hnd, zero_add]
  · simp only [h, show ¬ (3 = 1) by omega, show ¬ (3 = 2) by omega, show ¬ (3 = 4) by omega,
      ↓reduceIte, or_true]
    have hfac : n ^ 4 - 1 = (n ^ 2 - 1) * (n ^ 2 + 1) := by
      zify [show 1 ≤ n ^ 2 by omega, hn4]; ring
    have hnd : ¬ 5 ∣ (n ^ 2 - 1) := by
      have : n ^ 2 % 5 = 4 := by simp [Nat.pow_mod, h]
      omega
    rw [hfac, padicValNat.mul (by omega) (by omega),
      padicValNat.eq_zero_of_not_dvd hnd, zero_add]
  · simp only [h, show ¬ (4 = 1) by omega, show ¬ (4 = 2) by omega, show ¬ (4 = 3) by omega,
      or_self, ↓reduceIte]
    have hfac : n ^ 2 - 1 = (n - 1) * (n + 1) := by
      zify [show 1 ≤ n by omega, show 1 ≤ n ^ 2 by omega]; ring
    have hnd : ¬ 5 ∣ (n - 1) := by omega
    rw [hfac, padicValNat.mul (by omega) (by omega),
      padicValNat.eq_zero_of_not_dvd hnd, zero_add]


private lemma even_five_order_bound {n : ℕ} (hn : 2 ≤ n) (h5 : n % 5 ≠ 0) :
    5 ^ padicValNat 5 (n ^ ord5 n - 1) ≤ n ^ 2 + 1 := by
  let c := padicValNat 5 (n ^ ord5 n - 1)
  change 5^c ≤ n^2+1
  have hb_eq := comparisonHeight_eq_v5_add_two hn h5
  have h : n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  have h1 : comparisonHeight n = c + 2 := hb_eq
  unfold comparisonHeight at h1
  have hnsq_ge : n ≤ n ^ 2 := by nlinarith
  rcases h with h | h | h | h
  · simp only [h, ↓reduceIte] at h1
    have hc_eq : c = padicValNat 5 (n - 1) := by omega
    have : 5 ^ c ≤ n - 1 := by rw [hc_eq]; exact Nat.le_of_dvd (by omega) pow_padicValNat_dvd
    omega
  · simp only [h, show ¬ (2 = 1) by omega, true_or, ↓reduceIte] at h1
    have hc_eq : c = padicValNat 5 (n ^ 2 + 1) := by omega
    rw [hc_eq]; exact Nat.le_of_dvd (by omega) pow_padicValNat_dvd
  · simp only [h, show ¬ (3 = 1) by omega, or_true, ↓reduceIte] at h1
    have hc_eq : c = padicValNat 5 (n ^ 2 + 1) := by omega
    rw [hc_eq]; exact Nat.le_of_dvd (by omega) pow_padicValNat_dvd
  · simp only [h, show ¬ (4 = 1) by omega, show ¬ (4 = 2) by omega,
      show ¬ (4 = 3) by omega, or_self, ↓reduceIte] at h1
    have hc_eq : c = padicValNat 5 (n + 1) := by omega
    have : 5 ^ c ≤ n + 1 := by rw [hc_eq]; exact Nat.le_of_dvd (by omega) pow_padicValNat_dvd
    omega

private lemma even_five_le {n : ℕ} (hn : 2 ≤ n) (h5 : n % 5 ≠ 0) (heven : n % 2 = 0) :
    ∀ k : ℕ, 2 ≤ k → padicValNat 5 (P n k) ≤ (k+1)*padicValNat 5 (n^ord5 n-1) := by
  let c := padicValNat 5 (n ^ ord5 n - 1)
  intro k hk'
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk1 : k = 1
    · subst hk1
      by_cases hm1 : n % 5 = 1
      · have he1 : ord5 n = 1 := by simp [ord5, hm1]
        rw [v5_P_step hn h5 (by rw [he1]; exact one_dvd _),
          (v5_P_one_cases hn h5).1 hm1]
        change c + 2 * c ≤ 3 * c
        omega
      · have hv1 : padicValNat 5 (P n 1) = 0 := (v5_P_one_cases hn h5).2.2.2.2 heven hm1
        by_cases hd1 : ord5 n ∣ P n 1
        · rw [v5_P_step hn h5 hd1, hv1]
          change c + 0 ≤ 3 * c
          omega
        · have hP2_0 : padicValNat 5 (P n 2) = 0 := by
            rw [P_succ_eq hn 1]
            have htet_nd : ¬ 5 ∣ tet n 2 := by
              simp only [tet]
              exact fun hd => h5 (Nat.dvd_iff_mod_eq_zero.mp (Nat.prime_five.dvd_of_dvd_pow hd))
            have hpow_ne : n ^ P n 1 - 1 ≠ 0 := by
              have : 1 < n ^ P n 1 := Nat.one_lt_pow (P_pos hn 1).ne' (by omega)
              omega
            rw [padicValNat.mul (tet_pos hn 2).ne' hpow_ne,
              padicValNat.eq_zero_of_not_dvd htet_nd, zero_add]
            apply padicValNat.eq_zero_of_not_dvd
            have h1le : 1 ≤ n ^ P n 1 := Nat.one_le_pow _ _ (by omega)
            have h2P1 : 2 ∣ P n 1 := two_dvd_P hn (le_refl 1)
            have hne4 : n % 5 ≠ 4 := by
              intro h4; apply hd1; simp only [ord5, h4, show ¬ (4 = 1) by omega, ↓reduceIte]
              exact h2P1
            have hm23 : n % 5 = 2 ∨ n % 5 = 3 := by omega
            have he4 : ord5 n = 4 := by rcases hm23 with h | h <;> simp [ord5, h]
            rw [he4] at hd1
            have hmod4 : P n 1 % 4 = 2 := by omega
            have hpow_mod : n ^ P n 1 % 5 = 4 := by
              have hdiv : P n 1 = 4 * (P n 1 / 4) + 2 := by omega
              rw [hdiv, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
              rcases hm23 with h | h <;> simp [Nat.pow_mod, h]
            omega
          rw [hP2_0]; omega
    · rw [v5_P_step hn h5 ((ord5_dvd_four n).trans (four_dvd_P hn (by omega)))]
      have := ih (by omega)
      change padicValNat 5 (P n k) ≤ (k+1)*c at this
      change c + padicValNat 5 (P n k) ≤ (k + 1 + 1) * c
      nlinarith

private lemma two_base_five :
    ∀ k : ℕ, 3 ≤ k → padicValNat 5 (P 2 k) = k - 2 := by
  let c := padicValNat 5 (2 ^ ord5 2 - 1)
  have hc1 : c = 1 := by
    have : ord5 2 = 4 := by decide
    simp [c, this]
    apply padicValNat_eq_of_eq_mul_not_dvd (q := 3) <;> decide
  intro k hk'
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk2 : k = 2
    · subst hk2
      have hP3 : P 2 3 = 65520 := by decide
      rw [hP3]
      apply padicValNat_eq_of_eq_mul_not_dvd (q := 13104) <;> decide
    · rw [v5_P_step (by omega) (by omega)
        ((ord5_dvd_four 2).trans (four_dvd_P (by omega) (by omega)))]
      rw [show padicValNat 5 (2 ^ ord5 2 - 1) = c from rfl, hc1, ih (by omega)]
      omega

private lemma three_times_order_lt {n c : ℕ} (hn : 8 ≤ n) (hp : 5^c ≤ n^2+1) : 3*c<n := by
  by_cases hc : 3 ≤ c
  · have haux : ∀ j : ℕ, 3 ≤ j → (3*j)^2+1 < 5^j := by
      intro j h
      induction j, h using Nat.le_induction with
      | base => decide
      | succ j hj ih => rw [pow_succ 5 j]; nlinarith [Nat.zero_le (j*j)]
    have h := haux c hc
    by_contra h'
    have hm := Nat.pow_le_pow_left (show n≤3*c by omega) 2
    omega
  · omega

private lemma even_strict {n : ℕ} (hn : 2 ≤ n) (h5 : n%5 ≠ 0) (he : n%2=0) :
    ∀ k : ℕ, 2 ≤ k → padicValNat 5 (P n k) < padicValNat 2 (P n k) := by
  intro k hk
  rw [v2_P_even hn he (by omega)]
  have hvn : 1 ≤ padicValNat 2 n := one_le_padicValNat_of_dvd (by omega) (by omega)
  have hm := Nat.le_mul_of_pos_left (tet n (k-1)) hvn
  by_cases hh : n=2
  · subst n
    by_cases hk2 : k=2
    · subst k
      have hp : P 2 2 = 12 := by decide
      rw [hp, padicValNat.eq_zero_of_not_dvd (by decide : ¬ 5 ∣ 12)]
      exact lt_of_lt_of_le (tet_pos (by decide) _) hm
    · rw [two_base_five k (by omega)]
      exact lt_of_lt_of_le (tet_gt_lin_two k (by omega)) hm
  · let c := padicValNat 5 (n^ord5 n-1)
    have hp := even_five_order_bound hn h5
    have hv := even_five_le hn h5 he k hk
    by_cases hk3 : 3 ≤ k
    · exact lt_of_le_of_lt hv (lt_of_lt_of_le (tet_gt_lin_even (by omega) hp k hk3) hm)
    · have hk2 : k=2 := by omega
      subst k
      have hc : 3*c<n := by
        by_cases hn8 : 8 ≤ n
        · exact three_times_order_lt hn8 hp
        · have hn46 : n=4 ∨ n=6 := by omega
          rcases hn46 with rfl|rfl
          · have hc' : c ≤ 1 := by
              by_contra h'
              have hl := Nat.pow_le_pow_right (by decide : 0<5) (show 2≤c by omega)
              change 5^c ≤ 4^2+1 at hp
              omega
            omega
          · have hc' : c=1 := by
              change padicValNat 5 (6 ^ ord5 6 - 1) = 1
              have ho : ord5 6 = 1 := by decide
              rw [ho]
              change padicValNat 5 5=1
              exact padicValNat_self
            omega
      change padicValNat 5 (P n 2) ≤ 3*c at hv
      simp only [Nat.reduceSub, tet, pow_one] at hm ⊢
      omega

theorem even_base_window {n : ℕ} (hn : 2 ≤ n) (h10 : n % 10 ≠ 0) (he : n % 2=0) :
    ∃ b, FirstStable n b ∧ Window n b := by
  have h5 : n%5 ≠ 0 := by omega
  let c := padicValNat 5 (n^ord5 n-1)
  have hc : 1 ≤ c := one_le_padicValNat_of_dvd (by
    have := Nat.one_lt_pow (ord5_pos n).ne' (show 1<n by omega); omega)
    (five_dvd_pow_ord5_sub_one hn h5)
  have hmin : ∀ k, 2≤k → stableDigits n k = padicValNat 5 (P n k) := by
    intro k hk
    exact min_eq_right (even_strict hn h5 he k hk).le
  have hs : ∀ k, 3≤k → speed n k=c := by
    intro k hk
    rw [speed, if_neg (by omega), hmin k (by omega), hmin (k-1) (by omega)]
    have hv := v5_P_step hn h5 ((ord5_dvd_four n).trans (four_dvd_P hn (show 2≤k-1 by omega)))
    rw [show k-1+1=k by omega] at hv
    change padicValNat 5 (P n k)=c+_ at hv
    omega
  classical
  have hex : ∃ b, StableFrom n b := ⟨3,by decide,fun k hk => (hs k hk).trans (hs 3 le_rfl).symm⟩
  let b := Nat.find hex
  have hb : FirstStable n b := ⟨Nat.find_spec hex, fun j hj => Nat.find_min' hex hj⟩
  have hb1 := hb.1.1
  have hne : b≠1 := by
    intro hb'
    have h1 : speed n 1=c := by
      have h := hb.1.2 3 (by omega)
      rw [hb', hs 3 le_rfl] at h
      exact h.symm
    have h2 : speed n 2=c := by
      have h := hb.1.2 2 (by omega)
      simpa only [hb',h1] using h
    have hs1 : stableDigits n 1=c := by simpa only [speed,if_true] using h1
    by_cases hr : n % 5=1
    · have hd : ord5 n = 1 := by simp [ord5,hr]
      have v1 := (v5_P_one_cases hn h5).1 hr
      have v2 := v5_P_step hn h5 (k:=1) (by rw [hd]; exact one_dvd _)
      change padicValNat 5 (P n 1)=2*c at v1
      change padicValNat 5 (P n 2)=c+padicValNat 5 (P n 1) at v2
      have ss2 := hmin 2 le_rfl
      change stableDigits n 2 - stableDigits n 1 = c at h2
      omega
    · have h0 := (v5_P_one_cases hn h5).2.2.2.2 he hr
      change min (padicValNat 2 (P n 1)) (padicValNat 5 (P n 1))=c at hs1
      rw [h0, Nat.min_zero] at hs1
      omega
  exact ⟨b,hb,case_all_even hn h5 hb1 (fun h => (hne h).elim)
    (fun j _ => even_strict hn h5 he _ (by omega))⟩

end A376842Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a376842.main := by
  intro n hn h10
  by_cases h5 : n % 5 = 0
  · exact A376842Proof.multiple_five_window hn h10 h5
  by_cases even : n % 2 = 0
  · exact A376842Proof.even_base_window hn h10 even
  exact A376842Proof.odd_unit_phase hn (by omega) h5
