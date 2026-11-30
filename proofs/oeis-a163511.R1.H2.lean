import OMAReductions.R_oeis_a163511_R1
import Mathlib

/-!
OEIS A365801 and A365802 describe Karttunen's binary language for the cube and
fifth-power cases of the A163511 walk. The proof below establishes the language
for every exponent and checks the prime-field obstructions by repeated squaring.
-/

namespace BitPowers

/-- The binary indices of kth powers in Karttunen's prime walk. -/
inductive Shape (k : ℕ) : ℕ → Prop
  | base : Shape k (2 ^ (k - 1))
  | odd {t : ℕ} : Shape k t → Shape k (2 * t + 1)
  | shift {t : ℕ} : Shape k t → Shape k (2 ^ k * t)

end BitPowers

namespace BitPowers

/-- The exponent records how many of the odd transitions have occurred. -/
theorem shape_residue {k n : ℕ} (hk : 1 < k) (h : Shape k n) :
    ∃ j : ℕ, ∀ q : ℕ, 2^k ≡ 1 [MOD q] → n+1 ≡ 3*2^j [MOD q] := by
  induction h with
  | base =>
    refine ⟨k-1, fun q hq => ?_⟩
    have e : 2^(k-1)*2 = 2^k := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
    calc
      2^(k-1)+1 ≡ 2^(k-1)+2^k [MOD q] := hq.symm.add_left _
      _ = 3*2^(k-1) := by rw [← e]; ring
  | @odd t h ih =>
    obtain ⟨j,hj⟩ := ih
    refine ⟨j+1, fun q hq => ?_⟩
    convert (hj q hq).mul_left 2 using 1 <;> ring
  | @shift t h ih =>
    obtain ⟨j,hj⟩ := ih
    refine ⟨j, fun q hq => ?_⟩
    have e := (hq.mul_right t).add_right 1
    simpa using e.trans (by simpa using hj q hq)

theorem reduce_exponent {k j q : ℕ} (hq : 2^k ≡ 1 [MOD q]) :
    2^j ≡ 2^(j%k) [MOD q] := by
  have e := hq.pow (j/k)
  calc
    2^j = 2^(j%k) * (2^k)^(j/k) := by
      rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    _ ≡ 2^(j%k) * 1^(j/k) [MOD q] := e.mul_left _
    _ = _ := by simp

/-- Repeated squaring. Each recursive call halves the exponent. -/
def powResidue (q b e : ℕ) : ℕ :=
  if h : e = 0 then 1 % q else
    let v := powResidue q b (e/2)
    if e%2 = 0 then (v*v)%q else (v*v*b)%q
termination_by e
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

theorem powResidue_spec (q b e : ℕ) : powResidue q b e = b^e % q := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    rw [powResidue]
    split_ifs with hz h2
    · simp [hz]
    · rw [ih _ (Nat.div_lt_self (Nat.pos_of_ne_zero hz) (by decide))]
      rw [← Nat.mul_mod, ← pow_add]
      congr 2
      omega
    · rw [ih _ (Nat.div_lt_self (Nat.pos_of_ne_zero hz) (by decide))]
      rw [show b^(e/2)%q * (b^(e/2)%q) * b % q =
          (b^(e/2)*b^(e/2)*b)%q by simp [Nat.mul_mod]]
      rw [← pow_add, ← pow_succ]
      congr 2
      omega

/-- q rejects this residue if it violates the prime-field power test. -/
def rejects (k j q : ℕ) : Bool :=
  let v := (3*2^j-1)%q
  v != 0 && powResidue q v ((q-1)/k) != 1

theorem excludes_power {k : ℕ} (hk : 1 < k) (qs : List ℕ)
    (valid : ∀ q ∈ qs, q.Prime ∧ k ∣ q-1 ∧ 2^k ≡ 1 [MOD q])
    (cover : (List.range k).all (fun j => qs.any (rejects k j)) = true)
    (b : ℕ) : ¬ Shape k (b^k) := by
  intro h
  obtain ⟨j,hj⟩ := shape_residue hk h
  let t := j%k
  have ht : t < k := Nat.mod_lt _ (by omega)
  obtain ⟨q,hmem,he⟩ := List.any_eq_true.mp (List.all_eq_true.mp cover t (List.mem_range.mpr ht))
  obtain ⟨hq,hd,hpow⟩ := valid q hmem
  have hs : b^k+1 ≡ 3*2^t [MOD q] :=
    (hj q hpow).trans ((reduce_exponent (j:=j) hpow).mul_left 3)
  have hv : b^k ≡ 3*2^t-1 [MOD q] := by
    apply Nat.ModEq.add_right_cancel' 1
    have hp : 0 < 2^t := by positivity
    rw [Nat.sub_add_cancel (by omega : 1 ≤ 3*2^t)]
    exact hs
  simp only [rejects, Bool.and_eq_true, bne_iff_ne] at he
  have hb : ¬ q ∣ b := by
    intro hdvd
    have hdiv : q ∣ b^k := hdvd.pow (by omega)
    exact he.1 (hv.symm.trans (Nat.modEq_zero_iff_dvd.mpr hdiv))
  have fermat := Nat.ModEq.pow_totient ((hq.coprime_iff_not_dvd.mpr hb).symm)
  rw [Nat.totient_prime hq] at fermat
  apply he.2
  rw [powResidue_spec]
  have hr : (b^k)^((q-1)/k) = b^(q-1) := by rw [← pow_mul, Nat.mul_div_cancel' hd]
  calc
    ((3*2^t-1)%q)^((q-1)/k)%q = (3*2^t-1)^((q-1)/k)%q := (Nat.pow_mod _ _ _).symm
    _ = (b^k)^((q-1)/k)%q := hv.symm.pow _
    _ = b^(q-1)%q := by rw [hr]
    _ = 1%q := fermat
    _ = 1 := Nat.mod_eq_of_lt hq.one_lt

end BitPowers

namespace BitPowers

set_option maxRecDepth 200000 in
theorem noPower2 (b : ℕ) : ¬ Shape 2 (b^2) := by
  apply excludes_power (by decide) [3]
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst q
    all_goals exact ⟨by norm_num, by decide +kernel, by decide +kernel⟩
  · decide +kernel

set_option maxRecDepth 200000 in
theorem noPower3 (b : ℕ) : ¬ Shape 3 (b^3) := by
  apply excludes_power (by decide) [7]
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst q
    all_goals exact ⟨by norm_num, by decide +kernel, by decide +kernel⟩
  · decide +kernel

set_option maxRecDepth 200000 in
theorem noPower7 (b : ℕ) : ¬ Shape 7 (b^7) := by
  apply excludes_power (by decide) [127]
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst q
    all_goals exact ⟨by norm_num, by decide +kernel, by decide +kernel⟩
  · decide +kernel

set_option maxRecDepth 200000 in
theorem noPower11 (b : ℕ) : ¬ Shape 11 (b^11) := by
  apply excludes_power (by decide) [23, 89]
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    all_goals exact ⟨by norm_num, by decide +kernel, by decide +kernel⟩
  · decide +kernel

set_option maxRecDepth 200000 in
theorem noPower19 (b : ℕ) : ¬ Shape 19 (b^19) := by
  apply excludes_power (by decide) [524287]
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst q
    all_goals exact ⟨by norm_num, by decide +kernel, by decide +kernel⟩
  · decide +kernel

set_option maxRecDepth 200000 in
theorem noPower23 (b : ℕ) : ¬ Shape 23 (b^23) := by
  apply excludes_power (by decide) [47, 178481]
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    all_goals exact ⟨by norm_num, by decide +kernel, by decide +kernel⟩
  · decide +kernel

set_option maxRecDepth 200000 in
theorem noPower29 (b : ℕ) : ¬ Shape 29 (b^29) := by
  apply excludes_power (by decide) [233, 1103, 2089]
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals exact ⟨by norm_num, by decide +kernel, by decide +kernel⟩
  · decide +kernel

set_option maxRecDepth 200000 in
theorem noPower37 (b : ℕ) : ¬ Shape 37 (b^37) := by
  apply excludes_power (by decide) [223, 616318177]
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    all_goals exact ⟨by norm_num, by decide +kernel, by decide +kernel⟩
  · decide +kernel

set_option maxRecDepth 200000 in
theorem noPower41 (b : ℕ) : ¬ Shape 41 (b^41) := by
  apply excludes_power (by decide) [13367, 164511353]
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    all_goals exact ⟨by norm_num, by decide +kernel, by decide +kernel⟩
  · decide +kernel

set_option maxRecDepth 200000 in
theorem noPower43 (b : ℕ) : ¬ Shape 43 (b^43) := by
  apply excludes_power (by decide) [431, 9719]
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    all_goals exact ⟨by norm_num, by decide +kernel, by decide +kernel⟩
  · decide +kernel

set_option maxRecDepth 200000 in
theorem noPower47 (b : ℕ) : ¬ Shape 47 (b^47) := by
  apply excludes_power (by decide) [2351]
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst q
    all_goals exact ⟨by norm_num, by decide +kernel, by decide +kernel⟩
  · decide +kernel

set_option maxRecDepth 200000 in
theorem noPower53 (b : ℕ) : ¬ Shape 53 (b^53) := by
  apply excludes_power (by decide) [6361]
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst q
    all_goals exact ⟨by norm_num, by decide +kernel, by decide +kernel⟩
  · decide +kernel

set_option maxRecDepth 200000 in
theorem noPower73 (b : ℕ) : ¬ Shape 73 (b^73) := by
  apply excludes_power (by decide) [439]
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst q
    all_goals exact ⟨by norm_num, by decide +kernel, by decide +kernel⟩
  · decide +kernel

set_option maxRecDepth 200000 in
theorem noPower113 (b : ℕ) : ¬ Shape 113 (b^113) := by
  apply excludes_power (by decide) [3391, 23279]
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    all_goals exact ⟨by norm_num, by decide +kernel, by decide +kernel⟩
  · decide +kernel

set_option maxRecDepth 200000 in
theorem noPower151 (b : ℕ) : ¬ Shape 151 (b^151) := by
  apply excludes_power (by decide) [18121, 55871]
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    all_goals exact ⟨by norm_num, by decide +kernel, by decide +kernel⟩
  · decide +kernel

set_option maxRecDepth 200000 in
theorem noPower163 (b : ℕ) : ¬ Shape 163 (b^163) := by
  apply excludes_power (by decide) [150287]
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst q
    all_goals exact ⟨by norm_num, by decide +kernel, by decide +kernel⟩
  · decide +kernel

set_option maxRecDepth 200000 in
theorem noPower173 (b : ℕ) : ¬ Shape 173 (b^173) := by
  apply excludes_power (by decide) [730753, 1505447]
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    all_goals exact ⟨by norm_num, by decide +kernel, by decide +kernel⟩
  · decide +kernel

set_option maxRecDepth 200000 in
theorem noPower179 (b : ℕ) : ¬ Shape 179 (b^179) := by
  apply excludes_power (by decide) [359, 1433]
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    all_goals exact ⟨by norm_num, by decide +kernel, by decide +kernel⟩
  · decide +kernel

set_option maxRecDepth 200000 in
theorem noPower181 (b : ℕ) : ¬ Shape 181 (b^181) := by
  apply excludes_power (by decide) [43441]
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst q
    all_goals exact ⟨by norm_num, by decide +kernel, by decide +kernel⟩
  · decide +kernel

def certifiedExponents : List ℕ := [2, 3, 7, 11, 19, 23, 29, 37, 41, 43, 47, 53, 73, 113, 151, 163, 173, 179, 181]

theorem noPower_of_mem {k : ℕ} (h : k ∈ certifiedExponents) (b : ℕ) : ¬ Shape k (b^k) := by
  simp only [certifiedExponents, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact noPower2 b
  · exact noPower3 b
  · exact noPower7 b
  · exact noPower11 b
  · exact noPower19 b
  · exact noPower23 b
  · exact noPower29 b
  · exact noPower37 b
  · exact noPower41 b
  · exact noPower43 b
  · exact noPower47 b
  · exact noPower53 b
  · exact noPower73 b
  · exact noPower113 b
  · exact noPower151 b
  · exact noPower163 b
  · exact noPower173 b
  · exact noPower179 b
  · exact noPower181 b

end BitPowers


namespace BitPowers

open OMA.S_oeis_a163511

/-- Bertrand's postulate verifies that the finite list search always finds a larger prime. -/
private theorem nextP_spec {p : ℕ} (hp : p.Prime) : p < nextP p ∧ (nextP p).Prime := by
  obtain ⟨q, hq, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul p hp.ne_zero
  unfold nextP
  cases he : (List.range (2 * p + 2)).find? (fun z => decide (p < z ∧ Nat.Prime z)) with
  | none =>
    have hm : q ∈ List.range (2 * p + 2) := List.mem_range.mpr (by omega)
    have := (List.find?_eq_none.mp he) q hm
    simp [hlt, hq] at this
  | some z => simpa using List.find?_some he

/-- Prime product computed on the remaining low-first binary digits; the omitted leading 1
contributes the terminal prime. -/
private def value (p : ℕ) : List ℕ → ℕ
  | [] => p
  | b :: bs => if b = 0 then p * value p bs else value (nextP p) bs

private theorem fold_value (bits : List ℕ) (p t : ℕ) :
    let s := bits.foldl step (p, t)
    s.2 * s.1 = t * value p bits := by
  induction bits generalizing p t with
  | nil => rfl
  | cons b bs ih =>
    by_cases hb : b = 0
    · subst b
      simpa only [List.foldl_cons, step, reduceCtorEq, if_true, value, mul_assoc] using ih p (t*p)
    · simpa only [List.foldl_cons, step, if_neg hb, value] using ih (nextP p) t

private theorem value_good (bits : List ℕ) {p : ℕ} (hp : p.Prime) :
    value p bits ≠ 0 ∧ ∀ q : ℕ, q.Prime → q < p → ¬ q ∣ value p bits := by
  induction bits generalizing p with
  | nil =>
    exact ⟨hp.ne_zero, fun q hq hlt hd =>
      hlt.ne ((Nat.prime_dvd_prime_iff_eq hq hp).mp hd)⟩
  | cons b bs ih =>
    by_cases hb : b = 0
    · rw [value, if_pos hb]
      obtain ⟨hn, hfree⟩ := ih hp
      refine ⟨mul_ne_zero hp.ne_zero hn, ?_⟩
      intro q hq hlt hd
      rcases hq.dvd_mul.mp hd with hd | hd
      · exact hlt.ne ((Nat.prime_dvd_prime_iff_eq hq hp).mp hd)
      · exact hfree q hq hlt hd
    · rw [value, if_neg hb]
      obtain ⟨hlt, hprime⟩ := nextP_spec hp
      obtain ⟨hn, hfree⟩ := ih hprime
      exact ⟨hn, fun q hq hqp => hfree q hq (hqp.trans hlt)⟩

private theorem multishift {k t : ℕ} (h : Shape k t) (m : ℕ) : Shape k (2^(k*m)*t) := by
  induction m with
  | zero => simpa
  | succ m ih =>
    simpa only [Nat.mul_succ, pow_add, mul_assoc, mul_left_comm, mul_comm] using Shape.shift ih

/-- With r zeros already read at the current prime, divisibility of each remaining prime
multiplicity forces the index to belong to the binary language. -/
private theorem parse {k : ℕ} (hk : 1 < k) (bits : List ℕ) (binary : ∀ b ∈ bits, b < 2)
    {p : ℕ} (hp : p.Prime) (r : ℕ)
    (hpow : ∀ q : ℕ, p ≤ q → k ∣ (p^r * value p bits).factorization q) :
    Shape k (2^r * Nat.ofDigits 2 (bits ++ [1])) := by
  induction bits generalizing p r with
  | nil =>
    have hd := hpow p (le_refl _)
    change k ∣ (p^r*p).factorization p at hd
    rw [← pow_succ, hp.factorization_pow, Finsupp.single_eq_same] at hd
    obtain ⟨m, hm⟩ := hd
    cases m with
    | zero => omega
    | succ m =>
      have hr : r = k * m + (k-1) := by rw [Nat.mul_succ] at hm; omega
      simpa only [List.nil_append, Nat.ofDigits_singleton, mul_one, hr, pow_add] using
        multishift (Shape.base (k := k)) m
  | cons b bs ih =>
    have hb := binary b (List.mem_cons_self ..)
    have hbits : ∀ z ∈ bs, z < 2 := fun z hz => binary z (List.mem_cons_of_mem _ hz)
    by_cases hz : b = 0
    · subst b
      have htail : ∀ q : ℕ, p ≤ q → k ∣ (p^(r+1)*value p bs).factorization q := by
        intro q hq
        simpa only [value, if_true, pow_succ, mul_assoc] using hpow q hq
      simpa only [List.cons_append, Nat.ofDigits_cons, zero_add, pow_succ, mul_assoc] using
        ih hbits hp (r+1) htail
    · have hb1 : b = 1 := by omega
      subst b
      obtain ⟨hlt, hprime⟩ := nextP_spec hp
      obtain ⟨hn, hfree⟩ := value_good bs hprime
      have hmult (q : ℕ) (hq : p ≤ q) :
          k ∣ (Finsupp.single p r : ℕ →₀ ℕ) q + (value (nextP p) bs).factorization q := by
        simpa only [value, if_neg (by decide : (1:ℕ) ≠ 0),
          Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hn, hp.factorization_pow,
          Finsupp.add_apply] using hpow q hq
      have hfactor := Nat.factorization_eq_zero_of_not_dvd (hfree p hp hlt)
      have hd : k ∣ r := by simpa only [Finsupp.single_eq_same, hfactor, add_zero] using hmult p le_rfl
      have htail : ∀ q : ℕ, nextP p ≤ q →
          k ∣ ((nextP p)^0 * value (nextP p) bs).factorization q := by
        intro q hq
        have hpq : p ≠ q := (hlt.trans_le hq).ne
        simpa only [pow_zero, one_mul, Finsupp.single_eq_of_ne hpq.symm, zero_add] using
          hmult q (hlt.le.trans hq)
      have hnext : Shape k (Nat.ofDigits 2 (bs ++ [1])) := by
        simpa only [pow_zero, one_mul] using ih hbits hprime 0 htail
      obtain ⟨m, rfl⟩ := hd
      simpa only [List.cons_append, Nat.ofDigits_cons, add_comm] using
        multishift (Shape.odd hnext) m

/-- If the A163511 prime walk returns a kth power at a positive index n, then n arises
from the base 2^(k−1) by repeatedly appending a single 1 or a block of k zeros.
The descriptions for particular k were given by Antti Karttunen in OEIS A365801 and A365802. -/
theorem shape_of_power {n k x : ℕ} (hn : 0 < n) (hk : 1 < k) (h : a n = x ^ k) :
    Shape k n := by
  let bits := (Nat.digits 2 n).dropLast
  have hb : ∀ b ∈ bits, b < 2 := fun b hbit =>
    Nat.digits_lt_base (by decide) (List.dropLast_subset _ hbit)
  have hne : Nat.digits 2 n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hn.ne'
  have hlast : (Nat.digits 2 n).getLast hne = 1 := by
    have hlt := Nat.digits_lt_base (by decide : 1 < 2) (List.getLast_mem hne)
    have hnz := Nat.getLast_digit_ne_zero 2 hn.ne'
    omega
  have hreconstruct : bits ++ [1] = Nat.digits 2 n := by
    change (Nat.digits 2 n).dropLast ++ [1] = Nat.digits 2 n
    rw [← hlast]
    exact List.dropLast_concat_getLast hne
  have hx : value 2 bits = x^k := by
    simpa only [a, if_neg hn.ne', fold_value, one_mul, bits] using h
  have hval (q : ℕ) (_hq : 2 ≤ q) : k ∣ ((2:ℕ)^0 * value 2 bits).factorization q := by
    simp only [pow_zero, one_mul, hx, Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul]
    exact dvd_mul_right k _
  simpa only [pow_zero, one_mul, hreconstruct, Nat.ofDigits_digits] using
    parse hk bits hb Nat.prime_two 0 hval

private theorem value_zeros (r p : ℕ) (bs : List ℕ) :
    value p (List.replicate r 0 ++ bs) = p^r * value p bs := by
  induction r with
  | zero => simp
  | succ r ih => simp only [List.replicate_succ, List.cons_append, value, if_true, ih,
      pow_succ', mul_assoc]

private theorem power_representation {n k : ℕ} (hk : 1 < k) (h : Shape k n) :
    0 < n ∧ ∀ p : ℕ, ∃ x : ℕ, value p (Nat.digits 2 n).dropLast = x^k := by
  induction h with
  | base =>
    refine ⟨by positivity, fun p => ⟨p, ?_⟩⟩
    have hb : Nat.digits 2 (2 ^ (k-1)) = List.replicate (k-1) 0 ++ [1] := by
      simpa only [mul_one, Nat.digits_of_lt 2 1 (by decide) (by decide)] using
        (Nat.digits_base_pow_mul (m := 1) (k := k-1) (by decide : 1 < 2) (by decide))
    have hpred : k-1+1 = k := by omega
    rw [hb, List.dropLast_append_cons]
    change value p (List.replicate (k-1) 0 ++ []) = p^k
    rw [value_zeros]
    change p^(k-1)*p = p^k
    rw [← pow_succ, hpred]
  | @odd t _ ih =>
    obtain ⟨ht, hpower⟩ := ih
    refine ⟨by omega, fun p => ?_⟩
    obtain ⟨x, hx⟩ := hpower (nextP p)
    refine ⟨x, ?_⟩
    have hb : Nat.digits 2 (2*t+1) = 1 :: Nat.digits 2 t := by
      rw [Nat.digits_eq_cons_digits_div (by decide) (by omega)]
      rw [show (2*t+1)%2=1 by omega, show (2*t+1)/2=t by omega]
    rw [hb, List.dropLast_cons_of_ne_nil (Nat.digits_ne_nil_iff_ne_zero.mpr ht.ne')]
    exact hx
  | @shift t _ ih =>
    obtain ⟨ht, hpower⟩ := ih
    refine ⟨by positivity, fun p => ?_⟩
    obtain ⟨x, hx⟩ := hpower p
    refine ⟨p*x, ?_⟩
    rw [Nat.digits_base_pow_mul (by decide) ht,
      List.dropLast_append_of_ne_nil (Nat.digits_ne_nil_iff_ne_zero.mpr ht.ne'),
      value_zeros, hx, mul_pow]

/-- The grammar characterizes all positive positions at which the walk returns a kth power. -/
theorem shape_iff_power {n k : ℕ} (hn : 0 < n) (hk : 1 < k) :
    Shape k n ↔ ∃ x : ℕ, a n = x^k := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := (power_representation hk h).2 2
    exact ⟨x, by simpa only [a, if_neg hn.ne', fold_value, one_mul] using hx⟩
  · rintro ⟨x, hx⟩
    exact shape_of_power hn hk hx

end BitPowers

theorem OMA.solution : OMA.R_oeis_a163511_R1.H2 := by
  intro p hp n x hn hx e
  have prime_gt : 1 < p := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    omega
  have hs := (BitPowers.shape_iff_power (n := n^p) (by positivity) prime_gt).2 ⟨x,e⟩
  exact BitPowers.noPower_of_mem (by exact hp) n hs
