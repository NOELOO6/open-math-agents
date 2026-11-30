import OMAReductions.R_oeis_a163511_R2_H1_R1
import Mathlib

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
      rw [show (2*t+1)%2 = 1 by omega, show (2*t+1)/2 = t by omega]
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

namespace BitPowers
/-- Odd powering is injective on the odd residue classes modulo every power of two. -/
theorem odd_pow_injective {k j x y : ℕ} (hk : Odd k) (hx : Odd x) (hy : Odd y)
    (h : x^k ≡ y^k [MOD 2^j]) : x ≡ y [MOD 2^j] := by
  cases j with
  | zero => simp [Nat.ModEq, Nat.mod_one]
  | succ j =>
    let M := 2^(j+1)
    let : NeZero M := ⟨by dsimp [M]; positivity⟩
    have cx : x.Coprime M := (Nat.coprime_two_right.mpr hx).pow_right _
    have cy : y.Coprime M := (Nat.coprime_two_right.mpr hy).pow_right _
    have hu : (Nat.card (ZMod M)ˣ).Coprime k := by
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime_pow_succ Nat.prime_two]
      simpa using (Nat.coprime_two_left.mpr hk).pow_left j
    let u := ZMod.unitOfCoprime x cx
    let v := ZMod.unitOfCoprime y cy
    have eq : u^k = v^k := by
      apply Units.ext
      simpa only [Units.val_pow_eq_pow_val, u, v, ZMod.coe_unitOfCoprime, ← Nat.cast_pow] using
        (ZMod.natCast_eq_natCast_iff _ _ M).mpr h
    have uv : u = v := (powCoprime hu).injective eq
    apply (ZMod.natCast_eq_natCast_iff _ _ M).mp
    exact congrArg Units.val uv
end BitPowers

namespace BitPowers
private theorem unshift {k t : ℕ} (hk : 1 < k) (h : Shape k (2^k*t)) : Shape k t := by
  generalize hm : 2^k*t = m at h
  cases h with
  | base =>
    have hb : (2:ℕ)^(k-1) < 2^k := Nat.pow_lt_pow_right (by decide) (by omega)
    have hpos : (0:ℕ) < 2^(k-1) := by positivity
    cases t with
    | zero => simp only [Nat.mul_zero] at hm; omega
    | succ t =>
      have hh := Nat.le_mul_of_pos_right (2^k) (Nat.zero_lt_succ t)
      exact False.elim (Nat.not_le_of_gt hb (hm ▸ hh))
  | @odd n _ =>
    have he : 2 ∣ 2^k*t := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
    omega
  | @shift n hn => exact (Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^k) hm) ▸ hn

theorem shape_unshift_root {k t : ℕ} (hk : 1 < k) (h : Shape k ((2*t)^k)) :
    Shape k (t^k) := unshift hk (by simpa only [mul_pow] using h)
end BitPowers

namespace BitPowers
/-- After the trailing ones of any language word come at least k-1 zeros. -/
theorem shape_suffix_block {k n : ℕ} (hk : 1 < k) (h : Shape k n) :
    ∃ t w : ℕ, n+1 = 2^t*(2^(k-1)*w+1) := by
  induction h with
  | base => exact ⟨0,1,by simp⟩
  | @odd v _ ih =>
    obtain ⟨t,w,e⟩ := ih
    refine ⟨t+1,w,?_⟩
    rw [pow_succ',mul_assoc,← e]; omega
  | @shift v _ _ =>
    refine ⟨0,2*v,?_⟩
    rw [pow_zero,one_mul,←mul_assoc,←pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]

private theorem odd_pow_cofactor {x k : ℕ} (hx : Odd x) (hk : Odd k) :
    ∃ w : ℕ, x^k+1 = (x+1)*(2*w+1) := by
  obtain ⟨u,hu⟩ := hx
  obtain ⟨j,hj⟩ := hk
  rw [show k = 2*j+1 by omega]
  clear hj k
  subst x
  induction j with
  | zero => exact ⟨0,by simp⟩
  | succ j ih =>
    obtain ⟨v,h⟩ := ih
    refine ⟨(2*u+1)^2*v + (2*u+1)*u, ?_⟩
    rw [show 2*(j+1)+1 = 2*j+1+2 by omega,pow_add]
    nlinarith only [congrArg (fun q : ℕ => q*(2*u+1)^2) h]

theorem valuation_pow_odd (t w : ℕ) : padicValNat 2 (2^t*(2*w+1)) = t := by
  rw [padicValNat.mul (by positivity) (by positivity), padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd (by omega : ¬2 ∣ 2*w+1), Nat.add_zero]

theorem valuation_sparse {x s k u : ℕ} (hk : 1 < k)
    (h : x = 2^s*(2^(k-1)*u+1)) : padicValNat 2 x = s := by
  obtain ⟨v,hv⟩ : 2 ∣ 2^(k-1)*u := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  rw [h,hv,valuation_pow_odd]

theorem odd_power_plus_one_val {x k : ℕ} (hx : Odd x) (ho : Odd k) :
    padicValNat 2 (x^k+1) = padicValNat 2 (x+1) := by
  obtain ⟨d,hd⟩ := odd_pow_cofactor hx ho
  rw [hd,padicValNat.mul (by positivity) (by positivity),
    padicValNat.eq_zero_of_not_dvd (by omega : ¬2 ∣ 2*d+1),Nat.add_zero]

theorem shape_unshift_root_many {k x j : ℕ} (hk : 1 < k) (h : Shape k ((2^j*x)^k)) :
    Shape k (x^k) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [pow_succ',mul_assoc] at h
    exact ih (shape_unshift_root hk h)

theorem shape_large {k n : ℕ} (hk : 1 < k) (h : Shape k n) : 2 ≤ n := by
  induction h with
  | base => exact by simpa only [pow_one] using (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ k-1))
  | odd _ ih => omega
  | shift _ ih => exact ih.trans (Nat.le_mul_of_pos_left _ (by positivity))

/-- An odd-exponent counterexample whose base is 1 modulo 4 is 1 modulo 2^k.
In particular each such base x > 1 requires 2^k ≤ x-1. -/
theorem root_one_mod_four {x k : ℕ} (hx : x%4 = 1) (hk : 1 < k) (ho : Odd k)
    (h : Shape k (x^k)) : x ≡ 1 [MOD 2^k] := by
  have hodd : Odd x := ⟨x/2,by omega⟩
  have h1 : padicValNat 2 (x+1) = 1 := by
    have hh : x+1 = 2^1*(2*(x/4)+1) := by rw [pow_one]; omega
    rw [hh,valuation_pow_odd]
  obtain ⟨t,w,hs⟩ := shape_suffix_block hk h
  have ht : t = 1 := (valuation_sparse hk hs).symm.trans ((odd_power_plus_one_val hodd ho).trans h1)
  rw [ht,pow_one,Nat.mul_add,←mul_assoc,←pow_succ',
    Nat.sub_add_cancel (by omega : 1 ≤ k)] at hs
  have eq : x^k = 2^k*w+1 := by omega
  apply odd_pow_injective ho hodd odd_one
  simp only [eq,one_pow,Nat.ModEq,Nat.mul_add_mod_self_left]
end BitPowers
namespace BitPowers
/-- If the root already ends in at least two ones preceded by k-1 zeros, its odd
kth power cannot satisfy the language. This includes every odd Mersenne base at least 3. -/
theorem mersenne_residue_excludes_odd {x s k u : ℕ} (hs : 2 ≤ s)
    (hx : x+1 = 2^s*(2^(k-1)*u+1)) (hk : 1 < k) (ho : Odd k) : ¬ Shape k (x^k) := by
  intro shape
  have hd4 : 4 ∣ x+1 := hx ▸ dvd_mul_of_dvd_left (pow_dvd_pow 2 hs) _
  obtain ⟨b,hb⟩ := hd4
  have hx1 : 1 < x := by
    have hp : 0 < 2^s := by positivity
    omega
  have hodd : Odd x := ⟨x/2,by omega⟩
  obtain ⟨t,w,eq⟩ := shape_suffix_block hk shape
  have hvx := valuation_sparse hk hx
  have hV : padicValNat 2 (x^k+1) = s := (odd_power_plus_one_val hodd ho).trans hvx
  have hdiv : 2 ∣ 2^(k-1)*w := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  obtain ⟨v,hv⟩ := hdiv
  have ht : t = s := by rw [eq,hv,valuation_pow_odd] at hV; exact hV
  subst t
  let e := k-1
  have hepos : 0 < e := by dsimp [e]; omega
  have heven : Even e := by
    obtain ⟨j,hj⟩ := ho
    exact ⟨j,by dsimp [e]; omega⟩
  have hfac : x*(x^e-1) = x^k-x := by
    rw [Nat.mul_sub, Nat.mul_one, ← pow_succ', show e+1 = k by dsimp [e]; omega]
  have dvd : 2^(s+e) ∣ x^k-x := by
    refine ⟨w-u,?_⟩
    have hh : x^k+1 = 2^s*2^e*w+2^s := by
      dsimp [e]; simpa only [Nat.mul_add,mul_assoc,mul_one] using eq
    have hh' : x+1 = 2^s*2^e*u+2^s := by
      dsimp [e]; simpa only [Nat.mul_add,mul_assoc,mul_one] using hx
    rw [pow_add,Nat.mul_sub]; omega
  have hdv : 2^(s+e) ∣ x^e-1 := by
    rw [← hfac] at dvd
    exact (hodd.coprime_two_left.pow_left (s+e)).dvd_of_dvd_mul_left dvd
  have xpos : 1 < x^e := one_lt_pow₀ hx1 hepos.ne'
  have hlow : s+e ≤ padicValNat 2 (x^e-1) :=
    (padicValNat_dvd_iff_le (by omega)).mp hdv
  have h1 : padicValNat 2 (x-1) = 1 := by
    have dd : x-1 = 2^1*(2*(b-1)+1) := by simp only [pow_one]; omega
    rw [dd,valuation_pow_odd]
  have lift := padicValNat.pow_two_sub_one hx1 (by omega : ¬2 ∣ x) hepos.ne' heven
  rw [hvx,h1] at lift
  have hE : e ≤ padicValNat 2 e := by omega
  have impossible := Nat.le_of_dvd hepos ((padicValNat_dvd_iff_le hepos.ne').mpr hE)
  have strict : e < 2^e := Nat.lt_two_pow_self
  omega
end BitPowers
namespace BitPowers

/-- Top two set bits of a language word have positions differing by a multiple of k.
A word with just one set bit has its bit position congruent to -1 modulo k. -/
theorem shape_top_bits {k n : ℕ} (hk : 1 < k) (h : Shape k n) :
    (∃ a : ℕ, n = 2^a ∧ k ∣ a+1) ∨
    (∃ a b z : ℕ, n = 2^a+2^b+z ∧ z < 2^b ∧ b < a ∧ k ∣ a-b) := by
  induction h with
  | base => exact Or.inl ⟨k-1,rfl, by rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]⟩
  | @odd t ht ih =>
    right
    rcases ih with ⟨a,ha,hd⟩ | ⟨a,b,z,ha,hz,hab,hd⟩
    · refine ⟨a+1,0,0,?_,by decide,by omega,by simpa using hd⟩
      rw [ha,pow_succ']; simp
    · refine ⟨a+1,b+1,2*z+1,?_,?_,by omega,by simpa using hd⟩
      · rw [ha,pow_succ',pow_succ']; omega
      · rw [pow_succ']; omega
  | @shift t ht ih =>
    rcases ih with ⟨a,ha,hd⟩ | ⟨a,b,z,ha,hz,hab,hd⟩
    · left
      refine ⟨k+a,by rw [ha,pow_add],?_⟩
      rw [Nat.add_assoc]; exact dvd_add (dvd_refl _) hd
    · right
      refine ⟨k+a,k+b,2^k*z,?_,?_,by omega,by rwa [show k+a-(k+b) = a-b by omega]⟩
      · rw [ha,pow_add,pow_add]; ring
      · rw [pow_add]; exact Nat.mul_lt_mul_of_pos_left hz (by positivity)

/-- Reading from the other end, each non-pure word ends in a multiple of k zero bits. -/
theorem shape_low_bits {k n : ℕ} (_hk : 1 < k) (h : Shape k n) :
    (∃ a : ℕ, n = 2^a) ∨ (∃ q w : ℕ, Odd w ∧ n = 2^(k*q)*w) := by
  induction h with
  | base => exact Or.inl ⟨_,rfl⟩
  | @odd t ht ih => exact Or.inr ⟨0,2*t+1,⟨t,by omega⟩,by simp⟩
  | @shift t ht ih =>
    rcases ih with ⟨a,rfl⟩ | ⟨q,w,ho,rfl⟩
    · exact Or.inl ⟨k+a,(pow_add ..).symm⟩
    · refine Or.inr ⟨q+1,w,ho,?_⟩
      rw [Nat.mul_succ,Nat.add_comm,pow_add,mul_assoc]

private theorem half_of_odd {k n : ℕ} (hk : 1 < k) (h : Shape k (2*n+1)) : Shape k n := by
  generalize eq : 2*n+1 = m at h
  cases h with
  | base =>
    have hd : 2 ∣ 2^(k-1) := dvd_pow_self _ (by omega)
    omega
  | @odd t ht =>
    have he : n = t := by omega
    exact he ▸ ht
  | @shift t ht =>
    have hd : 2 ∣ 2^k*t := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
    omega

private theorem position_unique {n a b z : ℕ} (h : n = 2^a+2^b+z)
    (hz : z < 2^b) (hba : b < a) :
    Nat.log 2 n = a ∧ Nat.log 2 (n-2^a) = b := by
  have hgap : 2^(b+1) ≤ 2^a := Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_succ'] at hgap
  constructor
  · apply Nat.log_eq_of_pow_le_of_lt_pow (by omega)
    rw [pow_succ']; omega
  · apply Nat.log_eq_of_pow_le_of_lt_pow (by omega)
    rw [pow_succ']; omega

/-- If the top two bit positions are A and B, their distance is divisible by k. -/
theorem top_gap_divisible {k n A B : ℕ} (hk : 1 < k) (h : Shape k n)
    (hA : 2^A ≤ n) (hA' : n < 2^(A+1)) (hB : 2^B ≤ n-2^A) (hB' : n-2^A < 2^(B+1)) :
    k ∣ A-B := by
  have hL := Nat.log_eq_of_pow_le_of_lt_pow hA hA'
  have hM := Nat.log_eq_of_pow_le_of_lt_pow hB hB'
  rcases shape_top_bits hk h with ⟨a,rfl,_⟩ | ⟨a,b,z,he,hz,hab,hd⟩
  · have he : A = a := hL.symm.trans (Nat.log_pow (by decide) a)
    rw [he,Nat.sub_self] at hB
    have hp : 0 < 2^B := by positivity
    omega
  · obtain ⟨h1,h2⟩ := position_unique he hz hab
    have ea : A = a := hL.symm.trans h1
    have eb : B = b := by rw [←ea] at h2; exact hM.symm.trans h2
    rwa [ea,eb]

private theorem binomial_remainder (B j : ℕ) (hB : 1 ≤ B) :
    ∃ E : ℕ, (B+1)^(j+2) = B^(j+2)+(j+2)*B^(j+1)+E ∧
      E + (j+3)*B^j ≤ 2^(j+2)*B^j := by
  induction j with
  | zero => refine ⟨1,by ring,by norm_num⟩
  | succ j ih =>
    obtain ⟨E,hE,hb⟩ := ih
    refine ⟨E*B+E+(j+2)*B^(j+1),?_,?_⟩
    · rw [show j+1+2 = (j+2)+1 by omega,pow_succ,hE]
      ring
    · have heB : E ≤ E*B := by simpa only [mul_one] using Nat.mul_le_mul_left E hB
      have bound := Nat.mul_le_mul_right B hb
      rw [show j+1+2 = (j+2)+1 by omega, pow_succ 2,pow_succ B j]
      nlinarith only [heB,bound]

private theorem high_digits {B k : ℕ} (hk : 2 ≤ k) (hB : 2^k ≤ B) :
    B^k+k*B^(k-1) ≤ (B+1)^k ∧ (B+1)^k < B^k+(k+1)*B^(k-1) := by
  obtain ⟨j,hj⟩ : ∃ j,k = j+2 := ⟨k-2,by omega⟩
  subst k
  have hpos : 0 < B := (Nat.two_pow_pos _).trans_le hB
  obtain ⟨E,he,hbound⟩ := binomial_remainder B j hpos
  have hlarge := Nat.mul_le_mul_right (B^j) hB
  have q : 0 < (j+3)*B^j := by positivity
  have hright : E < B^(j+1) := by rw [pow_succ']; omega
  have hsub : j+2-1 = j+1 := by omega
  rw [hsub,he]
  constructor
  · omega
  · nlinarith only [hright]

private theorem low_binomial (B k : ℕ) : ∃ v : ℕ, (B+1)^k = 1+B*(k+B*v) := by
  induction k with
  | zero => exact ⟨0,by simp⟩
  | succ k ih =>
    obtain ⟨v,hv⟩ := ih
    exact ⟨k+v*(B+1),by rw [pow_succ,hv]; ring⟩

private theorem valuation_odd_factor {u : ℕ} (hu : Odd u) (b : ℕ) :
    padicValNat 2 (2^b*u) = b := by
  obtain ⟨w,hw⟩ := hu
  rw [padicValNat.mul (by positivity) (by omega),padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd (by omega : ¬2 ∣ u),Nat.add_zero]

private theorem bottom_gap_fermat {s k : ℕ} (hs : 1 ≤ s) (hk : 1 < k) (ho : Odd k)
    (h : Shape k ((2^s+1)^k)) : k ∣ s-1 := by
  obtain ⟨v,hv⟩ := low_binomial (2^s) k
  let w := k+2^s*v
  have hw1 : 1 < w := by dsimp [w]; omega
  have hd2 : 2 ∣ 2^s*v := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  have hodd : Odd w := by
    obtain ⟨a,ha⟩ := ho
    obtain ⟨b,hb⟩ := hd2
    exact ⟨a+b,by dsimp [w]; omega⟩
  have he : (2^s+1)^k = 2*(2^(s-1)*w)+1 := by
    rw [←mul_assoc,←pow_succ', Nat.sub_add_cancel hs]
    dsimp [w]; omega
  rw [he] at h
  have hhalf := half_of_odd hk h
  rcases shape_low_bits hk hhalf with ⟨a,ha⟩ | ⟨q,u,hu,heq⟩
  · have val := congrArg (padicValNat 2) ha
    rw [valuation_odd_factor hodd, padicValNat.prime_pow] at val
    rw [←val] at ha
    have hfalse : w = 1 := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^(s-1))
      (by simpa only [Nat.mul_one] using ha : 2^(s-1)*w = 2^(s-1)*1)
    omega
  · have val := congrArg (padicValNat 2) heq
    rw [valuation_odd_factor hodd, valuation_odd_factor hu] at val
    exact ⟨q,val⟩

private theorem top_gap_fermat {s k : ℕ} (hk : 2 ≤ k) (hks : k ≤ s)
    (shape : Shape k ((2^s+1)^k)) : k ∣ s-Nat.log 2 k := by
  let B := 2^s
  let l := Nat.log 2 k
  let n := (B+1)^k
  have hB : 2^k ≤ B := Nat.pow_le_pow_right (by decide) hks
  obtain ⟨hlow,hhigh⟩ := high_digits hk hB
  have hA : 2^(s*k) = B^k := pow_mul .. 
  have hBpos : 2^(s*(k-1)+l) = B^(k-1)*2^l := by rw [pow_add,pow_mul]
  have hBpos' : 2^(s*(k-1)+l+1) = B^(k-1)*2^(l+1) := by rw [Nat.add_assoc,pow_add 2 (s*(k-1)),pow_mul]
  have hspl : B^(k-1)*B = B^k := by rw [←pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ k)]
  have hK : k+1 ≤ B := (Nat.lt_two_pow_self (n := k)).trans_le hB
  have lowB := Nat.mul_le_mul_left (B^(k-1)) (Nat.pow_log_le_self 2 (by omega : k ≠ 0))
  have uppB := Nat.mul_le_mul_left (B^(k-1)) (Nat.lt_pow_succ_log_self (by decide : 1 < 2) k)
  have uppA := Nat.mul_le_mul_left (B^(k-1)) hK
  rw [hspl, Nat.mul_comm (B^(k-1))] at uppA
  rw [Nat.mul_comm (B^(k-1)) k] at lowB
  rw [Nat.mul_comm (B^(k-1)) (k+1)] at uppB
  have topL : 2^(s*k) ≤ n := by rw [hA]; dsimp [n]; omega
  have topU : n < 2^(s*k+1) := by rw [pow_succ',hA]; dsimp [n]; omega
  have altL : 2^(s*(k-1)+l) ≤ n-2^(s*k) := by rw [hBpos,hA]; dsimp [n,l] at *; omega
  have altU : n-2^(s*k) < 2^(s*(k-1)+l+1) := by rw [hBpos',hA]; dsimp [n,l] at *; omega
  have hh := top_gap_divisible (by omega : 1 < k) shape topL topU altL altU
  have hlen : s*k = s*(k-1)+s := by rw [←Nat.mul_succ,show (k-1).succ = k by omega]
  rwa [hlen,show s*(k-1)+s-(s*(k-1)+l) = s-l by omega] at hh

/-- Every Fermat-type base 2^s+1 with s ≥ 2 is excluded at every odd exponent k ≥ 5. -/
theorem fermat_excludes_odd {s k : ℕ} (hs : 2 ≤ s) (hk : 5 ≤ k) (ho : Odd k) :
    ¬ Shape k ((2^s+1)^k) := by
  intro shape
  have hd4 : 4 ∣ 2^s := pow_dvd_pow 2 hs
  have h4 : (2^s+1)%4 = 1 := by omega
  have hm := root_one_mod_four h4 (by omega) ho shape
  have hdiv : 2^k ∣ 2^s := Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' 1
    (show 2^s+1 ≡ 0+1 [MOD 2^k] from hm))
  have hks : k ≤ s := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp hdiv
  have lo := bottom_gap_fermat (by omega) (by omega) ho shape
  have hi := top_gap_fermat (by omega) hks shape
  have big : 2 ≤ Nat.log 2 k := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by omega)
  have small : Nat.log 2 k < k := Nat.log_lt_of_lt_pow (by omega) Nat.lt_two_pow_self
  have dd := Nat.dvd_sub lo hi
  rw [show s-1-(s-Nat.log 2 k) = Nat.log 2 k-1 by omega] at dd
  have := Nat.le_of_dvd (by omega) dd
  omega


end BitPowers
namespace BitPowers
private theorem gap_half {k n : ℕ} (hk : 1 < k) (h : Shape k (2*n+1)) : Shape k n := by
  generalize eq : 2*n+1 = m at h
  cases h with
  | base =>
    have hd : 2 ∣ 2^(k-1) := dvd_pow_self _ (by omega)
    omega
  | @odd t ht =>
    have he : n = t := by omega
    exact he ▸ ht
  | @shift t ht =>
    have hd : 2 ∣ 2^k*t := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
    omega

private theorem gap_low_binomial (B k : ℕ) : ∃ v : ℕ, (B+1)^k = 1+B*(k+B*v) := by
  induction k with
  | zero => exact ⟨0,by simp⟩
  | succ k ih =>
    obtain ⟨v,hv⟩ := ih
    exact ⟨k+v*(B+1),by rw [pow_succ,hv]; ring⟩

private theorem gap_v2 {u : ℕ} (hu : Odd u) (b : ℕ) :
    padicValNat 2 (2^b*u) = b := by
  obtain ⟨w,hw⟩ := hu
  rw [padicValNat.mul (by positivity) (by omega),padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd (by omega : ¬2 ∣ u),Nat.add_zero]

/-- For any odd root x > 1, the distance from its bottom bit to its next set bit minus
one is divisible by every putative odd counterexample exponent. -/
theorem root_bottom_gap {s k u : ℕ} (hs : 1 ≤ s) (hk : 1 < k) (ho : Odd k) (hou : Odd u)
    (shape : Shape k ((2^s*u+1)^k)) : k ∣ s-1 := by
  obtain ⟨v,hv⟩ := gap_low_binomial (2^s*u) k
  let w := u*(k+2^s*u*v)
  have hu : 1 ≤ u := by obtain ⟨i,hi⟩ := hou; omega
  have hw1 : 1 < w := by
    dsimp [w]
    calc 1 < k+2^s*u*v := by omega
         _ ≤ u*(k+2^s*u*v) := Nat.le_mul_of_pos_left _ hu
  have hd2 : 2 ∣ 2^s*u*v := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _) _
  have hodd : Odd w := by
    apply Odd.mul hou
    obtain ⟨a,ha⟩ := ho
    obtain ⟨b,hb⟩ := hd2
    exact ⟨a+b,by omega⟩
  have he : (2^s*u+1)^k = 2*(2^(s-1)*w)+1 := by
    rw [←mul_assoc,←pow_succ', Nat.sub_add_cancel hs,hv]
    dsimp [w]; ring
  rw [he] at shape
  have hhalf := gap_half hk shape
  rcases shape_low_bits hk hhalf with ⟨a,ha⟩ | ⟨q,z,hz,heq⟩
  · have val := congrArg (padicValNat 2) ha
    rw [gap_v2 hodd, padicValNat.prime_pow] at val
    rw [←val] at ha
    have hfalse : w = 1 := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^(s-1))
      (by simpa only [Nat.mul_one] using ha : 2^(s-1)*w = 2^(s-1)*1)
    omega
  · have val := congrArg (padicValNat 2) heq
    rw [gap_v2 hodd, gap_v2 hz] at val
    exact ⟨q,val⟩

/-- The remaining exponents on a fixed base congruent to one modulo four
are divisors of a specific nonzero number, after powers of two have been stripped. -/
theorem registered_bottom_gap {s k j u y : ℕ} (hs : 1 ≤ s) (hk : 1 < k) (ho : Odd k) (hou : Odd u)
    (he : OMA.S_oeis_a163511.a ((2^j*(2^s*u+1))^k) = y^k) : k ∣ s-1 :=
  root_bottom_gap hs hk ho hou (shape_unshift_root_many hk (shape_of_power (by positivity) hk he))

end BitPowers
namespace BitPowers

private theorem power_interval {r t : ℝ} {k : ℕ} (hk : 1 ≤ k) (ht : 0 < t) (ht1 : t ≤ 1)
    (hkt : (k : ℝ)*(k+1)*t < 1) (lo : 1+t ≤ r) (hi : (1-t)*r ≤ 1) :
    1+k*t ≤ r^k ∧ r^k < 1+(k+1)*t := by
  have kr : (1:ℝ) ≤ k := by exact_mod_cast hk
  have r0 : 0 ≤ r := by linarith
  have tpos : 0 ≤ 1-t := by linarith
  have kpos : 0 < 1-k*t := by
    have hdim : (k:ℝ) ≤ k*(k+1) := by nlinarith
    have hh := mul_le_mul_of_nonneg_right hdim ht.le
    linarith
  constructor
  · exact (one_add_mul_le_pow (by linarith : (-2:ℝ) ≤ t) k).trans
      (pow_le_pow_left₀ (by linarith) lo k)
  · have hb : 1-k*t ≤ (1-t)^k := by
      simpa only [mul_neg,← sub_eq_add_neg] using
        (one_add_mul_le_pow (by linarith : (-2:ℝ) ≤ -t) k)
    have hh := mul_le_mul_of_nonneg_right hb (pow_nonneg r0 k)
    have hp := pow_le_pow_left₀ (mul_nonneg tpos r0) hi k
    rw [mul_pow,one_pow] at hp
    have prod : 1 < (1-k*t)*(1+(k+1)*t) := by
      have z := mul_pos (sub_pos.mpr hkt) ht
      nlinarith only [z]
    exact (mul_lt_mul_iff_right₀ kpos).mp ((hh.trans hp).trans_lt prod)

private theorem quadratic_lt {k : ℕ} (hk : 5 ≤ k) : k*(k+1) < 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ n h ih =>
    rw [pow_succ]
    nlinarith only [ih,h]

/-- A statement in natural numbers of the exact two-digit estimate. The leading bit of x
is A, its next leading bit is C, and all remaining bits sum to at most the geometric tail. -/
theorem edge_power_bounds {x B C k : ℕ} (h5 : 5 ≤ k) (hB : 2^k ≤ B) (hC : 0 < C)
    (lo : B*C+C ≤ x) (hi : (B-1)*x ≤ B*(B*C)) :
    (B*C)^k+k*C*(B*C)^(k-1) ≤ x^k ∧
    x^k < (B*C)^k+(k+1)*C*(B*C)^(k-1) := by
  let A : ℝ := (B:ℝ)*C
  let b : ℝ := B
  let c : ℝ := C
  have bpos : 0 < b := by dsimp [b]; exact_mod_cast ((Nat.two_pow_pos k).trans_le hB)
  have cpos : 0 < c := by dsimp [c]; exact_mod_cast hC
  have apos : 0 < A := mul_pos bpos cpos
  have bnat : 1 ≤ B := (Nat.two_pow_pos k).trans_le hB
  have b1 : (1:ℝ) ≤ b := by dsimp [b]; exact_mod_cast bnat
  have klo : A+c ≤ (x:ℝ) := by dsimp [A,c]; exact_mod_cast lo
  have khi : (b-1)*(x:ℝ) ≤ b*A := by
    have tmp := (show ((B-1 : ℕ):ℝ)*(x:ℝ) ≤ (B:ℝ)*((B:ℝ)*C) by exact_mod_cast hi)
    rwa [Nat.cast_sub bnat, Nat.cast_one] at tmp
  have hkB : (k:ℝ)*(k+1) < b := by dsimp [b]; exact_mod_cast (quadratic_lt h5).trans_le hB
  have eq : A = b*c := rfl
  have rel : A/b = c := by rw [eq]; field_simp
  have low : 1+1/b ≤ x/A := by
    apply (le_div_iff₀ apos).mpr
    rw [add_mul,one_mul,one_div,←div_eq_inv_mul,rel]; exact klo
  have high : (1-1/b)*(x/A) ≤ 1 := by
    field_simp [apos.ne', bpos.ne']
    nlinarith only [khi]
  have interval := power_interval (r := x/A) (t := 1/b) (k := k) (by omega)
    (by positivity) ((div_le_one bpos).mpr b1)
    (by rw [←mul_div_assoc,mul_one]; exact (div_lt_one bpos).mpr hkB) low high
  rw [div_pow] at interval
  have hxlo := (le_div_iff₀ (pow_pos apos k)).mp interval.1
  have hxhi := (div_lt_iff₀ (pow_pos apos k)).mp interval.2
  have ac : A^k/b = c*A^(k-1) := by
    rw [show k = (k-1)+1 by omega] at ⊢
    rw [Nat.add_sub_cancel,pow_succ,eq]
    field_simp
  have factor (z : ℝ) : (1+z*(1/b))*A^k = A^k+z*c*A^(k-1) := by
    calc (1+z*(1/b))*A^k = A^k+z*(A^k/b) := by ring
         _ = A^k+z*c*A^(k-1) := by rw [ac]; ring
  rw [factor] at hxlo hxhi
  dsimp [A,c] at hxlo hxhi
  exact_mod_cast And.intro hxlo hxhi

/-- Equal end gaps, with every lower leading digit inside the geometric envelope,
exclude a root at every odd exponent at least five. -/
theorem edge_gaps_exclude {x s d u k : ℕ} (hs : 2 ≤ s) (hk : 5 ≤ k) (ho : Odd k)
    (hu : Odd u) (hx : x = 2^s*u+1)
    (hlo : 2^s*2^d+2^d ≤ x) (hhi : (2^s-1)*x ≤ 2^s*(2^s*2^d)) :
    ¬ Shape k (x^k) := by
  intro sh
  have bot := root_bottom_gap (by omega : 1 ≤ s) (by omega : 1 < k) ho hu (hx ▸ sh)
  have hks : k ≤ s := by have hh := Nat.le_of_dvd (by omega : 0 < s-1) bot; omega
  let B := 2^s
  let C := 2^d
  let A := B*C
  let T := C*A^(k-1)
  let l := Nat.log 2 k
  have hB : 2^k ≤ B := Nat.pow_le_pow_right (by decide) hks
  obtain ⟨low,high⟩ := edge_power_bounds (by omega : 5 ≤ k) hB
    (by dsimp [C]; positivity : 0 < C) hlo hhi
  change A^k+k*C*A^(k-1) ≤ x^k at low
  change x^k < A^k+(k+1)*C*A^(k-1) at high
  have ew : 2^(s+d) = A := pow_add _ _ _
  have etop : 2^((s+d)*k) = A^k := by rw [pow_mul,ew]
  have emid : 2^((s+d)*(k-1)+d+l) = T*2^l := by
    dsimp [T,C]; rw [pow_add,pow_add,pow_mul,ew]; ring
  have emid' : 2^((s+d)*(k-1)+d+l+1) = T*2^(l+1) := by
    rw [pow_succ,emid,pow_succ]; ring
  have part : T*B = A^k := by
    have e : A^k = A^(k-1)*A := by rw [←pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
    rw [e]; change C*A^(k-1)*B = A^(k-1)*(B*C); ring
  have hb : T*k ≤ T*B := Nat.mul_le_mul_left _ ((Nat.lt_two_pow_self (n := k)).le.trans hB)
  have hb' : T*(k+1) ≤ T*B := Nat.mul_le_mul_left _ (Nat.lt_two_pow_self.trans_le hB)
  have hL := Nat.mul_le_mul_left T (Nat.pow_log_le_self 2 (by omega : k ≠ 0))
  have hU := Nat.mul_le_mul_left T (Nat.lt_pow_succ_log_self (by decide : 1 < 2) k)
  have eq1 : k*C*A^(k-1) = T*k := by dsimp [T]; ring
  have eq2 : (k+1)*C*A^(k-1) = T*(k+1) := by dsimp [T]; ring
  rw [eq1] at low; rw [eq2] at high
  rw [part] at hb'
  have topL : 2^((s+d)*k) ≤ x^k := by rw [etop]; omega
  have topU : x^k < 2^((s+d)*k+1) := by rw [pow_succ',etop]; omega
  have midL : 2^((s+d)*(k-1)+d+l) ≤ x^k-2^((s+d)*k) := by
    rw [emid,etop]; dsimp [l]; omega
  have midU : x^k-2^((s+d)*k) < 2^((s+d)*(k-1)+d+l+1) := by
    rw [emid',etop]; change T*(k+1) ≤ T*2^(l+1) at hU
    omega
  have gap := top_gap_divisible (by omega : 1 < k) sh topL topU midL midU
  have expand : (s+d)*k = (s+d)*(k-1)+(s+d) := by
    rw [←Nat.mul_succ, show (k-1).succ = k by omega]
  have hlog : 2 ≤ l := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by omega)
  have less : l < k := Nat.log_lt_of_lt_pow (by omega) Nat.lt_two_pow_self
  rw [expand,show (s+d)*(k-1)+(s+d)-((s+d)*(k-1)+d+l) = s-l by omega] at gap
  have dv := Nat.dvd_sub bot gap
  rw [show s-1-(s-l) = l-1 by omega] at dv
  have hlt := Nat.le_of_dvd (by omega) dv
  omega

end BitPowers
theorem OMA.solution : OMA.R_oeis_a163511_R2_H1_R1.H2 := by
  intro p s v d j y hp ho hs hv lo hi he
  apply BitPowers.edge_gaps_exclude (s := s) (d := d) hs hp ho hv rfl lo hi
  exact BitPowers.shape_unshift_root_many (by omega) (BitPowers.shape_of_power (by positivity) (by omega) he)
