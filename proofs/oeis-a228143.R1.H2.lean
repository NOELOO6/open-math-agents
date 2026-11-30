import OMAReductions.R_oeis_a228143_R1



namespace AperyDigits

private theorem choose_digit {p : ℕ} [Fact p.Prime] (A B a b : ℕ)
    (ha : a < p) (hb : b < p) :
    (((p*A+a).choose (p*B+b) : ℕ) : ZMod p) =
      (A.choose B : ZMod p) * (a.choose b : ZMod p) := by
  have e := (ZMod.natCast_eq_natCast_iff _ _ p).2
    (Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := p*A+a) (k := p*B+b))
  simpa [Nat.mul_add_div (Fact.out : p.Prime).pos, Nat.mul_add_mod,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb,
    mul_comm (a.choose b : ZMod p)] using e

def term (p e n k : ℕ) : ZMod p := (n.choose k : ZMod p)^2 * ((n+k).choose k : ZMod p)^(e+1)
def seq (p e n : ℕ) : ZMod p := ∑ k ∈ Finset.range (n+1), term p e n k

theorem term_digit {p : ℕ} [Fact p.Prime] (e A B a b : ℕ) (ha : a < p) (hb : b < p) :
    term p e (p*A+a) (p*B+b) = term p e A B * term p e a b := by
  unfold term
  rw [choose_digit A B a b ha hb]
  by_cases h : a+b < p
  · rw [show p*A+a+(p*B+b)=p*(A+B)+(a+b) by ring, choose_digit _ B _ b h hb]
    ring
  · have hlow : a+b-p < p := by omega
    have hz : (a+b-p).choose b = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have eq : p*A+a+(p*B+b)=p*(A+B+1)+(a+b-p) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_add]
      omega
    have low : p*1+(a+b-p)=a+b := by omega
    have lift := choose_digit (p:=p) 1 0 (a+b-p) b hlow hb
    simp only [low, Nat.mul_zero, Nat.zero_add, hz, Nat.cast_zero, mul_zero] at lift
    rw [eq, choose_digit _ B _ b hlow hb, hz, Nat.cast_zero, mul_zero, lift]
    simp

private theorem sum_blocks {R : Type*} [AddCommMonoid R] (p N : ℕ) (f : ℕ → R) :
    ∑ i ∈ Finset.range (p*N), f i =
      ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range p, f (p*a+b) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]

private theorem extend {p e n N : ℕ} (hn : n+1 ≤ N) :
    ∑ k ∈ Finset.range N, term p e n k = seq p e n := by
  symm
  apply Finset.sum_subset (Finset.range_mono hn)
  intro k _ hk
  have hzero := Nat.choose_eq_zero_of_lt (n := n) (k := k) (by simpa using hk)
  simp [term, hzero]

theorem seq_digit {p : ℕ} [Fact p.Prime] (e A a : ℕ) (ha : a < p) :
    seq p e (p*A+a) = seq p e A * seq p e a := by
  rw [← extend (n := p*A+a) (N := p*(A+1)) (by rw [Nat.mul_add, Nat.mul_one]; omega)]
  rw [sum_blocks]
  calc
    _ = ∑ j ∈ Finset.range (A+1), ∑ k ∈ Finset.range p,
        term p e A j * term p e a k := by
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k hk
      exact term_digit _ _ _ _ _ ha (Finset.mem_range.mp hk)
    _ = _ := by
      simp_rw [← Finset.mul_sum, extend (n:=a) (N:=p) (by omega)]
      rw [← Finset.sum_mul]
      rfl

/-- Digit values which coincide with a geometric progression imply the same law for all indices. -/
theorem power_from_digits {p : ℕ} [Fact p.Prime] (e : ℕ) (c : ZMod p)
    (base : ∀ a < p, seq p e a = c^a) (n : ℕ) : seq p e n = c^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have pp := (Fact.out : p.Prime)
    by_cases h : n < p
    · exact base n h
    · have d : n / p < n := Nat.div_lt_self (lt_of_lt_of_le pp.pos (le_of_not_gt h)) pp.one_lt
      have r := Nat.mod_lt n pp.pos
      have split := Nat.div_add_mod n p
      rw [← split, seq_digit _ _ _ r, ih _ d, base _ r, pow_add, pow_mul, ZMod.pow_card]

theorem first_mod_three (n : ℕ) : seq 3 1 n = (5 : ZMod 3)^n := by
  apply power_from_digits
  intro a ha
  interval_cases a <;> decide

theorem second_mod_five (n : ℕ) : seq 5 0 n = (3 : ZMod 5)^n := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  apply power_from_digits
  intro a ha
  interval_cases a <;> decide

theorem second_mod_two (n : ℕ) : seq 2 0 n = (3 : ZMod 2)^n := by
  apply power_from_digits
  intro a ha
  interval_cases a <;> decide

end AperyDigits



namespace AperyEight

open Polynomial

private theorem central_product_even (n k : ℕ) (hk : 0 < k) :
    2 ∣ n.choose k * (n+k).choose k := by
  have a := Nat.choose_mul (n := n+k) (k := 2*k) (s := k) (by omega)
  rw [show n+k-k=n by omega, show 2*k-k=k by omega, mul_comm ((n+k).choose k)] at a
  rw [← a]
  exact dvd_mul_of_dvd_right (Nat.two_dvd_centralBinom_of_one_le hk) _

/-- The two standard binomial sums for the central Delannoy numbers. -/
theorem delannoy (n : ℕ) : ∑ k ∈ Finset.range (n+1), n.choose k * (n+k).choose k =
    ∑ k ∈ Finset.range (n+1), n.choose k ^ 2 * 2^k := by
  let X : Polynomial ℕ := Polynomial.X
  have expansion : (X+1)^n*(X+Polynomial.C 2)^n =
      ∑ k ∈ Finset.range (n+1), (X+1)^(n+k) * Polynomial.C (n.choose k) := by
    have translate : X+Polynomial.C 2=(X+1)+1 := by
      norm_num
      ring
    rw [translate, add_pow (X+1) (1 : Polynomial ℕ) n, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [pow_add]
    simp [mul_assoc]
  have ec := congrArg (fun p : Polynomial ℕ => p.coeff n) expansion
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_mul_C] at ec
  simp only [X, Polynomial.coeff_X_add_one_pow, Nat.choose_symm_add (a:=n)] at ec
  calc
    _ = (((Polynomial.X+1 : Polynomial ℕ)^n*(Polynomial.X+Polynomial.C 2)^n).coeff n) := by
      rw [ec]
      exact Finset.sum_congr rfl fun k _ => Nat.mul_comm _ _
    _ = _ := by
      rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      apply Finset.sum_congr rfl
      intro k hk
      have le := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      rw [Polynomial.coeff_X_add_one_pow, Polynomial.coeff_X_add_C_pow,
        Nat.sub_sub_self le, Nat.choose_symm le]
      simp only [Nat.cast_id]
      ring

theorem apery_mod_eight (n : ℕ) :
    (∑ k ∈ Finset.range (n+1), (n.choose k : ZMod 8)^2 * ((n+k).choose k : ZMod 8)^2) =
      (5 : ZMod 8)^n := by
  let S (k : ℕ) : ZMod 8 := (n.choose k : ZMod 8) * ((n+k).choose k : ZMod 8)
  have term (k : ℕ) (hk : 0 < k) : (S k)^2 = 2 * S k := by
    obtain ⟨v, ev⟩ := central_product_even n k hk
    have eq : S k = 2 * (v : ZMod 8) := by
      dsimp [S]
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using congrArg (fun z : ℕ => (z : ZMod 8)) ev
    rw [eq]
    exact (by decide : ∀ z : ZMod 8, (2*z)^2=2*(2*z)) _
  have changeSum : ∑ k ∈ Finset.range (n+1), (S k)^2 =
      2 * (∑ k ∈ Finset.range (n+1), S k) - 1 := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ', mul_add, Finset.mul_sum]
    simp_rw [term _ (Nat.succ_pos _)]
    simp [S]
    ring
  have de : (∑ k ∈ Finset.range (n+1), S k) =
      ∑ k ∈ Finset.range (n+1), (n.choose k : ZMod 8)^2 * 2^k := by
    dsimp [S]
    simpa only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
      congrArg (fun z : ℕ => (z : ZMod 8)) (delannoy n)
  have trunc : 2*(∑ k ∈ Finset.range (n+1), (n.choose k : ZMod 8)^2 * 2^k) =
      2 + 4*(n : ZMod 8)^2 := by
    cases n with
    | zero => norm_num
    | succ j =>
      rw [Finset.sum_range_succ', Finset.sum_range_succ', mul_add, mul_add,
        Finset.mul_sum]
      have zero (i : ℕ) : 2 * (((j+1).choose (i+1+1) : ZMod 8)^2 * 2^(i+1+1))=0 := by
        rw [pow_succ, pow_succ]
        calc _ = (8 : ZMod 8) * (((j+1).choose (i+1+1) : ZMod 8)^2 * 2^i) := by ring
             _ = 0 := by rw [show (8 : ZMod 8)=0 by decide, zero_mul]
      simp only [zero, Finset.sum_const_zero, Nat.choose_one_right, Nat.choose_zero_right,
        Nat.cast_one, pow_one, pow_zero, one_pow, mul_one, zero_add]
      ring
  have five_pow (k : ℕ) : (5 : ZMod 8)^k = 1 + 4*(k : ZMod 8) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih, Nat.cast_succ]
      exact (by decide : ∀ x : ZMod 8, (1+4*x)*5 = 1+4*(x+1)) _
  calc
    _ = ∑ k ∈ Finset.range (n+1), (S k)^2 := by simp [S, mul_pow]
    _ = _ := by
      rw [changeSum, de, trunc, five_pow]
      exact (by decide : ∀ x : ZMod 8, 2+4*x^2-1=1+4*x) _

end AperyEight

namespace AperyCoefficientProof

open OMA.S_oeis_a228143

private theorem first (p n : ℕ) : (apery n : ZMod p) = AperyDigits.seq p 1 n := by
  simp [apery, AperyDigits.seq, AperyDigits.term]
private theorem second (p n : ℕ) : (apery' n : ZMod p) = AperyDigits.seq p 0 n := by
  simp [apery', AperyDigits.seq, AperyDigits.term]

private theorem first_three (n : ℕ) : (apery n : ZMod 3) = (5 : ZMod 3)^n :=
  (first 3 n).trans (AperyDigits.first_mod_three n)
private theorem first_eight (n : ℕ) : (apery n : ZMod 8) = (5 : ZMod 8)^n := by
  simpa [apery] using AperyEight.apery_mod_eight n
private theorem second_five (n : ℕ) : (apery' n : ZMod 5) = (3 : ZMod 5)^n :=
  (second 5 n).trans (AperyDigits.second_mod_five n)
private theorem second_two (n : ℕ) : (apery' n : ZMod 2) = (3 : ZMod 2)^n :=
  (second 2 n).trans (AperyDigits.second_mod_two n)

private theorem step_dvd (f : ℕ → ℕ) (c p k : ℕ)
    (pow : ∀ n : ℕ, (f n : ZMod p) = (c : ZMod p)^n) :
    (p : ℤ) ∣ (f (k+1) : ℤ) - (c : ℤ)*(f k : ℤ) := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  push_cast
  rw [pow, pow, pow_succ]
  ring

theorem all_congruences :
    (∀ k, (24 : ℤ) ∣ (apery (k+1) : ℤ)-5*(apery k : ℤ)) ∧
    (∀ k, (10 : ℤ) ∣ (apery' (k+1) : ℤ)-3*(apery' k : ℤ)) := by
  constructor
  · intro k
    have h3 := step_dvd apery 5 3 k first_three
    have h8 := step_dvd apery 5 8 k first_eight
    norm_num at h3 h8 ⊢
    omega
  · intro k
    have h2 := step_dvd apery' 3 2 k second_two
    have h5 := step_dvd apery' 3 5 k second_five
    norm_num at h2 h5 ⊢
    omega

end AperyCoefficientProof

theorem OMA.solution : OMA.R_oeis_a228143_R1.H2 := AperyCoefficientProof.all_congruences
