import OMAStatements.S_oeis_a391736
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic
import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Finset.Nat

/-! # Comparing ordinary and binary carryless products

A low binary digit determines the next carry in each multiplication.
If the two output digits differ, completing the multiplier cannot make
the products equal. The remaining comparison has the same form.
-/

namespace Conjectures.Carryless


export OMA.S_oeis_a391736 (product row bounded)

theorem product_bit (n i : ℕ) (b : Bool) :
    product n (Nat.bit b i)=(if b then n else 0) ^^^ (2*product n i) :=
  Nat.binaryRec_eq b i (Or.inl (by simp))

@[simp] theorem product_even (n i : ℕ) : product n (2*i)=2*product n i := by
  simpa only [Nat.bit_false_apply, Bool.false_eq_true,if_false,Nat.zero_xor] using product_bit n i false

@[simp] theorem product_odd (n i : ℕ) : product n (2*i+1)=n ^^^ (2*product n i) := by
  simpa only [Nat.bit_true_apply,if_true] using product_bit n i true

@[simp] theorem product_zero (n : ℕ) : product n 0=0 := rfl

theorem odd_representative (n m i : ℕ) (hi : 0 < i) (h : product n i=m*i) :
    ∃ j, j ≤ i ∧ j%2=1 ∧ product n j=m*j := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases odd : i%2=1
    · exact ⟨i,le_rfl,odd,h⟩
    · have e : i=2*(i/2) := by omega
      have eq : product n (i/2)=m*(i/2) := by
        conv at h => lhs; rw [e,product_even]
        calc
          product n (i/2) = (m*i)/2 := by omega
          _ = m*(i/2) := by conv_lhs => rw [e,Nat.mul_left_comm, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      obtain ⟨j,hj,ho,he⟩ := ih (i/2) (by omega) (by omega) eq
      exact ⟨j,by omega,ho,he⟩

/-- Search all remaining suffixes of at most the specified number of bits. -/
def possible (n m : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0,x,y => x==y
  | t+1,x,y =>
      ((x%2==y%2) && possible n m t (x/2) (y/2)) ||
      (((x ^^^ n)%2==(y+m)%2) && possible n m t ((x ^^^ n)/2) ((y+m)/2))

private theorem split_carry (x a y b : ℕ) (h : x ^^^ (2*a)=y+2*b) :
    x%2=y%2 ∧ x/2 ^^^ a=y/2+b := by
  constructor
  · have h' := congrArg (·%2) h
    simpa [Nat.xor_mod_two_eq,Nat.add_mod] using h'
  · have h' := congrArg (·/2) h
    simpa [Nat.xor_div_two,Nat.add_mul_div_left] using h'

theorem possible_of_suffix (n m t x y i : ℕ) (bound : i<2^t)
    (eq : x ^^^ product n i = y+m*i) : possible n m t x y=true := by
  induction t generalizing x y i with
  | zero =>
    have : i=0 := by simpa using bound
    subst i; simpa [possible] using eq
  | succ t ih =>
    have small : i/2 < 2^t := by rw [pow_succ] at bound;omega
    by_cases eo : i%2=0
    · have e : i=2*(i/2) := by omega
      rw [e,product_even,Nat.mul_left_comm m 2] at eq
      obtain ⟨a,b⟩ := split_carry _ _ _ _ eq
      simp [possible,a,ih _ _ _ small b]
    · have e : i=2*(i/2)+1 := by omega
      rw [e,product_odd,←Nat.xor_assoc,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm m 2] at eq
      rw [show y+ (2*(m*(i/2))+m) = y+m+2*(m*(i/2)) by omega] at eq
      obtain ⟨a,b⟩ := split_carry _ _ _ _ eq
      simp [possible,a,ih _ _ _ small b]

theorem no_short_215 (i : ℕ) (hi : 0 < i) (hb : i≤239^3) : product 239 i≠215*i := by
  intro h
  obtain ⟨j,hj,ho,he⟩ := odd_representative 239 215 i hi h
  have e : j=2*(j/2)+1 := by omega
  have q : 239 ^^^ (2*product 239 (j/2))=215+2*(215*(j/2)) := by
    conv at he => lhs;rw [e,product_odd]
    omega
  have res := (split_carry _ _ _ _ q).2
  have no : possible 239 215 23 119 107=false := by decide
  have yes := possible_of_suffix 239 215 23 119 107 (j/2) (by norm_num at hb ⊢;omega) res
  rw [no] at yes
  contradiction

theorem witness : product 239 302775165=215*302775165 := by decide

end Conjectures.Carryless

/-! # A391736: a quotient missed by the cubic search cutoff

The odd multiplier 302775165 realizes quotient 215 in row 239. The binary
carry test rules out that quotient through 239³. Quotient 239 itself and
every quotient counted by A115861 also occur in the row.
-/

namespace Conjectures.Carryless
open Set




private theorem xor_le_sum (x y : ℕ) : x ^^^ y ≤ x+y := by
  induction h : x+y using Nat.strong_induction_on generalizing x y with
  | h s ih =>
    by_cases hs : s=0
    · have hx : x=0 := by omega
      simp [hx];omega
    · have small : x/2+y/2<s := by omega
      have hh := ih _ small (x/2) (y/2) rfl
      have hd := Nat.xor_div_two (a:=x) (b:=y)
      have hm := Nat.xor_mod_two_eq (m:=x) (n:=y)
      omega

theorem product_le (n i : ℕ) : product n i ≤ n*i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases h0 : i=0
    · simp [h0]
    have hh := ih (i/2) (by omega)
    by_cases even : i%2=0
    · have he : i=2*(i/2) := by omega
      conv_lhs => rw [he,product_even]
      calc
        2 * product n (i/2) ≤ 2*(n*(i/2)) := by omega
        _ = n*i := by conv_rhs => rw [he,Nat.mul_left_comm]
    · have he : i=2*(i/2)+1 := by omega
      conv_lhs => rw [he,product_odd]
      calc
        _ ≤ n+2*product n (i/2) := xor_le_sum _ _
        _ ≤ n+2*(n*(i/2)) := by omega
        _ = n*i := by
          conv_rhs => rw [he,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm]
          omega

theorem finite_row (n : ℕ) : (row n).Finite := by
  apply (finite_Iic n).subset
  rintro m ⟨i,hi,he⟩
  have hp := product_le n i
  rw [he] at hp
  exact Nat.le_of_mul_le_mul_right hp (by omega)

theorem bounded_subset (n : ℕ) : bounded n ⊆ row n := by
  rintro m ⟨_,_,i,hi,_,he⟩
  obtain ⟨j,_,ho,eq⟩ := odd_representative n m i hi he
  exact ⟨j,ho,eq⟩

theorem counterexample : 1+(bounded 239).ncard < (row 239).ncard := by
  have fs := finite_row 239
  have fb := fs.subset (bounded_subset 239)
  have h239 : 239 ∈ row 239 := ⟨1,by decide,by decide⟩
  have h215 : 215 ∈ row 239 := ⟨302775165,by decide,witness⟩
  have n239 : 239 ∉ bounded 239 := fun h => (lt_irrefl _) h.2.1
  have n215 : 215 ∉ bounded 239 := by
    rintro ⟨_,_,i,hi,hb,h⟩
    exact no_short_215 i hi hb h
  have more : insert 215 (insert 239 (bounded 239)) ⊆ row 239 :=
    insert_subset h215 (insert_subset h239 (bounded_subset 239))
  have count := Set.ncard_le_ncard more fs
  have fresh : 215 ∉ insert 239 (bounded 239) := by simpa using n215
  rw [Set.ncard_insert_of_notMem fresh (fb.insert 239),Set.ncard_insert_of_notMem n239 fb] at count
  omega

theorem disproof : ¬ (∀ n : ℕ, 0 < n → (row n).ncard=1+(bounded n).ncard) := by
  intro h; have := h 239 (by decide); have := counterexample;omega

end Conjectures.Carryless

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a391736.main) := Conjectures.Carryless.disproof
