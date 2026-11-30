import OMAStatements.S_mo_437509
import Mathlib

/-!
# The binary complement and reversal formula for A347205

Source: https://mathoverflow.net/questions/437509.
Statement formalization by @Aryan-Poonacha, PR #118468. Proof by @NOELOO6.
The prefix sum and shift lemmas adapt the catalogue proof of A358631.
-/

/-! The prefix-sum and shift lemmas are adapted from the catalogue proof of A358631. -/

namespace OMA.S_mo_437509
open Finset

def partialSum (f : ℕ → ℚ) (x : ℕ) := ∑ j∈range (x+1), f j
def process : List Bool → (ℕ → ℚ) → ℕ → ℚ
  | [], f => f
  | true::v, f => process v (partialSum f)
  | false::v, f => process v (fun x => f (x+1))

lemma process_append (u v : List Bool) (f : ℕ → ℚ) : process (u++v) f = process v (process u f) := by
  induction u generalizing f with
  | nil => rfl
  | cons b u ih => cases b <;> simp [process, ih]

lemma process_add (w : List Bool) (f h : ℕ → ℚ) :
    process w (fun x => f x+h x) = fun x => process w f x+process w h x := by
  induction w generalizing f h with
  | nil => rfl
  | cons b w ih =>
    cases b
    · exact ih _ _
    · simp only [process]
      rw [show partialSum (fun x => f x+h x) = fun x => partialSum f x+partialSum h x by
        funext x;simp [partialSum, Finset.sum_add_distrib]]
      exact ih _ _

lemma process_scale (w : List Bool) (c : ℚ) (f : ℕ → ℚ) :
    process w (fun x => c*f x) = fun x => c*process w f x := by
  induction w generalizing f with
  | nil => rfl
  | cons b w ih =>
    cases b
    · exact ih _
    · simp only [process]
      rw [show partialSum (fun x => c*f x) = fun x => c*partialSum f x by
        funext x;simp [partialSum, Finset.mul_sum]]
      exact ih _

lemma process_zeros (r : ℕ) (f : ℕ → ℚ) :
    process (List.replicate r false) f = fun x => f (x+r) := by
  induction r generalizing f with
  | zero => simp [process]
  | succ r ih => rw [List.replicate_succ, process, ih];simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-- Two binomial polynomials related by shifting and taking partial sums. -/
def H (a x : ℕ) : ℚ := (x+a).choose a
def J (a x : ℕ) : ℚ := (x+a).choose (a+1)

lemma partial_H (a : ℕ) : partialSum (H a) = H (a+1) := by
  funext x;induction x with
  | zero => simp [H, partialSum]
  | succ x ih =>
    change (∑ j∈range (x+1+1), H a j) = _
    rw [Finset.sum_range_succ, show (∑ j∈range (x+1), H a j) = H (a+1) x from ih]
    simp only [H, show x+1+(a+1) = (x+(a+1))+1 by omega, Nat.choose_succ_succ, Nat.cast_add]
    simp only [show x+1+a = x+(a+1) by omega];ring

lemma partial_J (a : ℕ) : partialSum (J a) = J (a+1) := by
  funext x;induction x with
  | zero => simp [J, partialSum]
  | succ x ih =>
    change (∑ j∈range (x+1+1), J a j) = _
    rw [Finset.sum_range_succ, show (∑ j∈range (x+1), J a j) = J (a+1) x from ih]
    simp only [J, show x+1+(a+1) = (x+(a+1))+1 by omega, Nat.choose_succ_succ, Nat.cast_add]
    simp only [show x+1+a = x+(a+1) by omega];ring

lemma shifted_J (a : ℕ) : (fun x => J a (x+1)) = H (a+1) := by
  funext x;unfold J H;rw [show x+1+a = x+(a+1) by omega]

lemma fill_process (w : List Bool) (hw : false∈w) (a : ℕ) :
    process w (J a) = process (fillRun w) (H a) := by
  induction w generalizing a with
  | nil => simp at hw
  | cons b w ih =>
    cases b
    · simp [process, fillRun, shifted_J, partial_H]
    · simp only [process, fillRun, partial_J, partial_H];apply ih;simp_all

lemma ones_process (w : List Bool) (hw : false∉w) (a : ℕ) :
    process w (J a) = J (a+w.length) ∧ process w (H a) = H (a+w.length) := by
  induction w generalizing a with
  | nil => simp [process]
  | cons b w ih =>
    cases b
    · simp at hw
    · simp only [process, partial_J, partial_H, List.length_cons]
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (by simpa using hw) (a+1)

lemma H_zero : H 0 = fun _ => 1 := by funext x;simp [H]
lemma J_zero : J 0 = fun x : ℕ => (x:ℚ) := by funext x;simp [J]

lemma J_ratio (a x : ℕ) : (a+1:ℚ)*J a x = x*H a x := by
  have h := Nat.choose_succ_right_eq (x+a) a
  unfold J H
  push_cast [show x+a-a = x by omega] at *
  rw [mul_comm, mul_comm (x:ℚ)];exact_mod_cast h


end OMA.S_mo_437509

namespace OMA.S_mo_437509

open Finset

lemma process_zero (w : List Bool) : process w (fun _ => 0) = fun _ => 0 := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b
    · exact ih
    · have hz : partialSum (fun _ => 0) = fun _ => 0 := by funext x; simp [partialSum]
      simpa only [process, hz] using ih

lemma process_sum (w : List Bool) {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℚ) :
    process w (fun x => ∑ i ∈ s, f i x) = fun x => ∑ i ∈ s, process w (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using process_zero w
  | insert i s hi ih => simp only [Finset.sum_insert hi]; rw [process_add, ih]

lemma H_symm (a x : ℕ) : H a x = H x a := by
  unfold H
  rw [Nat.add_comm x a]
  congr 1
  simpa using (Nat.choose_symm (n := a+x) (k := x) (by omega))

lemma H_shift_sum (a x : ℕ) : H a (x+1) = ∑ i ∈ range (a+1), H i x := by
  rw [H_symm, ←partial_H, partialSum]
  apply Finset.sum_congr rfl
  intro i _
  exact H_symm _ _

/-- Reversing a word and interchanging zero with one transposes its binomial kernel. -/
theorem transpose (w : List Bool) (a x : ℕ) :
    process (w.map (!·)).reverse (H a) x = process w (H x) a := by
  induction w generalizing a x with
  | nil => exact H_symm a x
  | cons b w ih =>
    cases b
    · simp only [List.map_cons, Bool.not_false, List.reverse_cons, process_append, process]
      change (∑ j ∈ range (x+1), process (w.map (!·)).reverse (H a) j) =
        process w (fun z => H x (z+1)) a
      simp only [ih, H_shift_sum, process_sum]
    · simp only [List.map_cons, Bool.not_true, List.reverse_cons, process_append, process,
        partial_H]
      exact ih a (x+1)

def back (w : List Bool) := process w.reverse (fun _ => 1)

@[simp] lemma back_nil (x : ℕ) : back [] x = 1 := rfl

lemma back_one (w : List Bool) : back (true::w) = partialSum (back w) := by
  simp [back, List.reverse_cons, process_append, process]
lemma back_zero (w : List Bool) : back (false::w) = fun x => back w (x+1) := by
  simp [back, List.reverse_cons, process_append, process]

lemma back_diff (w : List Bool) (x : ℕ) :
    back w (x+1) = back w x + (if true ∈ w then back (clearFirst w) x else 0) := by
  induction w generalizing x with
  | nil => simp
  | cons b w ih =>
    cases b
    · simpa only [List.mem_cons, (show (true = false) = False by decide), false_or, back_zero, clearFirst] using ih (x+1)
    · simp [back_one, clearFirst, back_zero, partialSum, sum_range_succ (n:=x+1)]

lemma clear_length (w : List Bool) : (clearFirst w).length = w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [clearFirst, ih]

theorem aBits_correct (d : ℕ) (w : List Bool) (hw : w.length ≤ d) :
    (aBits d w : ℚ) = back w 0 := by
  induction d generalizing w with
  | zero => have : w = [] := List.length_eq_zero_iff.mp (by omega); subst w; rfl
  | succ d ih =>
    cases w with
    | nil => rfl
    | cons b w =>
      have hw' : w.length ≤ d := by simpa using hw
      cases b
      · rw [aBits, Nat.cast_add, ih w hw', back_zero]
        change _ = back w (0+1)
        rw [back_diff w 0]
        split_ifs with h
        · rw [ih _ (by simpa [clear_length] using hw')]
        · simp
      · rw [aBits, ih w hw', back_one]
        simp [partialSum]

lemma process_initial_ones (m : ℕ) : process (List.replicate m true) (fun _=>1) = H m := by
  induction m with
  | zero => exact H_zero.symm
  | succ m ih =>
    rw [List.replicate_succ', process_append, ih]
    exact partial_H m

/-- The low-first encoding from the question is the transpose of a row evaluation. -/
theorem encoded_value (w : List Bool) (m : ℕ) :
    let z := w.map (!·) ++ [false] ++ List.replicate m true
    (aBits z.length z : ℚ) = process (w++[true]) (fun _=>1) m := by
  dsimp only
  rw [aBits_correct _ _ (by rfl), back]
  simp only [List.reverse_append, List.reverse_replicate, List.reverse_cons, List.reverse_nil,
    List.nil_append, ←List.append_assoc, process_append, process_initial_ones, process]
  change process (w.map (!·)).reverse (fun x => H m (x+1)) 0 =
    ∑ i ∈ range (m+1), process w (fun _=>1) i
  simp only [H_shift_sum, process_sum, transpose, H_zero]

end OMA.S_mo_437509

namespace OMA.S_mo_437509
open Finset Polynomial

/-- Evaluate the coefficient list read from its prescribed highest degree downwards. -/
def backwards : ℕ → Polynomial ℕ → ℚ → ℚ
  | 0, p, _ => p.coeff 0
  | n+1, p, x => (p.coeff (n+1) : ℚ) + x * backwards n p x

lemma backwards_add (n : ℕ) (p q : Polynomial ℕ) (x : ℚ) :
    backwards n (p+q) x = backwards n p x + backwards n q x := by
  induction n with
  | zero => simp [backwards]
  | succ n ih => simp [backwards, ih]; ring

lemma cxp_succ (c : ℕ) (p : Polynomial ℕ) (k : ℕ) :
    (C c * X * p).coeff (k+1) = c * p.coeff k := by
  rw [mul_assoc, coeff_C_mul]
  simp

lemma backwards_cxp (n c : ℕ) (p : Polynomial ℕ) (x : ℚ) :
    backwards (n+1) (C c * X * p) x = c * backwards n p x := by
  induction n with
  | zero => simp [backwards, cxp_succ, mul_assoc, coeff_C_mul]
  | succ n ih =>
    rw [backwards, cxp_succ, Nat.cast_mul, ih, backwards]
    ring

lemma normal_split (v : List Bool) :
    ∃ g u, v = List.replicate g false ++ u ∧ (u = [] ∨ ∃ t, u = true::t) := by
  induction v with
  | nil => exact ⟨0,[],rfl,Or.inl rfl⟩
  | cons b v ih =>
    cases b
    · obtain ⟨g,u,he,hn⟩ := ih
      exact ⟨g+1,u,by rw [he, List.replicate_succ, List.cons_append],hn⟩
    · exact ⟨0,true::v,rfl,Or.inr ⟨v,rfl⟩⟩

lemma prefix_length (g : ℕ) (u : List Bool) (h : u = [] ∨ ∃ t, u = true::t) :
    ((List.replicate g false ++ u).takeWhile (!·)).length = g := by
  induction g with
  | zero => rcases h with rfl|⟨t,rfl⟩ <;> simp
  | succ g ih =>
    rw [List.replicate_succ, List.cons_append]
    change ((List.replicate g false ++ u).takeWhile (!·)).length + 1 = g+1
    rw [ih]

lemma fill_prefix (g : ℕ) (u : List Bool) (h : u = [] ∨ ∃ t, u = true::t) :
    fill (List.replicate g false ++ u) = List.replicate g false ++ fillRun u := by
  induction g with
  | zero => rcases h with rfl|⟨t,rfl⟩ <;> rfl
  | succ g ih => simp [List.replicate_succ, fill, ih]

@[simp] lemma fillRun_length (u : List Bool) : (fillRun u).length = u.length := by
  induction u with
  | nil => rfl
  | cons b u ih => cases b <;> simp [fillRun, ih]

@[simp] lemma fill_length (v : List Bool) : (fill v).length = v.length := by
  induction v with
  | nil => rfl
  | cons b v ih => cases b <;> simp [fill, ih]

lemma fillRun_count (u : List Bool) (h : false ∈ u) :
    (fillRun u).count true = u.count true+1 := by
  induction u with
  | nil => simp at h
  | cons b u ih => cases b <;> simp_all [fillRun, List.count_cons]

lemma fillRun_same (u : List Bool) (h : false ∉ u) : fillRun u = u := by
  induction u with
  | nil => rfl
  | cons b u ih => cases b <;> simp_all [fillRun]

lemma fill_count_le (v : List Bool) : (fill v).count true ≤ v.count true+1 := by
  obtain ⟨g,u,rfl,hn⟩ := normal_split v
  rw [fill_prefix _ _ hn]
  by_cases h : false ∈ u
  · simp [List.count_replicate, fillRun_count u h]
  · simp [List.count_replicate, fillRun_same u h]

lemma row_coeff_high (d : ℕ) (v : List Bool) (hv : v.length ≤ d)
    (k : ℕ) (hk : v.count true+1 < k) : (row d v).coeff k = 0 := by
  induction d generalizing v k with
  | zero =>
    have : v = [] := List.length_eq_zero_iff.mp (by omega)
    subst v
    simp at hk
    simp [row, coeff_one, coeff_X, show k ≠ 0 by omega, show k ≠ 1 by omega, show 1 ≠ k by omega]
  | succ d ih =>
    cases v with
    | nil =>
      simp at hk
      simp [row, coeff_one, coeff_X, show k ≠ 0 by omega, show k ≠ 1 by omega, show 1 ≠ k by omega]
    | cons b v =>
      have hv' : v.length ≤ d := by simpa using hv
      cases b
      · apply ih _ hv' k
        simpa using hk
      · simp only [List.count_cons_self] at hk
        obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k≠0 by omega)
        have h1 := ih v hv' j (by omega)
        have h2 := ih (fill v) (by simpa using hv') (j+1) (by have := fill_count_le v; omega)
        simp only [row, coeff_add, cxp_succ, h1, h2, mul_zero, add_zero]

def wordValue (w : List Bool) (x : ℕ) := process (w++[true]) (fun _=>1) x

lemma value_zeros (g : ℕ) (u : List Bool) (x : ℕ) :
    wordValue (List.replicate g false ++ u) x = wordValue u x := by
  simp only [wordValue, List.append_assoc, process_append (List.replicate g false), process_zeros]

lemma value_step (g : ℕ) (u : List Bool) (x : ℕ) :
    wordValue (true :: (List.replicate g false ++ u)) x =
      process (u++[true]) (fun z : ℕ => (z:ℚ)) x + ((g:ℚ)+1)*wordValue u x := by
  simp only [wordValue, List.cons_append, process, List.append_assoc,
    process_append (List.replicate g false), process_zeros]
  have he : (fun z : ℕ => partialSum (fun _=>1) (z+g)) =
      fun z : ℕ => (z:ℚ) + ((g:ℚ)+1)*1 := by funext z; simp [partialSum]; ring
  rw [he, process_add, process_scale]

lemma value_filled (u : List Bool) (h : false ∈ u) (x : ℕ) :
    process (u++[true]) (fun z : ℕ => (z:ℚ)) x = wordValue (fillRun u) x := by
  rw [wordValue, process_append, process_append, ←J_zero, ←H_zero, fill_process u h 0]

lemma length_ones (u : List Bool) (h : false ∉ u) : u.length = u.count true := by
  induction u with
  | nil => rfl
  | cons b u ih => cases b <;> simp_all [List.count_cons]

lemma value_unfilled (u : List Bool) (h : false ∉ u) (x : ℕ) :
    ((u.count true:ℚ)+2)*process (u++[true]) (fun z : ℕ => (z:ℚ)) x =
      (x:ℚ)*wordValue u x := by
  have hh := ones_process (u++[true]) (by simp [h]) 0
  simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add,
    length_ones u h] at hh
  have he := J_ratio (u.count true+1) x
  rw [←hh.1, ←hh.2, J_zero, H_zero] at he
  unfold wordValue
  push_cast at he
  linear_combination he

end OMA.S_mo_437509

namespace OMA.S_mo_437509

/-- Value of a binary word whose least significant digit comes first. -/
def readLow : List Bool → ℕ
  | [] => 0
  | b::w => b.toNat + 2 * readLow w

lemma read_append (u v : List Bool) :
    readLow (u++v) = readLow u + 2^u.length * readLow v := by
  induction u with
  | nil => simp [readLow]
  | cons b u ih => simp only [List.cons_append, readLow, ih, List.length_cons, pow_succ]; ring

lemma read_ones (m : ℕ) : readLow (List.replicate m true)+1 = 2^m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [List.replicate_succ, readLow, pow_succ, ←ih]; simp; omega

lemma read_flip (u : List Bool) : readLow (u.map (!·)) + readLow u + 1 = 2^u.length := by
  induction u with
  | nil => rfl
  | cons b u ih => cases b <;> simp [readLow, pow_succ] <;> omega

@[simp] lemma lowBits_length (d n : ℕ) : (lowBits d n).length = d := by
  induction d generalizing n with
  | zero => rfl
  | succ d ih => simp [lowBits, ih]

theorem lowBits_value (d n : ℕ) : readLow (lowBits d n) + 2^d * (n/2^d) = n := by
  induction d generalizing n with
  | zero => simp [lowBits, readLow]
  | succ d ih =>
    have hh := ih (n/2)
    rw [Nat.div_div_eq_div_mul] at hh
    have hu : (decide (n%2=1)).toNat = n%2 := by
      by_cases he : n%2=1 <;> simp [he] <;> omega
    simp only [lowBits, readLow, hu, pow_succ]
    rw [Nat.mul_comm 2 (2^d)] at hh
    nlinarith [Nat.div_add_mod n 2]

/-- Reversal inside the dyadic block containing the positive argument. -/
def reverseBlock (n : ℕ) : ℕ := 3*2^n.log2-n-1

/-- The original arithmetic definition of g from MathOverflow 437509. -/
def gArg (n m : ℕ) :=
  2*(reverseBlock (n+2^(n.log2+1)) + 2^(n.log2+2)*(2^m-1))

/-- The formal statement's word z encodes precisely the original integer argument g(n,m). -/
theorem numeric_argument (n m : ℕ) (hn : 0 < n) :
    let w := true :: lowBits n.log2 n
    readLow (w.map (!·) ++ [false] ++ List.replicate (m+1) true) = gArg n m := by
  let b := n.log2
  let P := 2^b
  let w := true :: lowBits b n
  have hP : 0 < P := Nat.two_pow_pos _
  have hL : P ≤ n := (Nat.le_log2 hn.ne').mp (le_refl _)
  have hU : n < 2*P := by have h := Nat.lt_log2_self (n:=n); rw [pow_succ] at h; dsimp [P,b]; omega
  have hd : n/P = 1 := Nat.div_eq_of_lt_le (by simpa) (by omega)
  have hb : (n+2^(b+1)).log2 = b+1 := by
    apply (Nat.log2_eq_iff (by omega)).2
    dsimp only [P] at *
    simp only [pow_succ]
    omega
  have hl : w.length = b+1 := by simp [w]
  have htail := lowBits_value b n
  change readLow (lowBits b n)+P*(n/P)=n at htail
  rw [hd, Nat.mul_one] at htail
  have hw : readLow w = 1+2*readLow (lowBits b n) := rfl
  have hf := read_flip w
  rw [hl, pow_succ] at hf
  have hones := read_ones (m+1)
  rw [pow_succ] at hones
  have hm : 1 ≤ 2^m := Nat.two_pow_pos _
  change readLow (w.map (!·) ++ [false] ++ List.replicate (m+1) true) =
    2*(reverseBlock (n+2^(b+1))+2^(b+2)*(2^m-1))
  simp only [read_append, List.length_append, List.length_map, List.length_cons, List.length_nil,
    hl, readLow, Bool.toNat_false, Nat.mul_zero, Nat.zero_add, Nat.add_zero,
    reverseBlock, hb, pow_succ]
  rw [show (n + 2^b*2).log2 = b+1 by simpa [pow_succ] using hb, pow_succ]
  change readLow (w.map (!·)) + P*2*2 * readLow (List.replicate (m+1) true) =
    2*(3*(P*2)-(n+P*2)-1 + P*2*2*(2^m-1))
  have hsub : 3*(P*2)-(n+P*2)-1+ (n+P*2)+1 = 3*(P*2) := by omega
  have hpow : 2^m-1+1 = 2^m := by omega
  change readLow (w.map (!·)) + readLow w +1 = P*2 at hf
  nlinarith [congrArg (fun t : ℕ => P*t) hones, congrArg (fun t : ℕ => P*t) hpow]

end OMA.S_mo_437509

namespace OMA.S_mo_437509

lemma read_no_one (w : List Bool) (hw : true ∉ w) : readLow w = 0 := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp_all [readLow]

/-- Erasing the least significant one subtracts precisely the corresponding power of two. -/
lemma first_one_value (w : List Bool) (hw : true ∈ w) :
    ∃ j k : ℕ, readLow w = 2^j*(2*k+1) ∧ readLow (clearFirst w) = 2^j*(2*k) := by
  induction w with
  | nil => simp at hw
  | cons b w ih =>
    cases b
    · obtain ⟨j,k,h,h'⟩ := ih (by simpa using hw)
      exact ⟨j+1,k,by simp [readLow,h,pow_succ];ring,by simp [readLow,clearFirst,h',pow_succ];ring⟩
    · exact ⟨0,readLow w,by simp [readLow,Nat.add_comm],by simp [readLow,clearFirst]⟩

/-- The bit recurrence evaluates the original integer sequence on every binary representation. -/
theorem integer_sequence (a : ℕ → ℕ) (h0 : a 0 = 1) (ho : ∀ k, a (2*k+1)=a k)
    (he : ∀ j k : ℕ, a (2*(2^j*(2*k+1))) = a (2^j*(2*k+1)) + a (2^j*(2*k)))
    (d : ℕ) (w : List Bool) (hw : w.length ≤ d) : a (readLow w) = aBits d w := by
  induction d generalizing w with
  | zero =>
    have : w = [] := List.length_eq_zero_iff.mp (by omega)
    subst w; exact h0
  | succ d ih =>
    cases w with
    | nil => exact h0
    | cons b w =>
      have hlen : w.length ≤ d := by simpa using hw
      cases b
      · by_cases h : true ∈ w
        · obtain ⟨j,k,hv,hc⟩ := first_one_value w h
          simp only [readLow,Bool.toNat_false,Nat.zero_add,aBits,if_pos h]
          rw [←ih w hlen,←ih (clearFirst w) (by simpa [clear_length] using hlen),hv,hc,he]
        · simp only [readLow,Bool.toNat_false,Nat.zero_add,aBits,if_neg h,Nat.add_zero]
          rw [←ih w hlen,read_no_one w h,Nat.mul_zero]
      · change a (1+2*readLow w) = aBits d w
        rw [Nat.add_comm,ho,ih w hlen]

end OMA.S_mo_437509

namespace OMA.S_mo_437509

open Finset Polynomial

lemma value_nil (x : ℕ) : wordValue [] x = (x:ℚ)+1 := by
  simp [wordValue, process, partialSum]

lemma row_nil (d : ℕ) : row d [] = 1 + X := by cases d <;> rfl

lemma backwards_base (x : ℕ) : backwards 1 (1+X) (x:ℚ) =
    (Nat.factorial 1:ℚ) * wordValue [] x := by
  simp [backwards, value_nil, coeff_one, coeff_X]; ring

lemma value_zero_cons (w : List Bool) (x : ℕ) :
    wordValue (false::w) x = wordValue w x := rfl

/-- A value of the reversed row polynomial is a factorial times an iterated prefix sum. -/
theorem row_value (d : ℕ) (w : List Bool) (hw : w.length ≤ d) (x : ℕ) :
    backwards (w.count true+1) (row d w) (x:ℚ) =
      ((w.count true+1).factorial:ℚ) * wordValue w x := by
  induction d generalizing w with
  | zero =>
    have : w = [] := List.length_eq_zero_iff.mp (by omega)
    subst w
    simpa only [row_nil, List.count_nil, Nat.zero_add] using backwards_base x
  | succ d ih =>
    cases w with
    | nil => simpa only [row_nil, List.count_nil, Nat.zero_add] using backwards_base x
    | cons b v =>
      have hv : v.length ≤ d := by simpa using hw
      cases b
      · simpa [row, value_zero_cons, List.count_cons] using ih v hv
      · obtain ⟨g,u,rfl,hu⟩ := normal_split v
        let v := List.replicate g false ++ u
        let r := u.count true
        have hc : v.count true = r := by simp [v, r, List.count_replicate]
        have hcp : (v.takeWhile (!·)).length = g := prefix_length g u hu
        have hfill : fill v = List.replicate g false ++ fillRun u := fill_prefix g u hu
        have hh := ih v hv
        rw [hc, value_zeros] at hh
        simp only [List.count_cons_self, row]
        change backwards (v.count true+1+1) (C ((v.count true+2)*((v.takeWhile (!·)).length+1)) *
          X * row d v + row d (fill v)) (x:ℚ) = ((v.count true+1+1).factorial:ℚ) * _
        rw [hc, hcp, backwards_add, backwards_cxp, hh, value_step]
        have hi := ih (fill v) (by rw [fill_length]; exact hv)
        by_cases h : false ∈ u
        · have hf : (fill v).count true = r+1 := by
            simp [hfill, r, List.count_replicate, fillRun_count u h]
          rw [hf, hfill, value_zeros] at hi
          rw [hfill, hi, value_filled u h x, Nat.factorial_succ (r+1)]
          push_cast
          ring
        · have hs : fill v = v := by rw [hfill, fillRun_same u h]
          rw [hs, backwards, row_coeff_high d v hv (r+1+1) (by omega), Nat.cast_zero, zero_add,
            hh, Nat.factorial_succ (r+1)]
          have hr := value_unfilled u h x
          change ((r:ℚ)+2)*_ = _ at hr
          push_cast
          linear_combination -((r+1).factorial:ℚ) * hr

theorem backwards_sum (d : ℕ) (p : Polynomial ℕ) (x : ℚ) :
    backwards d p x = ∑ i ∈ range (d+1), x^i * (p.coeff (d-i):ℚ) := by
  induction d with
  | zero => simp [backwards]
  | succ d ih =>
    rw [backwards, ih, Finset.mul_sum, sum_range_succ' (n:=d+1)]
    simp only [Nat.succ_sub_succ_eq_sub, pow_succ, pow_zero, one_mul, Nat.sub_zero]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    ring

theorem polynomial_formula (w : List Bool) (m : ℕ) :
    let z := w.map (!·) ++ [false] ++ List.replicate (m+1) true
    let r := w.count true
    (aBits z.length z : ℚ) = (1 / (Nat.factorial (r+1):ℚ)) *
      (∑ k ∈ Icc 1 (r+2), ((m+1:ℕ):ℚ)^(k-1) *
        ((row w.length w).coeff (r+2-k):ℚ)) := by
  dsimp only
  rw [encoded_value]
  change wordValue w (m+1) = _
  have hv := row_value w.length w (le_refl _) (m+1)
  rw [backwards_sum] at hv
  rw [←Finset.Ico_succ_right_eq_Icc, sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel, Nat.succ_sub_one, Nat.add_sub_add_right, Nat.one_add,
    Nat.succ_sub_succ_eq_sub] at *
  have hn : ((w.count true+1).factorial:ℚ) ≠ 0 := by positivity
  field_simp
  first | exact hv.symm | simpa [mul_comm, Nat.add_assoc] using hv.symm

end OMA.S_mo_437509

namespace OMA.S_mo_437509
open scoped BigOperators

theorem closed_form : ∀ n m : ℕ, 0 < n →
    let w := true :: lowBits (Nat.log2 n) n
    let z := w.map (fun b => !b) ++ [false] ++ List.replicate (m + 1) true
    let r := w.count true
    (aBits z.length z : ℚ) = (1 / (Nat.factorial (r + 1) : ℚ)) *
      (∑ k ∈ Finset.Icc 1 (r + 2),
        ((m + 1 : ℕ) : ℚ) ^ (k - 1) * ((row w.length w).coeff (r + 2 - k) : ℚ)) := by
  intro n m _
  exact polynomial_formula (true :: lowBits (Nat.log2 n) n) m


/-- The closed form at the integer g(n,m) for any sequence satisfying the source recurrence. -/
theorem arithmetic_formula (a : ℕ → ℕ) (h0 : a 0 = 1) (ho : ∀ k, a (2*k+1)=a k)
    (he : ∀ j k : ℕ, a (2*(2^j*(2*k+1))) = a (2^j*(2*k+1)) + a (2^j*(2*k)))
    (n m : ℕ) (hn : 0<n) :
    let w := true :: lowBits n.log2 n
    let r := w.count true
    (a (gArg n m) : ℚ) = (1 / (Nat.factorial (r+1) : ℚ)) *
      (∑ k ∈ Finset.Icc 1 (r+2), ((m+1:ℕ):ℚ)^(k-1)*((row w.length w).coeff (r+2-k):ℚ)) := by
  dsimp only
  rw [←numeric_argument n m hn, integer_sequence a h0 ho he _ _ (le_refl _)]
  exact closed_form n m hn

end OMA.S_mo_437509

theorem OMA.solution : type_of% @OMA.S_mo_437509.main := OMA.S_mo_437509.closed_form
