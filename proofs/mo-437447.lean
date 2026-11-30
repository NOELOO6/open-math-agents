import OMAStatements.S_mo_437447
import Mathlib

namespace Original437447

/-- A002720: `a(n) = ∑_{k=0}^{n} k! * C(n,k)^2`. -/
def a (n : ℕ) : ℕ := ∑ k ∈ Finset.range (n + 1), k.factorial * (n.choose k) ^ 2

/-- A000120: the number of `1`s in the binary expansion of `n`. -/
def wt (n : ℕ) : ℕ := (Nat.digits 2 n).sum

/-- `ℓ(n) = ⌊log₂ n⌋`. -/
def ell (n : ℕ) : ℕ := Nat.log 2 n

/-- `f(n) = n - 2^ℓ(n)`. -/
def f (n : ℕ) : ℕ := n - 2 ^ ell n

/-- `g(2^k) = k`, otherwise `g(n) = g(⌊n/2⌋)`. The value at `0` is a junk value. -/
def g (n : ℕ) : ℕ :=
  if hn : n = 0 then 0
  else if n = 2 ^ Nat.log 2 n then Nat.log 2 n
  else g (n / 2)
termination_by n
decreasing_by omega

/-- `h(2^k - 1) = 0`, otherwise `h(n) = h(⌊n/2⌋) + 1`. Note that `0 = 2^0 - 1`. -/
def h (n : ℕ) : ℕ :=
  if hn : n = 0 then 0
  else if n = 2 ^ Nat.size n - 1 then 0
  else h (n / 2) + 1
termination_by n
decreasing_by omega

/-- `s(n) = n + [h(n) > 0] 2^(h(n) - 1)`. -/
def s (n : ℕ) : ℕ := n + if 0 < h n then 2 ^ (h n - 1) else 0

/-- The recursion for `T(n,k)`, with a fuel argument as the first parameter. -/
def TAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel + 1, n, k =>
    if k = 0 then 0
    else if n = 0 then (if k ≤ 2 then 1 else 0)
    else if k = 1 then 1
    else (wt (f n) + 2) * (g n + 1) * TAux fuel (f n) (k - 1) + TAux fuel (s (f n)) k

/-- The integer coefficients `T(n,k)`. -/
def T (n k : ℕ) : ℕ := TAux (n + 1) n k
end Original437447


/-! # The binary coefficient total counts partial permutations
Source: MathOverflow 437447, Mikhail Kurkov. Statement by @max-otc.
Proof by @NOELOO6. The partial-sum operators, first-kind table, and
matching identities used below are selected from the catalogue proofs of
A358612, A357990, A373183, and A358631 (commit fcb85ab). The new lemmas
identify the source digit operations, prove fuel adequacy and row reversal,
and identify the block count with (n+1) times the number of partial permutations.
-/

namespace Conjectures.BinaryStirling
open Polynomial Finset 
noncomputable section
def wt (n : ℕ) : ℕ := (Nat.digits 2 n).count 1

def T : ℕ → ℕ → ℚ
  | _, 0 => 0
  | n, k + 1 =>
    if h : n = 0 ∨ k = 0 then
      (if n = 0 ∧ k + 1 < 3 then 1 else 0) + (if k = 0 ∧ 0 < n then 1 else 0)
    else
      (k + 1) * T (n / 2) (k + 1) + T (n / 2) k -
        (if n % 2 = 0 then (T n k + T (n / 2) k) / k else 0)
termination_by n k => (n, k)
decreasing_by
  all_goals simp_wf
  all_goals first
    | exact Prod.Lex.left _ _ (by omega)
    | exact Prod.Lex.right _ (by omega)

def word : ℕ → List Bool
  | 0 => []
  | n+1 => word ((n+1)/2) ++ [decide ((n+1)%2 = 1)]

private lemma word_step (n : ℕ) (hn : 0 < n) :
    word n = word (n/2)++[decide (n%2 = 1)] := by cases n <;> simp_all [word]

def coefficients (w : List Bool) : ℕ → ℚ :=
  w.foldl (fun f b i => (i:ℚ)*f i+if b then (match i with | 0 => 0 | j+1 => f j) else 0)
    (fun i => if i = 1 then 1 else 0)

private abbrev B (n i : ℕ) := coefficients (word n) i

lemma wordNatBit (b : Bool) (n : ℕ) (hn : Nat.bit b n ≠ 0) :
    word (Nat.bit b n) = word n++[b] := by
  rw [word_step _ (Nat.pos_of_ne_zero hn)]
  cases b <;> simp [Nat.bit_val, show (2*n+1)/2 = n by omega]

lemma word_length (n : ℕ) : (word n).length = n.size := by
  induction n using Nat.binaryRec' with
  | zero => simp [word]
  | bit b n h ih =>
    have hn := Nat.bit_ne_zero_iff.mpr h
    rw [wordNatBit _ _ hn, Nat.size_bit hn, List.length_append, ih];rfl

lemma word_digit (n j : ℕ) (hj : j < (word n).length) :
    (word n)[j]?.getD false = n.testBit ((word n).length-1-j) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · simp [hn, word] at hj
    have hpos := Nat.pos_of_ne_zero hn
    let w := word (n/2)
    have hw := word_step n hpos
    rw [hw, List.length_append] at hj ⊢
    change j < w.length+1 at hj
    by_cases h : j < w.length
    · rw [List.getElem?_append_left h, ih (n/2) (by omega) h]
      rw [Nat.testBit_div_two];congr 1;change w.length-1-j+1 = w.length+1-1-j;omega
    · have he : j = w.length := by omega
      rw [List.getElem?_append_right (le_of_not_gt h)]
      simp [he, w, Nat.testBit_zero]
end
end Conjectures.BinaryStirling

namespace Conjectures.ExcedanceTable
open Polynomial Finset BinaryStirling
noncomputable section
def tail (n : ℕ) := n - 2 ^ n.log2

def gap (n : ℕ) := n.log2 - (tail n).size

lemma size_of_pos (n : ℕ) (hn : 0 < n) : n.size = n.log2 + 1 := by
  have hu := Nat.size_le.mpr (Nat.lt_log2_self (n:=n))
  have hl := Nat.lt_size.mpr ((Nat.le_log2 hn.ne').mp (le_refl n.log2))
  omega

private lemma word_value (n j : ℕ) (hj : j < n.size) :
    (word n)[j]? = some (n.testBit (n.size - 1 - j)) := by
  have hlen : j < (word n).length := by rwa [word_length]
  have hd := word_digit n j hlen
  rw [word_length] at hd
  rw [List.getElem?_eq_getElem hlen] at hd ⊢
  exact congrArg some hd

theorem word_prefix (r h : ℕ) (hh : h < 2^r) :
    word (2^r+h) = true :: (List.replicate (r-h.size) false ++ word h) := by
  let n := 2^r+h
  have hp : 0 < n := by dsimp [n];positivity
  have hlog : n.log2 = r := by
    have hl := (Nat.le_log2 hp.ne').mpr (show 2^r ≤ n by dsimp [n];omega)
    have hu := (Nat.log2_lt hp.ne').mpr (show n < 2^(r+1) by dsimp [n];rw [pow_succ];omega)
    omega
  have hs : n.size = r+1 := (size_of_pos n hp).trans (by rw [hlog])
  have hh' : h.size ≤ r := Nat.size_le.mpr hh
  change word n=_
  apply List.ext_getElem?
  intro j
  by_cases hj : j < n.size
  · rw [word_value n j hj,hs]
    cases j with
    | zero =>
      simp only [Nat.add_sub_cancel,Nat.sub_zero,List.getElem?_cons_zero]
      rw [←hlog,Nat.testBit_log2 hp.ne']
    | succ j =>
      rw [List.getElem?_cons_succ,show r+1-1-(j+1)=r-(j+1) by omega,
        show n.testBit (r-(j+1))=h.testBit (r-(j+1)) from
          Nat.testBit_two_pow_add_gt (by omega) h]
      by_cases hz : j < r-h.size
      · rw [List.getElem?_append_left (by simpa using hz),List.getElem?_replicate_of_lt hz,
          Nat.testBit_lt_two_pow (Nat.size_le.mp (by omega))]
      · rw [List.getElem?_append_right (by simp;omega),List.length_replicate,
          word_value h _ (by omega)]
        congr 2;omega
  · rw [List.getElem?_eq_none (by rw [word_length];omega),
      List.getElem?_eq_none (by simp [word_length];omega)]

lemma word_tail (n : ℕ) (hn : 0 < n) :
    word n = true :: (List.replicate (gap n) false ++ word (tail n)) := by
  have hl := (Nat.le_log2 hn.ne').mp (le_refl n.log2)
  have hu := Nat.lt_log2_self (n:=n)
  rw [pow_succ] at hu
  have he : 2^n.log2 + tail n=n := by unfold tail;omega
  simpa only [he,gap] using word_prefix n.log2 (tail n) (by unfold tail;omega)
end
end Conjectures.ExcedanceTable

namespace Conjectures.BinaryRows
open Polynomial Finset BinaryStirling ExcedanceTable
noncomputable section
noncomputable def D (P : ℚ[X]) := X * (P.comp (X + 1) - P)

noncomputable def act : List Bool → ℚ[X] → ℚ[X]
  | [], P => P
  | false :: w, P => act w (D P)
  | true :: w, P => act w (X * P)

noncomputable def row (n : ℕ) : ℚ[X] := act (word n) X

lemma weight_bits (n : ℕ) : (word n).count true = wt n := by
  induction n using Nat.binaryRec' with
  | zero => simp [word, wt]
  | bit b n h ih =>
    have hn := Nat.bit_ne_zero_iff.mpr h
    rw [wordNatBit b n hn, List.count_append, ih]
    unfold wt
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 2) hn]
    cases b <;> simp [Nat.bit_val, List.count_cons, show (2*n+1)/2 = n by omega]

noncomputable def d (n m j : ℕ) : ℚ :=
  if j = 0 then 0 else
  if hn : n = 0 then
    if j ≤ m then (Nat.stirlingFirst m (m-j+1):ℚ) else 0
  else
    (m+1:ℚ)^gap n * d (tail n) (m+1) j -
      (m:ℚ)^(gap n+1) * d (tail n) m (j-1)
termination_by n
decreasing_by all_goals exact Nat.sub_lt (Nat.pos_of_ne_zero hn) (Nat.two_pow_pos _)

def encode (w : List Bool) := w.foldl (fun n b => 2*n+b.toNat) 0

lemma encode_snoc (w : List Bool) (b : Bool) : encode (w++[b]) = 2*encode w+b.toNat := by
  simp [encode, List.foldl_append]

lemma standard_word (w : List Bool) :
    ∃ z, w = List.replicate z false ++ word (encode w) := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨0, by simp [word, encode]⟩
  | append_singleton w b ih =>
    obtain ⟨z, hz⟩ := ih
    by_cases hzero : Nat.bit b (encode w) = 0
    · have h : encode w = 0 ∧ b = false := by cases b <;> simpa [Nat.bit_val] using hzero
      rw [h.1] at hz
      simp only [word, List.append_nil] at hz
      exact ⟨z+1, by rw [encode_snoc, h.1, h.2];simp [word, List.replicate_succ', hz]⟩
    · refine ⟨z, ?_⟩
      rw [encode_snoc, show 2*encode w+b.toNat = Nat.bit b (encode w) from (Nat.bit_val ..).symm,
        wordNatBit _ _ hzero, ←List.append_assoc, ←hz]

lemma encode_word (n : ℕ) : encode (word n) = n := by
  induction n using Nat.binaryRec' with
  | zero => simp [word, encode]
  | bit b n h ih =>
    rw [wordNatBit b n (Nat.bit_ne_zero_iff.mpr h), encode_snoc, ih, Nat.bit_val]

lemma encode_append (w v : List Bool) :
    encode (w++v) = 2^v.length*encode w+encode v := by
  induction v using List.reverseRecOn with
  | nil => simp [encode]
  | append_singleton v b ih =>
    rw [←List.append_assoc, encode_snoc, ih, encode_snoc]
    simp [pow_succ];ring

private noncomputable def block (a : ℕ) (B : ℚ[X]) : ℕ → ℚ[X]
  | 0 => 0
  | r+1 => X*block a B r + (if r ≤ a then C (B.coeff (a+1-r))*X else 0)

noncomputable def e (k : ℕ) : ℕ → ℕ → ℚ
  | 0, _ => 0
  | r+1, 0 => 0
  | r+1, j+1 =>
    e k r (j+1)+e k r j+
      (if j < r+1 ∧ r+1-(j+1) ≤ wt k then
        (row (2*k)).coeff (wt k+1-(r+1-(j+1))) else 0)
end
end Conjectures.BinaryRows

namespace Conjectures.FirstKind
open Polynomial Finset BinaryStirling ExcedanceTable BinaryRows
noncomputable section
def partialSum (f : ℕ → ℚ) (x : ℕ) := ∑ j∈range (x+1), f j

def process : List Bool → (ℕ → ℚ) → ℕ → ℚ
  | [], f => f
  | true::v, f => process v (partialSum f)
  | false::v, f => process v (fun x => f (x+1))

def V (n : ℕ) := process (word n) (fun _ => 1)

lemma process_append (u v : List Bool) (f : ℕ → ℚ) : process (u++v) f = process v (process u f) := by
  induction u generalizing f with
  | nil => rfl
  | cons b u ih => cases b <;> simp [process, ih]

private lemma process_add (w : List Bool) (f h : ℕ → ℚ) :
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

private lemma process_scale (w : List Bool) (c : ℚ) (f : ℕ → ℚ) :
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

private lemma process_zeros (r : ℕ) (f : ℕ → ℚ) :
    process (List.replicate r false) f = fun x => f (x+r) := by
  induction r generalizing f with
  | zero => simp [process]
  | succ r ih => rw [List.replicate_succ, process, ih];simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

lemma V_even (n x : ℕ) : V (2*n) x = V n (x+1) := by
  by_cases hn : n = 0
  · simp [hn, V, word, process]
  have hw := wordNatBit false n (by simp [Nat.bit_val, hn])
  simpa [Nat.bit_val, V, process_append, process] using congrArg (fun w => process w (fun _=>1) x) hw

lemma V_odd (n x : ℕ) : V (2*n+1) x = partialSum (V n) x := by
  have hw := wordNatBit true n (by simp [Nat.bit_val])
  simpa [Nat.bit_val, V, process_append, process] using congrArg (fun w => process w (fun _=>1) x) hw

def fill : List Bool → List Bool
  | [] => []
  | true::v => true::fill v
  | false::v => true::v

def raised (n : ℕ) := encode (fill (word n))

private lemma fill_length (w : List Bool) : (fill w).length = w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [fill, ih]

private lemma encode_lt (w : List Bool) : encode w < 2^w.length := by
  induction w using List.reverseRecOn with
  | nil => decide
  | append_singleton w b ih => rw [encode_snoc, List.length_append];cases b <;> simp [pow_succ] <;> omega

private lemma raised_tail_lt (n : ℕ) (hn : 0 < n) : raised (tail n) < n := by
  have h := encode_lt (fill (word (tail n)))
  rw [fill_length, word_length] at h
  have hu := Nat.lt_log2_self (n:=n)
  rw [pow_succ] at hu
  have hl := (Nat.le_log2 hn.ne').mp (le_refl n.log2)
  have ht : tail n < 2^n.log2 := by unfold tail;omega
  exact lt_of_lt_of_le h ((Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.size_le.mpr ht)).trans hl)

private lemma raised_word (n : ℕ) : word (raised n) = fill (word n) := by
  by_cases hn : n = 0
  · simp [hn, raised, word, fill, encode]
  · have he := word_tail n (Nat.pos_of_ne_zero hn)
    obtain ⟨z, hz⟩ := standard_word (fill (word n))
    change _ = List.replicate z false++word (raised n) at hz
    cases z with
    | zero => simpa using hz.symm
    | succ z =>
      conv_lhs at hz => rw [he, fill]
      rw [List.replicate_succ, List.cons_append] at hz;simp at hz

private lemma fill_ones (w : List Bool) (h : false ∉ w) : fill w = w := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp_all [fill]

private lemma fill_count (w : List Bool) (h : false∈w) : (fill w).count true = w.count true+1 := by
  induction w with
  | nil => simp at h
  | cons b w ih => cases b <;> simp_all [fill, List.count_cons]

private def H (a x : ℕ) : ℚ := (x+a).choose a

private def J (a x : ℕ) : ℚ := (x+a).choose (a+1)

private lemma partial_H (a : ℕ) : partialSum (H a) = H (a+1) := by
  funext x;induction x with
  | zero => simp [H, partialSum]
  | succ x ih =>
    change (∑ j∈range (x+1+1), H a j) = _
    rw [Finset.sum_range_succ, show (∑ j∈range (x+1), H a j) = H (a+1) x from ih]
    simp only [H, show x+1+(a+1) = (x+(a+1))+1 by omega, Nat.choose_succ_succ, Nat.cast_add]
    simp only [show x+1+a = x+(a+1) by omega];ring

private lemma partial_J (a : ℕ) : partialSum (J a) = J (a+1) := by
  funext x;induction x with
  | zero => simp [J, partialSum]
  | succ x ih =>
    change (∑ j∈range (x+1+1), J a j) = _
    rw [Finset.sum_range_succ, show (∑ j∈range (x+1), J a j) = J (a+1) x from ih]
    simp only [J, show x+1+(a+1) = (x+(a+1))+1 by omega, Nat.choose_succ_succ, Nat.cast_add]
    simp only [show x+1+a = x+(a+1) by omega];ring

private lemma shifted_J (a : ℕ) : (fun x => J a (x+1)) = H (a+1) := by
  funext x;unfold J H;rw [show x+1+a = x+(a+1) by omega]

private lemma fill_process (w : List Bool) (hw : false∈w) (a : ℕ) :
    process w (J a) = process (fill w) (H a) := by
  induction w generalizing a with
  | nil => simp at hw
  | cons b w ih =>
    cases b
    · simp [process, fill, shifted_J, partial_H]
    · simp only [process, fill, partial_J, partial_H];apply ih;simp_all

private lemma ones_process (w : List Bool) (hw : false∉w) (a : ℕ) :
    process w (J a) = J (a+w.length) ∧ process w (H a) = H (a+w.length) := by
  induction w generalizing a with
  | nil => simp [process]
  | cons b w ih =>
    cases b
    · simp at hw
    · simp only [process, partial_J, partial_H, List.length_cons]
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (by simpa using hw) (a+1)

private lemma H_zero : H 0 = fun _ => 1 := by funext x;simp [H]

private lemma J_zero : J 0 = fun x : ℕ => (x:ℚ) := by funext x;simp [J]

private lemma J_ratio (a x : ℕ) : (a+1:ℚ)*J a x = x*H a x := by
  have h := Nat.choose_succ_right_eq (x+a) a
  unfold J H
  push_cast [show x+a-a = x by omega] at *
  rw [mul_comm, mul_comm (x:ℚ)];exact_mod_cast h

private lemma wt_drop (n : ℕ) (hn : 0 < n) : wt n = wt (tail n)+1 := by
  rw [←weight_bits, word_tail n hn];simp [List.count_replicate, weight_bits]

private lemma wt_raise (n : ℕ) (h : false∈word n) : wt (raised n) = wt n+1 := by
  rw [←weight_bits, raised_word, fill_count _ h, weight_bits]

private lemma raised_same (n : ℕ) (h : false∉word n) : raised n = n := by
  rw [raised, fill_ones _ h, encode_word]

private lemma length_of_ones (w : List Bool) (hw : false∉w) : w.length = w.count true := by
  induction w with
  | nil => simp
  | cons b w ih => cases b <;> simp_all [List.count_cons]

noncomputable def R (n : ℕ) : ℚ[X] :=
  if hn : n = 0 then X+1 else
    C (((wt (tail n):ℚ)+2)*((gap n:ℚ)+1))*R (tail n)+
      if false∈word (tail n) then R (raised (tail n)) else X*R (tail n)
termination_by n
decreasing_by all_goals first
  | exact raised_tail_lt n (Nat.pos_of_ne_zero hn)
  | exact Nat.sub_lt (Nat.pos_of_ne_zero hn) (Nat.two_pow_pos _)

private lemma stepV (n x : ℕ) (hn : 0 < n) :
    V (2*n+1) x = process (word (tail n)++[true]) (fun t => (t:ℚ)) x+
      ((gap n:ℚ)+1)*V (2*tail n+1) x := by
  have one (r : ℕ) : word (2*r+1) = word r++[true] := by
    simpa [Nat.bit_val] using wordNatBit true r (by simp [Nat.bit_val])
  simp only [V, one, word_tail n hn, List.cons_append, process, ←List.append_assoc]
  rw [List.append_assoc, process_append (List.replicate (gap n) false), process_zeros]
  have h : (fun x : ℕ => partialSum (fun _=>1) (x+gap n)) =
      fun x : ℕ => (x:ℚ)+((gap n:ℚ)+1)*1 := by funext x;simp [partialSum];ring
  rw [h, process_add, process_scale]

theorem R_eval (n x : ℕ) : (R n).eval (x:ℚ) = (wt n+1).factorial*V (2*n+1) x := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n;rw [R];simp [wt, V, word, process, partialSum]
    have hp := Nat.pos_of_ne_zero hn
    have ht : tail n < n := Nat.sub_lt hp (Nat.two_pow_pos _)
    have hr := raised_tail_lt n hp
    have one (r : ℕ) : word (2*r+1) = word r++[true] := by
      simpa [Nat.bit_val] using wordNatBit true r (by simp [Nat.bit_val])
    rw [R, dif_neg hn, eval_add, eval_mul, eval_C, ih _ ht, stepV _ _ hp, wt_drop _ hp,
      Nat.factorial_succ (wt (tail n)+1), Nat.cast_mul]
    by_cases hz : false∈word (tail n)
    · rw [if_pos hz, ih _ hr, wt_raise _ hz]
      have h : process (word (tail n)++[true]) (fun t => (t:ℚ)) x = V (2*raised (tail n)+1) x := by
        simp only [V, one, raised_word, process_append, ←J_zero, ←H_zero, fill_process _ hz]
      rw [h, Nat.factorial_succ (wt (tail n)+1), Nat.cast_mul];push_cast;ring
    · rw [if_neg hz, eval_mul, eval_X, ih _ ht]
      have ho := ones_process (word (tail n)++[true]) (by simpa using hz) 0
      have hl := length_of_ones (word (tail n)) hz
      simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add, hl, weight_bits] at ho
      have h := J_ratio (wt (tail n)+1) x
      rw [←ho.1, ←ho.2, J_zero, H_zero] at h
      have hv : process (word (tail n)++[true]) (fun _=>1) x = V (2*tail n+1) x := by rw [V, one]
      rw [hv] at h
      push_cast at *;linear_combination (Nat.factorial (wt (tail n)+1):ℚ)*(-h)

theorem R_degree (n : ℕ) : (R n).Monic ∧ (R n).natDegree = wt n+1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n = 0
    · subst n;rw [R];simp only [↓reduceDIte, wt, Nat.digits_zero, List.count_nil, Nat.zero_add]
      simpa using And.intro (monic_X_add_C (1:ℚ)) (natDegree_X_add_C (1:ℚ))
    have hp := Nat.pos_of_ne_zero hz
    have ht := ih (tail n) (Nat.sub_lt hp (Nat.two_pow_pos _))
    have hr := ih (raised (tail n)) (raised_tail_lt n hp)
    have add {B : ℚ[X]} (hm : B.Monic) (hd : B.natDegree = wt (tail n)+2) (c : ℚ) :
        (C c*R (tail n)+B).Monic ∧ (C c*R (tail n)+B).natDegree = wt n+1 := by
      have hlt : (C c*R (tail n)).natDegree < B.natDegree :=
        lt_of_le_of_lt (natDegree_C_mul_le ..) (by rw [ht.2, hd];omega)
      exact ⟨hm.add_of_right (degree_lt_degree hlt), by rw [natDegree_add_eq_right_of_natDegree_lt hlt, hd, wt_drop _ hp]⟩
    rw [R, dif_neg hz];split_ifs with he
    · apply add hr.1;rw [hr.2, wt_raise _ he]
    · apply add (monic_X.mul ht.1);rw [natDegree_X_mul ht.1.ne_zero, ht.2]

def P (n j : ℕ) : ℕ :=
  if hn : n = 0 then if j ≤ 2 then 1 else 0 else
  if j = 1 then 1 else
    (wt (tail n)+2)*P (tail n) (j-1)*(gap n+1)+P (raised (tail n)) j
termination_by n
decreasing_by all_goals first
  | exact raised_tail_lt n (Nat.pos_of_ne_zero hn)
  | exact Nat.sub_lt (Nat.pos_of_ne_zero hn) (Nat.two_pow_pos _)

def entry (n j : ℕ) := P n (wt n+3-j)

private lemma P_coeff (n j : ℕ) (hj : 0 < j) :
    (P n j:ℚ) = if j ≤ wt n+2 then (R n).coeff (wt n+2-j) else 0 := by
  induction n using Nat.strong_induction_on generalizing j with
  | h n ih =>
    by_cases hn : n = 0
    · subst n;rw [P, R];simp only [↓reduceDIte, wt, Nat.digits_zero, List.count_nil, Nat.zero_add]
      by_cases h : j ≤ 2
      · interval_cases j <;> norm_num [coeff_X, coeff_one] at *
      · simp [h]
    have hp := Nat.pos_of_ne_zero hn
    have ht : tail n < n := Nat.sub_lt hp (Nat.two_pow_pos _)
    have hr := raised_tail_lt n hp
    by_cases ho : j = 1
    · subst j;rw [P, dif_neg hn, if_pos rfl, if_pos (by omega)]
      rw [show wt n+2-1 = wt n+1 by omega, ←(R_degree n).2]
      exact (R_degree n).1.coeff_natDegree.symm
    have hleft := ih _ ht (j-1) (by omega)
    have hright := ih _ hr j hj
    rw [P, dif_neg hn, if_neg ho, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, hleft, hright, wt_drop _ hp]
    by_cases hz : false∈word (tail n)
    · rw [wt_raise _ hz]
      by_cases hjr : j ≤ wt (tail n)+1+2
      · rw [if_pos hjr, if_pos hjr, if_pos (by omega), R.eq_def n, dif_neg hn, if_pos hz, coeff_add, coeff_C_mul]
        rw [show wt (tail n)+2-(j-1) = wt (tail n)+1+2-j by omega];push_cast;ring
      · rw [if_neg hjr, if_neg hjr, if_neg (by omega)];ring
    · rw [raised_same _ hz]
      by_cases hjr : j ≤ wt (tail n)+1+2
      · rw [if_pos hjr, if_pos (show j-1 ≤ wt (tail n)+2 by omega), R.eq_def n, dif_neg hn, if_neg hz, coeff_add, coeff_C_mul]
        rw [show wt (tail n)+2-(j-1) = wt (tail n)+1+2-j by omega]
        by_cases hjp : j ≤ wt (tail n)+2
        · rw [if_pos hjp, show wt (tail n)+1+2-j = wt (tail n)+2-j+1 by omega, coeff_X_mul]
          push_cast;ring
        · rw [if_neg hjp, show wt (tail n)+1+2-j = 0 by omega];simp;push_cast;ring
      · rw [if_neg hjr, if_neg (show ¬j-1 ≤ wt (tail n)+2 by omega), if_neg (by omega)];ring

theorem entry_coeff (n j : ℕ) (hj : 0 < j) (hmax : j ≤ wt n+2) :
    (entry n j:ℚ) = (R n).coeff (j-1) := by
  rw [entry, P_coeff _ _ (by omega), if_pos (by omega), show wt n+2-(wt n+3-j) = j-1 by omega]

theorem eval_entry (n : ℕ) (x : ℚ) :
    ∑ j∈Icc 1 (wt n+2), x^(j-1)*(entry n j:ℚ) = (R n).eval x := by
  rw [eval_eq_sum_range' (by rw [(R_degree n).2];omega : (R n).natDegree < wt n+2)]
  apply Finset.sum_bij (fun j _ => j-1)
  · intro j hj;simp only [Finset.mem_Icc] at hj;simp;omega
  · intro i hi j hj he;simp only [Finset.mem_Icc] at hi hj;omega
  · intro i hi;refine ⟨i+1, ?_, by omega⟩;simp at hi ⊢;omega
  · intro j hj;simp only [Finset.mem_Icc] at hj
    rw [entry_coeff _ _ (by omega) hj.2, mul_comm]

def bin (n : ℕ) : ℤ → ℚ
  | .ofNat k => n.choose k
  | .negSucc _ => 0

private lemma bin_zero_top (r : ℤ) : bin 0 r = if r = 0 then 1 else 0 := by
  cases r with
  | negSucc k => simp [bin]
  | ofNat k => cases k <;> simp [bin] <;> omega

private lemma pascal (n : ℕ) (r : ℤ) : bin (n+1) r = bin n r+bin n (r-1) := by
  cases r with
  | negSucc k => rw [show Int.negSucc k-1 = Int.negSucc (k+1) by omega];simp [bin]
  | ofNat k =>
    cases k with
    | zero => simp [bin];rfl
    | succ k =>
      rw [show Int.ofNat (k+1)-1 = Int.ofNat k by change ((k:ℤ)+1)-1 = k;omega]
      change ((n+1).choose (k+1):ℚ) = n.choose (k+1)+(n.choose k:ℚ)
      rw [Nat.choose_succ_succ, Nat.cast_add, add_comm]

private lemma ratio (n : ℕ) (r : ℤ) :
    ((r:ℚ)+1)*bin n (r+1) = ((n:ℚ)-r)*bin n r := by
  cases r with
  | negSucc k => cases k with
    | zero => simp [bin]
    | succ k => rw [show Int.negSucc (k+1)+1 = Int.negSucc k by omega];simp [bin]
  | ofNat k =>
    change ((k:ℚ)+1)*(n.choose (k+1):ℚ) = ((n:ℚ)-k)*(n.choose k:ℚ)
    by_cases hk : k ≤ n
    · rw [mul_comm, mul_comm ((n:ℚ)-k)]
      exact_mod_cast (Nat.choose_succ_right_eq n k)
    · rw [Nat.choose_eq_zero_of_lt (by omega : n < k+1), Nat.choose_eq_zero_of_lt (by omega : n < k)]
      simp

def ballot (n : ℕ) (r : ℤ) (m : ℕ) : ℚ :=
  bin n r * bin (n+m) r - bin n (r+1) * bin (n+m) (r-1)

private lemma ballot_base (m : ℕ) (r : ℤ) : ballot 0 r m = if r = 0 then 1 else 0 := by
  simp only [ballot, bin_zero_top, Nat.zero_add]
  by_cases h : r = 0
  · subst r;simp [bin]
  · by_cases h' : r+1 = 0
    · have e : r = -1 := by omega
      subst r;norm_num [bin];rfl
    · simp [h, h']

private lemma ballot_step (n : ℕ) (r : ℤ) (m : ℕ) :
    ballot (n+1) r m = ballot n r (m+1)+partialSum (ballot n (r-1)) m := by
  induction m with
  | zero =>
    simp only [partialSum, Nat.zero_add, Finset.sum_range_one, ballot, Nat.add_zero]
    rw [pascal n r, pascal n (r+1), pascal n (r-1)]
    simp only [show r+1-1 = r by omega, show r-1+1 = r by omega];ring
  | succ m ih =>
    have delta (a : ℕ) (u : ℤ) (t : ℕ) :
        ballot a u (t+1) = ballot a u t+
          (bin a u*bin (a+t) (u-1)-bin a (u+1)*bin (a+t) (u-1-1)) := by
      unfold ballot
      rw [←Nat.add_assoc, pascal (a+t) u, pascal (a+t) (u-1)];ring
    rw [delta (n+1) r m, ih, delta n r (m+1)]
    simp only [partialSum, Finset.sum_range_succ (n:=m+1), ballot,
      show n+1+m = n+(m+1) by omega]
    rw [pascal n r, pascal n (r+1)]
    simp only [show r+1-1 = r by omega, show r-1+1 = r by omega];ring

def totalAt (n : ℕ) (r : ℤ) (m : ℕ) : ℚ :=
  ∑ k∈range (2^n), if (wt k:ℤ) = r then V k m else 0

private lemma weights (k : ℕ) : wt (2*k) = wt k ∧ wt (2*k+1) = wt k+1 := by
  have h (b : Bool) (hb : Nat.bit b k ≠ 0) : wt (Nat.bit b k) = wt k+b.toNat := by
    rw [←weight_bits, wordNatBit _ _ hb, List.count_append, weight_bits]
    cases b <;> simp
  constructor
  · by_cases hk : k = 0
    · simp [hk]
    · simpa [Nat.bit_val] using h false (by simp [Nat.bit_val, hk])
  · simpa [Nat.bit_val] using h true (by simp [Nat.bit_val])

private lemma sum_pairs (f : ℕ → ℚ) (n : ℕ) :
    ∑ k∈range (n*2), f k = ∑ j∈range n, (f (2*j)+f (2*j+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show (n+1)*2 = n*2+1+1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ, Nat.mul_comm n 2];ring

private lemma total_step (n : ℕ) (r : ℤ) (m : ℕ) :
    totalAt (n+1) r m = totalAt n r (m+1)+partialSum (totalAt n (r-1)) m := by
  unfold totalAt
  rw [pow_succ, sum_pairs]
  simp only [weights, V_even, V_odd, Nat.cast_add, Nat.cast_one]
  rw [Finset.sum_add_distrib]
  congr 1
  unfold partialSum
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  by_cases h : (wt k:ℤ) = r-1
  · have h' : (wt k:ℤ)+1 = r := by omega
    simp [h, h']
  · have h' : (wt k:ℤ)+1 ≠ r := by omega
    simp [h, h']

theorem total_ballot (n : ℕ) (r : ℤ) (m : ℕ) : totalAt n r m = ballot n r m := by
  induction n generalizing r m with
  | zero => simp [totalAt, wt, V, word, process, ballot_base, eq_comm]
  | succ n ih => rw [total_step, ballot_step, ih];simp [partialSum, ih]

private lemma ballot_pair (n r : ℕ) :
    (r+1:ℚ)*(ballot n r 0+ballot n r 1) = 2*(n.choose r:ℚ)*((n+2).choose r:ℚ) := by
  let u : ℤ := r
  have hb := ratio n u
  have hc := ratio n (u-1)
  have he := ratio (n+1) (u-1)
  have hl := pascal n u
  simp only [show u-1+1 = u by omega, Int.cast_sub, Int.cast_one, Nat.cast_add, Nat.cast_one] at hc he
  change ((u:ℚ)+1)*(ballot n u 0+ballot n u 1) = 2*bin n u*bin (n+2) u
  rw [pascal (n+1) u];simp only [ballot, Nat.add_zero]
  linear_combination -(bin n (u-1)+bin (n+1) (u-1))*hb+
    bin n u*(hc+he-hl)

def matching (a b : ℕ) : ℚ :=
  ∑ r∈range (a+1), (r.factorial:ℚ)*a.choose r*b.choose r

private lemma match_term (a b r : ℕ) :
    ((r+1).factorial:ℚ)*(a.choose r:ℚ)*((b+1).choose (r+1):ℚ) =
      (b+1:ℚ)*((r.factorial:ℚ)*a.choose r*b.choose r) := by
  rw [Nat.factorial_succ, Nat.cast_mul]
  have h := Nat.add_one_mul_choose_eq b r
  have hc : ((b:ℚ)+1)*(b.choose r:ℚ) = ((b+1).choose (r+1):ℚ)*((r:ℚ)+1) := by exact_mod_cast h
  push_cast
  linear_combination -(r.factorial:ℚ)*(a.choose r:ℚ)*hc

private lemma matching_step (a b : ℕ) :
    matching (a+1) (b+1) = matching a (b+1)+(b+1:ℚ)*matching a b := by
  have term (r : ℕ) : ((r+1).factorial:ℚ)*((a+1).choose (r+1):ℚ)*((b+1).choose (r+1):ℚ) =
      (r+1).factorial*(a.choose (r+1):ℚ)*((b+1).choose (r+1):ℚ)+
      (b+1:ℚ)*((r.factorial:ℚ)*a.choose r*b.choose r) := by
    rw [Nat.choose_succ_succ a r, Nat.cast_add]
    linear_combination match_term a b r
  unfold matching
  rw [Finset.sum_range_succ' (n:=a+1)]
  simp_rw [term]
  rw [Finset.sum_add_distrib, ←Finset.mul_sum, Finset.sum_range_succ (n:=a) (f:=fun k =>
    ((k+1).factorial:ℚ)*(a.choose (k+1):ℚ)*((b+1).choose (k+1):ℚ)),
    Finset.sum_range_succ' (n:=a) (f:=fun k => (k.factorial:ℚ)*a.choose k*(b+1).choose k)]
  simp;ring

private lemma match_extend (a b t : ℕ) (ht : a ≤ t) :
    matching a b = ∑ r∈range (t+1), (r.factorial:ℚ)*a.choose r*b.choose r := by
  unfold matching;apply Finset.sum_subset_zero_on_sdiff (by intro i hi;simp at hi ⊢;omega)
  · intro i hi;simp only [Finset.mem_sdiff, Finset.mem_range] at hi
    rw [Nat.choose_eq_zero_of_lt (by omega : a < i)];simp
  · intro i hi;rfl

private lemma match_symm (a b : ℕ) : matching a b = matching b a := by
  rw [match_extend a b (a+b) (by omega), match_extend b a (a+b) (by omega)]
  apply Finset.sum_congr rfl;intro i hi;ring

private lemma diagonal (a b : ℕ) :
    matching (a+2) (b+2) = ((a:ℚ)+b+4)*matching (a+1) (b+1)-
      ((a:ℚ)+1)*((b:ℚ)+1)*matching a b := by
  rw [matching_step (a+1) (b+1)]
  have hd : matching (a+1) (b+2) = matching (a+1) (b+1)+((a:ℚ)+1)*matching a (b+1) := by
    rw [match_symm (a+1) (b+2), matching_step (b+1) a, match_symm (b+1) (a+1), match_symm (b+1) a]
  rw [hd]
  have he := matching_step a b
  push_cast
  linear_combination -((a:ℚ)+1)*he

def A052852 : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n+2 => (2*(n:ℤ)+4)*A052852 (n+1)-((n:ℤ)^2+2*n)*A052852 n

private lemma matching_laguerre (n : ℕ) : matching n (n+2) = (A052852 (n+1):ℚ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => norm_num [matching, A052852]
    | 1 => norm_num [matching, A052852, Finset.sum_range_succ, Nat.choose]
    | a+2 =>
      rw [show a+2+2 = (a+2)+2 by rfl, diagonal a (a+2)]
      rw [ih (a+1) (by omega), ih a (by omega)]
      rw [A052852.eq_3 (a+1)]
      push_cast;ring

private lemma wt_bound (n k : ℕ) (hk : k < 2^n) : wt k ≤ n := by
  rw [←weight_bits]
  exact (List.count_le_length ..).trans (by rw [word_length];exact Nat.size_le.mpr hk)

private lemma filter_row (n m : ℕ) :
    ∑ k∈range (2^n), ((wt k+1).factorial:ℚ)*V k m =
      ∑ r∈range (n+1), ((r+1).factorial:ℚ)*totalAt n r m := by
  unfold totalAt;simp_rw [Finset.mul_sum];rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro k hk
  rw [Finset.sum_eq_single (wt k)]
  · simp
  · intro r hr he;simp [show (wt k:ℤ) ≠ (r:ℤ) by exact_mod_cast Ne.symm he]
  · intro h;simp at h hk;have := wt_bound n k hk;omega

theorem block_sum (n : ℕ) :
    ∑ k∈range (2^n), ∑ j∈Icc 1 (wt k+2), (entry k j:ℚ) = 2*(A052852 (n+1):ℚ) := by
  have rowSum (k : ℕ) : ∑ j∈Icc 1 (wt k+2), (entry k j:ℚ) =
      ((wt k+1).factorial:ℚ)*(V k 0+V k 1) := by
    have h := eval_entry k 1
    simp only [one_pow, one_mul] at h
    rw [h, show (1:ℚ) = (1:ℕ) by rfl, R_eval, V_odd];simp [partialSum, Finset.sum_range_succ]
  simp_rw [rowSum, mul_add]
  rw [Finset.sum_add_distrib, filter_row, filter_row, ←Finset.sum_add_distrib, ←matching_laguerre, matching, Finset.mul_sum]
  apply Finset.sum_congr rfl;intro r hr
  rw [total_ballot, total_ballot, Nat.factorial_succ, Nat.cast_mul]
  have h := ballot_pair n r
  push_cast
  linear_combination (r.factorial:ℚ)*h

private lemma encode_cons (b : Bool) (v : List Bool) :
    encode (b::v) = 2^v.length*b.toNat+encode v := by
  change encode ([b]++v) = _
  rw [encode_append];simp [encode, List.foldl]

private lemma complement_total (w : List Bool) :
    encode (w.map (!·))+encode w+1 = 2^w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    simp only [List.map_cons, encode_cons, List.length_map, List.length_cons, pow_succ]
    cases b <;> simp <;> omega

private lemma log_block (l v : ℕ) (hv : v < 2^l) : (2^l+v).log2 = l := by
  have hp : 0 < 2^l+v := by positivity
  have low := (Nat.le_log2 hp.ne').mpr (show 2^l ≤ 2^l+v by omega)
  have high := (Nat.log2_lt hp.ne').mpr (show 2^l+v < 2^(l+1) by rw [pow_succ];omega)
  omega

private lemma fill_value (w : List Bool) :
    encode (fill w) = encode w+if encode (w.map (!·)) = 0 then 0 else 2^(encode (w.map (!·))).log2 := by
  induction w with
  | nil => decide
  | cons b w ih =>
    simp only [List.map_cons, fill, encode_cons, List.length_map]
    cases b
    · simp only [fill, encode_cons, Bool.not_false, Bool.toNat_true, Bool.toNat_false, mul_one, mul_zero, zero_add]
      rw [if_neg (by positivity), log_block _ _ (by simpa using encode_lt (w.map (!·)))];omega
    · simp only [fill, encode_cons, fill_length, Bool.not_true, Bool.toNat_false, Bool.toNat_true, mul_zero, mul_one, zero_add]
      rw [ih];omega

theorem raised_arithmetic (n : ℕ) :
    raised n = if n = 0 then 0 else
      let c := 2^n.size-1-n
      n+(if c = 0 then 0 else 2^c.log2) := by
  by_cases hn : n = 0
  · simp [hn, raised, word, encode, fill]
  · have h := complement_total (word n)
    rw [word_length, encode_word] at h
    rw [raised, fill_value, encode_word, if_neg hn]
    simp only
    rw [show encode ((word n).map (!·)) = 2^n.size-1-n by omega]

theorem wt_digits (n : ℕ) : (Nat.digits 2 n).sum = wt n := by
  have aux (v : List ℕ) (h : ∀ d∈v, d < 2) : v.sum = v.count 1 := by
    induction v with
    | nil => rfl
    | cons d v ih =>
      have hd := h d (by simp)
      have ht := ih (fun t ht => h t (by simp [ht]))
      interval_cases d <;> simp [ht] <;> omega
  exact aux _ (fun _ hd => Nat.digits_lt_base (by decide) hd)
end
end Conjectures.FirstKind


open Conjectures

namespace Original437447
open ExcedanceTable FirstKind

lemma size_half (n : ℕ) (hn : n≠0) : n.size=(n/2).size+1 := by
  induction n using Nat.binaryRec with
  | zero => contradiction
  | bit b n ih =>
    have he : (Nat.bit b n)/2=n := by cases b <;> simp [Nat.bit_val] <;> omega
    rw [Nat.size_bit hn,he]

lemma log_half (n : ℕ) (hn : 2≤n) : n.log2=(n/2).log2+1 := by
  have h := size_half n (by omega)
  rw [ExcedanceTable.size_of_pos _ (by omega),ExcedanceTable.size_of_pos _ (by omega)] at h
  omega

lemma tail_half (n : ℕ) (hn : 2≤n) : tail (n/2)=tail n/2 := by
  have hb := (Nat.le_log2 (by omega : n/2≠0)).mp (le_refl (n/2).log2)
  simp only [tail,log_half n hn,pow_succ]
  omega

lemma exact_gap (n : ℕ) : g n=gap n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [g]
    by_cases hz : n=0
    · subst n; decide
    rw [dif_neg hz,←Nat.log2_eq_log_two]
    by_cases hp : n=2^n.log2
    · rw [if_pos hp,gap,tail,show n-2^n.log2=0 by omega]; simp
    rw [if_neg hp,ih (n/2) (by omega)]
    have hn : 2≤n := by
      by_contra h
      have he : n=1 := by omega
      exact hp (by subst n; decide)
    have le := (Nat.le_log2 hz).mp (le_refl n.log2)
    have ht : tail n≠0 := by unfold tail;omega
    rw [gap,gap,tail_half n hn,size_half _ ht,log_half n hn]
    omega

def missing (n : ℕ) := 2^n.size-1-n

lemma missing_half (n : ℕ) (hn : n≠0) : missing (n/2)=missing n/2 := by
  have hb := Nat.lt_size_self (n/2)
  simp only [missing,size_half n hn,pow_succ]
  omega

lemma exact_height (n : ℕ) : h n=(missing n).size := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [Original437447.h]
    by_cases hz : n=0
    · subst n; decide
    rw [dif_neg hz]
    by_cases hp : n=2^n.size-1
    · rw [if_pos hp,show missing n=0 by unfold missing;omega];simp
    rw [if_neg hp,ih (n/2) (by omega),missing_half n hz]
    have hb := Nat.lt_size_self n
    have he : missing n≠0 := by unfold missing;omega
    exact (size_half _ he).symm

lemma exact_fill (n : ℕ) : s n=raised n := by
  rw [s,exact_height,raised_arithmetic]
  by_cases hn : n=0
  · subst n;decide
  rw [if_neg hn]
  change n+(if 0<(missing n).size then 2^((missing n).size-1) else 0)=
      n+(if missing n=0 then 0 else 2^(missing n).log2)
  by_cases hc : missing n=0
  · simp [hc]
  · simp [hc,ExcedanceTable.size_of_pos _ (Nat.pos_of_ne_zero hc)]

lemma exact_tail (n : ℕ) : f n=tail n := by simp [f,ell,tail,Nat.log2_eq_log_two]

lemma exact_weight (n : ℕ) : wt n=BinaryStirling.wt n := FirstKind.wt_digits n

end Original437447

/-! # The diagonal partial-matching numbers

The vertex-deletion and diagonal lemmas are the finite matching calculation
from the catalogue's A358631 proof. They connect the binary block recurrence
to the partial permutations in A002720.
-/
namespace Original437447
open Finset FirstKind

private lemma match_term (a b r : ℕ) :
    ((r+1).factorial:ℚ)*(a.choose r:ℚ)*((b+1).choose (r+1):ℚ) =
      (b+1:ℚ)*((r.factorial:ℚ)*a.choose r*b.choose r) := by
  rw [Nat.factorial_succ, Nat.cast_mul]
  have h := Nat.add_one_mul_choose_eq b r
  have hc : ((b:ℚ)+1)*(b.choose r:ℚ) = ((b+1).choose (r+1):ℚ)*((r:ℚ)+1) := by exact_mod_cast h
  push_cast
  linear_combination -(r.factorial:ℚ)*(a.choose r:ℚ)*hc

private lemma matching_step (a b : ℕ) :
    matching (a+1) (b+1) = matching a (b+1)+(b+1:ℚ)*matching a b := by
  have term (r : ℕ) : ((r+1).factorial:ℚ)*((a+1).choose (r+1):ℚ)*((b+1).choose (r+1):ℚ) =
      (r+1).factorial*(a.choose (r+1):ℚ)*((b+1).choose (r+1):ℚ)+
      (b+1:ℚ)*((r.factorial:ℚ)*a.choose r*b.choose r) := by
    rw [Nat.choose_succ_succ a r, Nat.cast_add]
    linear_combination match_term a b r
  unfold matching
  rw [Finset.sum_range_succ' (n:=a+1)]
  simp_rw [term]
  rw [Finset.sum_add_distrib, ←Finset.mul_sum, Finset.sum_range_succ (n:=a) (f:=fun k =>
    ((k+1).factorial:ℚ)*(a.choose (k+1):ℚ)*((b+1).choose (k+1):ℚ)),
    Finset.sum_range_succ' (n:=a) (f:=fun k => (k.factorial:ℚ)*a.choose k*(b+1).choose k)]
  simp;ring

private lemma match_extend (a b t : ℕ) (ht : a ≤ t) :
    matching a b = ∑ r∈range (t+1), (r.factorial:ℚ)*a.choose r*b.choose r := by
  unfold matching;apply Finset.sum_subset_zero_on_sdiff (by intro i hi;simp at hi ⊢;omega)
  · intro i hi;simp only [Finset.mem_sdiff, Finset.mem_range] at hi
    rw [Nat.choose_eq_zero_of_lt (by omega : a < i)];simp
  · intro i hi;rfl

private lemma match_symm (a b : ℕ) : matching a b = matching b a := by
  rw [match_extend a b (a+b) (by omega), match_extend b a (a+b) (by omega)]
  apply Finset.sum_congr rfl;intro i hi;ring

private lemma diagonal (a b : ℕ) :
    matching (a+2) (b+2) = ((a:ℚ)+b+4)*matching (a+1) (b+1)-
      ((a:ℚ)+1)*((b:ℚ)+1)*matching a b := by
  rw [matching_step (a+1) (b+1)]
  have hd : matching (a+1) (b+2) = matching (a+1) (b+1)+((a:ℚ)+1)*matching a (b+1) := by
    rw [match_symm (a+1) (b+2), matching_step (b+1) a, match_symm (b+1) (a+1), match_symm (b+1) a]
  rw [hd]
  have he := matching_step a b
  push_cast
  linear_combination -((a:ℚ)+1)*he


lemma diagonal_count (n : ℕ) : matching n n=(a n:ℚ) := by
  simp [matching,a,pow_two,Nat.cast_sum,Nat.cast_mul,mul_assoc]

theorem identify_diagonal (n : ℕ) : (A052852 (n+1):ℚ)=((n:ℚ)+1)*matching n n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => norm_num [A052852,matching]
    | 1 => norm_num [A052852,matching,Finset.sum_range_succ]
    | n+2 =>
      have h₀ := ih n (by omega)
      have h₁ := ih (n+1) (by omega)
      rw [show n+2+1=(n+1)+2 by omega,A052852]
      push_cast
      rw [h₀,h₁,diagonal n n]
      push_cast
      ring

end Original437447

namespace Original437447
open Finset FirstKind ExcedanceTable

lemma raised_lt (n : ℕ) (hn : 0<n) : raised (tail n)<n := by
  have ht : tail n < 2^n.log2 := by
    have h := Nat.lt_log2_self (n:=n)
    have hl := (Nat.le_log2 hn.ne').mp (le_refl n.log2)
    unfold tail
    rw [pow_succ] at h
    omega
  have sizele := Nat.size_le.mpr ht
  have hpow := Nat.pow_le_pow_right (by decide : 0<2) sizele
  have hbound : raised (tail n)<2^(tail n).size := by
    rw [raised_arithmetic]
    by_cases hzero : tail n=0
    · simp [hzero]
    simp only [if_neg hzero]
    let c := 2^(tail n).size-1-tail n
    change tail n+(if c=0 then 0 else 2^c.log2)<2^(tail n).size
    have hl := Nat.lt_size_self (tail n)
    by_cases hc : c=0
    · simpa [hc] using hl
    rw [if_neg hc]
    have hh := (Nat.le_log2 hc).mp (le_refl c.log2)
    have hcTot : c+tail n+1=2^(tail n).size := by dsimp [c]; omega
    omega
  exact lt_of_lt_of_le hbound (hpow.trans ((Nat.le_log2 hn.ne').mp (le_refl n.log2)))

theorem fuel_entry (n j fuel : ℕ) (hn : n<fuel) (hj : 0<j) : TAux fuel n j=P n j := by
  induction fuel generalizing n j with
  | zero => omega
  | succ fuel ih =>
    rw [TAux,if_neg (by omega)]
    by_cases hz : n=0
    · subst n; rw [P]; simp
    rw [if_neg hz,P,dif_neg hz]
    by_cases hc : j=1
    · simp [hc]
    rw [if_neg hc,if_neg hc,exact_tail,exact_fill,exact_gap,exact_weight]
    have h₁ : tail n<fuel := lt_of_lt_of_le (Nat.sub_lt (Nat.pos_of_ne_zero hz) (Nat.two_pow_pos _)) (by omega)
    have h₂ : raised (tail n)<fuel := lt_of_lt_of_le (raised_lt n (by omega)) (by omega)
    rw [ih _ _ h₁ (by omega),ih _ _ h₂ hj]
    ring

theorem original_sum (n : ℕ) :
    ∑ k ∈ range (2^n), ∑ j ∈ Icc 1 (wt k+2), T k j=2*(n+1)*a n := by
  have hblock := FirstKind.block_sum n
  have row_eq (k : ℕ) :
      (∑ j ∈ Icc 1 (wt k+2), (T k j:ℚ)) =
      ∑ j ∈ Icc 1 (BinaryStirling.wt k+2), (FirstKind.entry k j:ℚ) := by
    rw [exact_weight]
    apply Finset.sum_bij' (fun j _ => BinaryStirling.wt k+3-j)
      (fun j _ => BinaryStirling.wt k+3-j)
    · intro j hj; simp only [mem_Icc] at *;omega
    · intro j hj; simp only [mem_Icc] at *;omega
    · intro j hj; simp only [mem_Icc] at *;omega
    · intro j hj; simp only [mem_Icc] at *;omega
    · intro j hj
      obtain ⟨hlo,hhi⟩ := mem_Icc.mp hj
      simp only [T,FirstKind.entry,fuel_entry k j (k+1) (Nat.lt_succ_self _) hlo,
        show BinaryStirling.wt k+3-(BinaryStirling.wt k+3-j)=j by omega]
  have hh : (∑ k ∈ range (2^n), ∑ j ∈ Icc 1 (wt k+2), (T k j:ℚ)) =
      2*((n:ℚ)+1)*(a n:ℚ) := by
    simp_rw [row_eq]
    rw [hblock,identify_diagonal,diagonal_count]
    ring
  exact_mod_cast hh

end Original437447


namespace Alternate437447
open Original437447 Finset

private def weight (n : ℕ) := (Nat.digits 2 n).count 1
private abbrev below (n : ℕ) := n - 2^n.log2
private noncomputable def first (P : ℕ → Prop) (n : ℕ) := sInf {t : ℕ | P (n/2^t)}
private def pow2 (n : ℕ) := ∃ k : ℕ,n=2^k
private def ones (n : ℕ) := ∃ k : ℕ,n=2^k-1
private noncomputable def gap (n : ℕ) := (n/2^(first pow2 n)).log2
private noncomputable def fill (n : ℕ) := n + if 0<first ones n then 2^(first ones n-1) else 0
private def valid (T : ℕ → ℕ → ℤ) : Prop :=
  T 0 1=1 ∧ T 0 2=1 ∧ (∀ k,2<k → T 0 k=0) ∧ (∀ n,0<n → T n 1=1) ∧
    ∀ n k,0<n → 1<k → T n k=((weight (below n):ℤ)+2)*((gap n:ℤ)+1)*T (below n) (k-1) + T (fill (below n)) k

private lemma first_zero (P : ℕ → Prop) (n : ℕ) (h : P n) : first P n=0 := by
  exact Nat.eq_zero_of_le_zero (Nat.sInf_le (s:={t : ℕ | P (n/2^t)}) (m:=0) (by simpa using h))

private lemma half_pow (n t : ℕ) : n/2^(t+1)=n/2/2^t := by
  rw [Nat.div_div_eq_div_mul,pow_succ']

private lemma first_succ (P : ℕ → Prop) (n : ℕ) (notYet : ¬P n)
    (existsHalf : ∃ t,P (n/2/2^t)) : first P n=first P (n/2)+1 := by
  let u := first P (n/2)
  have found : P (n/2/2^u) := Nat.sInf_mem (s:={t : ℕ | P (n/2/2^t)}) existsHalf
  have hu : P (n/2^(u+1)) := by rwa [half_pow]
  have lim := Nat.sInf_le (s:={t : ℕ | P (n/2^t)}) hu
  have ok : P (n/2^(first P n)) := Nat.sInf_mem (s:={t : ℕ | P (n/2^t)}) ⟨u+1,hu⟩
  cases e : first P n with
  | zero => rw [e] at ok;simp at ok;contradiction
  | succ v =>
    rw [e,half_pow] at ok
    have lower : u≤v := Nat.sInf_le (s:={t : ℕ | P (n/2/2^t)}) ok
    change sInf {t : ℕ | P (n/2^t)}≤u+1 at lim
    change first P n≤u+1 at lim
    change v+1=u+1
    omega

private lemma appears_pow {n : ℕ} (hn : 0<n) : ∃ t,pow2 (n/2^t) := by
  refine ⟨n.log2,0,?_⟩
  have hlo := (Nat.le_log2 hn.ne').mp (le_refl n.log2)
  have hhi := Nat.lt_log2_self (n:=n)
  rw [pow_succ] at hhi
  exact le_antisymm (by apply Nat.le_of_lt_succ;apply (Nat.div_lt_iff_lt_mul (by positivity)).2;omega)
    ((Nat.le_div_iff_mul_le (by positivity)).2 (by simpa using hlo))

private lemma appears_ones (n : ℕ) : ∃ t,ones (n/2^t) := by
  exact ⟨n.size,0,by simp [Nat.div_eq_of_lt (Nat.lt_size_self n)]⟩

private lemma pow_iff (n : ℕ) : pow2 n ↔ n=2^(Nat.log 2 n) := by
  constructor
  · rintro ⟨k,rfl⟩;simp
  · exact fun h => ⟨_,h⟩

private lemma ones_iff (n : ℕ) : ones n ↔ n=2^n.size-1 := by
  constructor
  · rintro ⟨k,rfl⟩
    have hk : (2^k-1).size=k := by
      apply le_antisymm
      · apply Nat.size_le.mpr;have := Nat.two_pow_pos k;omega
      · cases k with
        | zero => omega
        | succ k =>
          apply Nat.lt_size.mpr
          rw [pow_succ];have := Nat.two_pow_pos k;omega
    rw [hk]
  · exact fun h => ⟨_,h⟩

private lemma gap_eq (n : ℕ) : gap n=Original437447.g n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [Original437447.g]
    by_cases hn : n=0
    · subst n;simp [gap]
    rw [dif_neg hn]
    by_cases hp : n=2^Nat.log 2 n
    · rw [if_pos hp,gap,first_zero _ _ ((pow_iff _).mpr hp)]
      simp [Nat.log2_eq_log_two]
    rw [if_neg hp,← ih (n/2) (by omega)]
    have h2 : 0<n/2 := by
      by_contra! hz
      have : n=1 := by omega
      subst n;norm_num at hp
    rw [gap,gap,first_succ _ _ (fun h => hp ((pow_iff _).mp h)) (appears_pow h2),half_pow]

private lemma height_eq (n : ℕ) : first ones n=Original437447.h n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [Original437447.h]
    by_cases hn : n=0
    · subst n;simp [first_zero ones 0 ⟨0,rfl⟩]
    rw [dif_neg hn]
    by_cases hp : n=2^n.size-1
    · exact (first_zero _ _ ((ones_iff _).mpr hp)).trans (by rw [if_pos hp])
    rw [if_neg hp,← ih (n/2) (by omega)]
    exact first_succ _ _ (fun h => hp ((ones_iff _).mp h)) (appears_ones _)

private lemma fill_eq (n : ℕ) : fill n=Original437447.s n := by simp [fill,Original437447.s,height_eq]

private lemma weight_eq (n : ℕ) : weight n=Original437447.wt n := by
  have aux (l : List ℕ) (bound : ∀ x∈l,x<2) : l.count 1=l.sum := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      have ha := bound a (by simp)
      have tail := ih (fun x hx => bound x (by simp [hx]))
      obtain rfl | rfl := (show a=0 ∨ a=1 by omega) <;> simp [tail] <;> omega
  exact aux _ fun _ hx => Nat.digits_lt_base (by decide) hx

private lemma below_eq (n : ℕ) : below n=Original437447.f n := by simp [below,Original437447.f,Original437447.ell,Nat.log2_eq_log_two]

private abbrev table (n j : ℕ) : ℤ := FirstKind.P n j
private lemma table_valid : valid table := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · change (FirstKind.P 0 1:ℤ)=1
    rw [FirstKind.P,dif_pos rfl,if_pos (by decide)] <;> norm_num
  · change (FirstKind.P 0 2:ℤ)=1
    rw [FirstKind.P,dif_pos rfl,if_pos (by decide)] <;> norm_num
  · intro k hk
    change (FirstKind.P 0 k:ℤ)=0
    rw [FirstKind.P,dif_pos rfl,if_neg (by omega)] <;> norm_num
  · intro n hn
    change (FirstKind.P n 1:ℤ)=1
    rw [FirstKind.P,dif_neg hn.ne',if_pos rfl] <;> norm_num
  · intro n k hn hk
    rw [weight_eq,gap_eq,fill_eq,below_eq,Original437447.exact_tail,Original437447.exact_fill,
      Original437447.exact_weight,Original437447.exact_gap]
    change (FirstKind.P n k:ℤ)=_
    rw [FirstKind.P,dif_neg hn.ne',if_neg (by omega)]
    push_cast
    ring

private lemma unique (T : ℕ → ℕ → ℤ) (hyp : valid T) (n : ℕ) :
    ∀ k,0<k → T n k=table n k := by
  obtain ⟨h01,h02,h0,hone,hstep⟩ := hyp
  obtain ⟨a01,a02,a0,aone,astep⟩ := table_valid
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro k hk
    by_cases hn : n=0
    · subst n
      obtain rfl|rfl|hgt := (show k=1 ∨ k=2 ∨ 2<k by omega)
      · exact h01.trans a01.symm
      · exact h02.trans a02.symm
      · exact (h0 _ hgt).trans (a0 _ hgt).symm
    by_cases h1 : k=1
    · subst k;exact (hone _ (by omega)).trans (aone _ (by omega)).symm
    rw [hstep n k (by omega) (by omega),astep n k (by omega) (by omega),
      ih (below n) (Nat.sub_lt (by omega) (Nat.two_pow_pos _)) (k-1) (by omega),
      ih (fill (below n)) (by rw [fill_eq,below_eq,Original437447.exact_tail,Original437447.exact_fill];exact Original437447.raised_lt n (by omega)) k hk]

private theorem all : (∃ T, valid T) ∧ ∀ T,valid T → ∀ n : ℕ,
    (∑ k ∈ range (2^n), ∑ j ∈ Icc 1 (weight k+2), T k j)=2*((n:ℤ)+1)*(Original437447.a n:ℤ) := by
  refine ⟨⟨table,table_valid⟩,?_⟩
  intro T h n
  have each (k j : ℕ) (hj : 1≤j) : T k j=(Original437447.T k j:ℤ) := by
    rw [unique T h k j hj]
    unfold Original437447.T
    rw [Original437447.fuel_entry _ _ _ (by omega) hj]
  have hsum := Original437447.original_sum n
  push_cast
  calc
    _ = ∑ k∈range (2^n), ∑ j∈Icc 1 (Original437447.wt k+2), (Original437447.T k j:ℤ) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [weight_eq]
      apply Finset.sum_congr rfl
      intro j hj;exact each _ _ (mem_Icc.mp hj).1
    _ = _ := by exact_mod_cast hsum

end Alternate437447

theorem OMA.solution : type_of% @OMA.S_mo_437447.main := Alternate437447.all
