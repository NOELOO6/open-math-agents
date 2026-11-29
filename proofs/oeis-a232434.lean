import OMAStatements.S_oeis_a232434

/-!
# A232434 · Weighted partitions in the reversed rows of Hanna's triangle

Paul D. Hanna defined the triangle A232433 through the exponential generating
series G with G(0,q)=1 and G'=G²G(qx,q). Wouter Meeussen conjectured that
each limiting coefficient of a reversed row is a sum of recursively weighted
partitions. The partition statistic was studied by Matt Fayers and David Speyer.
Sudharsan Rajendiran translated the OEIS conjecture into Lean.

Write D(n)=n(n−1)/2. For every n, the row polynomial P(n) sums
f(λ) times X^(D(n)−|λ|) over all Young diagrams whose cells (r,c)
satisfy r+c≤n, numbering both coordinates from 1. Consequently the
coefficient at distance m from the top equals the full partition sum
as soon as n>m. In particular the required limit exists.

To obtain the row recurrence, differentiate the reciprocal of G. Its
derivative is −G(qx,q). Multiplying the integral identity by G and
comparing coefficients gives a binary convolution. The Lean proof derives
this identity directly with binomial convolution over natural polynomials.

For a diagram in staircase n+1, take its lowest row i meeting the outer
diagonal and put j=n+1−i. The i by j rectangle has a smaller diagram on
its right in staircase i, and one below it in staircase j−1. The inverse
glues these two diagrams to that rectangle. A diagram without a boundary
contact has i=0 and belongs to staircase n. The weight multiplies by
choose(n+1,i). The complementary areas add with a shift of n−i, giving
exactly the row recurrence. Every partition of m fits when n>m because a
cell (r,c) requires at least r+c−1 boxes.

Sources: https://oeis.org/A232434 and https://oeis.org/A232433.
Partition statistic: https://mathoverflow.net/q/132338.
Statement: https://github.com/lefttosolve2/open-math-agents/pull/88927.
-/

namespace A232434Proof
open OMA.S_oeis_a232434

open Polynomial Finset
noncomputable section

private abbrev Seq := ℕ → Polynomial ℕ
private def d (a : Seq) : Seq := fun n => a (n+1)
private def integ (a : Seq) : Seq
  | 0 => 0
  | n+1 => a n
private def unitSeq : Seq
  | 0 => 1
  | _+1 => 0

/-- Binomial convolution is multiplication of exponential generating functions. -/
private def convAt : ℕ → Seq → Seq → Polynomial ℕ
  | 0, a, b => a 0 * b 0
  | n+1, a, b => convAt n (d a) b + convAt n a (d b)

private def conv (a b : Seq) : Seq := fun n => convAt n a b

private theorem conv_zero (a b : Seq) : (conv a b) 0 = a 0 * b 0 := rfl
private theorem d_conv (a b : Seq) : d (conv a b) = (conv (d a) b) + (conv a (d b)) := rfl

private theorem conv_comm_at (n : ℕ) (a b : Seq) : (conv a b) n = (conv b a) n := by
  induction n generalizing a b with
  | zero => exact mul_comm _ _
  | succ n ih => change (conv (d a) b) n + (conv a (d b)) n = (conv (d b) a) n + (conv b (d a)) n
                 rw [ih (d a) b, ih a (d b), add_comm]
private theorem conv_comm (a b : Seq) : conv a b = conv b a := funext fun n => conv_comm_at n a b

private theorem conv_add_at (n : ℕ) (a b c : Seq) :
    (conv (a + b) c) n = (conv a c) n + (conv b c) n := by
  induction n generalizing a b c with
  | zero => exact add_mul _ _ _
  | succ n ih =>
    change (conv (d a + d b) c) n + (conv (a + b) (d c)) n = _ + _
    rw [ih, ih]
    change _ = ((conv (d a) c) n + (conv a (d c)) n) + ((conv (d b) c) n + (conv b (d c)) n)
    abel
private theorem conv_add (a b c : Seq) : conv (a+b) c = conv a c + conv b c :=
  funext fun n => conv_add_at n a b c
private theorem conv_add_right (a b c : Seq) : conv a (b+c) = conv a b + conv a c := by
  rw [conv_comm a, conv_add, conv_comm b, conv_comm c]

private theorem conv_assoc_at (n : ℕ) (a b c : Seq) :
    (conv (conv a b) c) n = (conv a (conv b c)) n := by
  induction n generalizing a b c with
  | zero => exact mul_assoc _ _ _
  | succ n ih =>
    change (conv (d (conv a b)) c) n + (conv (conv a b) (d c)) n =
      (conv (d a) (conv b c)) n + (conv a (d (conv b c))) n
    rw [d_conv, conv_add, d_conv, conv_add_right]
    simp only [Pi.add_apply, ih]
    abel
private theorem conv_assoc (a b c : Seq) : conv (conv a b) c = conv a (conv b c) :=
  funext fun n => conv_assoc_at n a b c

private theorem conv_formula (n : ℕ) (a b : Seq) :
    (conv a b) n = ∑ i ∈ range (n+1), (n.choose i : Polynomial ℕ) * a i * b (n-i) := by
  induction n generalizing a b with
  | zero => simp [conv_zero]
  | succ n ih =>
    change (conv (d a) b) n + (conv a (d b)) n = _
    rw [ih, ih, Finset.sum_range_succ' _ (n+1)]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, d]
    rw [Finset.sum_range_succ' (fun i => (n.choose i : Polynomial ℕ) * a i * b (n - i + 1)) n]
    rw [Finset.sum_range_succ (fun i => ((n+1).choose (i+1) : Polynomial ℕ) * a (i+1) * b _) n]
    rw [Finset.sum_range_succ (fun i => (n.choose i : Polynomial ℕ) * a (i+1) * b _) n]
    simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, Nat.succ_sub_succ_eq_sub,
      Nat.choose_zero_right, Nat.sub_zero]
    have mid : (∑ i ∈ range n, (n.choose i : Polynomial ℕ) * a (i+1) * b (n-i)) +
        (∑ i ∈ range n, (n.choose (i+1) : Polynomial ℕ) * a (i+1) * b (n-(i+1)+1)) =
        ∑ i ∈ range n, ((n+1).choose (i+1) : Polynomial ℕ) * a (i+1) * b (n-i) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      have h : n-(i+1)+1 = n-i := by have := Finset.mem_range.mp hi; omega
      rw [h, Nat.choose_succ_succ, Nat.cast_add]; ring
    rw [← mid]
    ac_rfl

private theorem unit_conv (a : Seq) : conv unitSeq a = a := by
  funext n
  rw [conv_formula, Finset.sum_range_succ']
  simp [unitSeq]
private theorem conv_congr_through (n : ℕ) {a b : Seq} (c : Seq)
    (h : ∀ k ≤ n, a k = b k) : (conv a c) n = (conv b c) n := by
  simp only [conv_formula]
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i (by have := Finset.mem_range.mp hi; omega)]

private theorem eq_of_deriv (a b c : Seq) (h0 : a 0 = b 0)
    (ha : d a = conv a c) (hb : d b = conv b c) : a = b := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact h0
    | succ n =>
      change d a n = d b n
      rw [ha, hb]
      exact conv_congr_through n c fun k hk => ih k (by omega)

private theorem rows_len (n : ℕ) : (rows n).length = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [rows, ih]

private theorem rows_entry (n i : ℕ) (hi : i ≤ n) : (rows n).getD i 0 = P i := by
  induction n with
  | zero =>
    obtain rfl : i = 0 := by omega
    rfl
  | succ n ih =>
    rcases eq_or_lt_of_le hi with rfl | h
    · rfl
    · change ((rows n) ++ _).getD i 0 = _
      rw [List.getD_append]
      · exact ih (by omega)
      · rw [rows_len]; omega

private def twist (n : ℕ) := (X : Polynomial ℕ)^n * P n

private theorem row_cubic : d P = conv P (conv P twist) := by
  funext n
  change ((rows n) ++ [_]).getD (n+1) 0 = _
  rw [List.getD_append_right _ _ _ _ (by rw [rows_len]), rows_len, Nat.sub_self]
  simp only [List.getD_cons_zero, conv_formula]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ n := by have := Finset.mem_range.mp hi; omega
  rw [Finset.mul_sum]
  have e : n+1-i = n-i+1 := by omega
  rw [e]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ n-i := by have := Finset.mem_range.mp hj; omega
  rw [rows_entry n i hi', rows_entry n j (by omega), rows_entry n (n-i-j) (by omega)]
  simp only [Nat.cast_mul, twist]
  ring

/-- Integrating the derivative of the reciprocal changes the cubic recurrence to a binary one. -/
private theorem row_integral : P = unitSeq + conv P (integ twist) := by
  let B := conv P twist
  let I := integ twist
  have h : d (unitSeq + conv P I) = conv (unitSeq + conv P I) B := by
    have hz : d (unitSeq + conv P I) = d (conv P I) := by funext n; simp [d, unitSeq]
    rw [hz, d_conv, row_cubic, conv_add, unit_conv]
    change (conv (conv P B) I) + B = B + (conv (conv P I) B)
    rw [conv_assoc, conv_comm B I, ← conv_assoc, add_comm]
  apply eq_of_deriv P _ B _ row_cubic h
  simp [P, rows, unitSeq, conv_zero, integ, I]

theorem row_binary (n : ℕ) : P (n+1) =
    ∑ i ∈ Finset.range (n+1), ((n+1).choose i : Polynomial ℕ) *
      P i * (X ^ (n-i) * P (n-i)) := by
  have hh := congrFun row_integral (n+1)
  simp only [Pi.add_apply, unitSeq, zero_add, conv_formula] at hh
  rw [Finset.sum_range_succ] at hh
  simp only [Nat.sub_self, integ, mul_zero, add_zero] at hh
  rw [hh]
  apply Finset.sum_congr rfl
  intro i hi
  have e : n+1-i = n-i+1 := by have := Finset.mem_range.mp hi; omega
  rw [e]; rfl
end

open Finset
noncomputable section

/-- Row lengths of a Young diagram in the staircase with outer diagonal of index n. -/
structure Stair (n : ℕ) where
  row : ℕ → ℕ
  anti : Antitone row
  bound : ∀ r, row r ≤ n-(r+1)

theorem Stair.ext_row {n} {u v : Stair n} (h : ∀ r, u.row r = v.row r) : u = v := by
  cases u; cases v; congr; funext r; exact h r

theorem Stair.zero_from {n} (u : Stair n) {r : ℕ} (h : n ≤ r+1) : u.row r = 0 := by
  have := u.bound r; omega

instance {n} : Finite (Stair n) := by
  let enc (t : Stair n) (i : Fin n) : Fin (n+1) :=
    ⟨t.row i, by have := t.bound i; omega⟩
  apply Finite.of_injective enc
  intro u v h
  apply Stair.ext_row
  intro r
  by_cases hr : r < n
  · exact congrArg Fin.val (congrFun h ⟨r,hr⟩)
  · rw [u.zero_from (by omega), v.zero_from (by omega)]

noncomputable instance {n} : Fintype (Stair n) := Fintype.ofFinite _

def emptyStair (n : ℕ) : Stair n := ⟨fun _ => 0, fun _ _ _ => le_rfl, fun _ => Nat.zero_le _⟩
instance : Unique (Stair 0) where
  default := emptyStair 0
  uniq u := Stair.ext_row fun r => u.zero_from (by omega)

/-- Last positive row touching the outer diagonal, or zero when there is no contact. -/
def contact {n} (t : Stair (n+1)) : ℕ :=
  ((Icc 1 n).filter (fun k => t.row (k-1) = n+1-k)).sup id
theorem contact_le {n} (t : Stair (n+1)) : contact t ≤ n := by
  apply Finset.sup_le
  intro k hk
  exact (mem_Icc.mp (mem_filter.mp hk).1).2
theorem contact_ge {n} (t : Stair (n+1)) {k} (h1 : 1 ≤ k) (hn : k ≤ n)
    (h : t.row (k-1) = n+1-k) : k ≤ contact t :=
  Finset.le_sup (f := id) (mem_filter.mpr ⟨mem_Icc.mpr ⟨h1,hn⟩,h⟩)
theorem contact_hits {n} (t : Stair (n+1)) (h : 0 < contact t) :
    t.row (contact t - 1) = n+1-contact t := by
  let A := (Icc 1 n).filter (fun k => t.row (k-1) = n+1-k)
  have hA : A.Nonempty := by
    by_contra! he
    have he' : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp (by simpa using he)
    change 0 < A.sup id at h
    simp [he'] at h
  have he : contact t = A.max' hA := by
    apply Nat.le_antisymm
    · apply Finset.sup_le
      intro k hk
      exact le_max' A k hk
    · exact le_sup (f := id) (max'_mem A hA)
  have hm := (mem_filter.mp (show contact t ∈ A by rw [he]; exact max'_mem A hA)).2
  exact hm

/-- Glue a rectangle, a diagram to its right, and a diagram below it. -/
def glue {n} (i : Fin (n+1)) (u : Stair i.val) (v : Stair (n-i.val)) : Stair (n+1) where
  row r := if r < i.val then n+1-i.val + u.row r else v.row (r-i.val)
  anti := by
    intro r s hrs
    dsimp
    split <;> split
    · exact Nat.add_le_add_left (u.anti hrs) _
    · omega
    · have hv := v.bound (s-i.val); omega
    · exact v.anti (by omega)
  bound := by
    intro r
    split
    · next h => have hu := u.bound r; have := i.isLt; omega
    · next h => have hv := v.bound (r-i.val); omega

theorem contact_glue {n} (i : Fin (n+1)) (u : Stair i.val) (v : Stair (n-i.val)) :
    contact (glue i u v) = i.val := by
  apply Nat.le_antisymm
  · apply Finset.sup_le
    intro k hk
    obtain ⟨hk1,hkn⟩ := mem_Icc.mp (mem_filter.mp hk).1
    have hhit := (mem_filter.mp hk).2
    change k ≤ i.val
    by_contra! h
    simp only [glue, if_neg (show ¬ k-1 < i.val by omega)] at hhit
    have hv := v.bound (k-1-i.val)
    omega
  · by_cases hz : i.val = 0
    · simp [hz]
    · apply contact_ge _ (by omega) (by have := i.isLt; omega)
      change (if i.val-1 < i.val then _ else _) = _
      rw [if_pos (by omega), u.zero_from (r := i.val-1) (by omega), Nat.add_zero]

private def rightPiece {n} (t : Stair (n+1)) : Stair (contact t) where
  row r := t.row r - (n+1-contact t)
  anti := fun _ _ h => Nat.sub_le_sub_right (t.anti h) _
  bound := by
    intro r
    have := t.bound r
    have := contact_le t
    omega
private def lowerPiece {n} (t : Stair (n+1)) : Stair (n-contact t) where
  row r := t.row (r+contact t)
  anti := fun _ _ h => t.anti (Nat.add_le_add_right h _)
  bound := by
    intro r
    have hb := t.bound (r+contact t)
    by_contra! h
    have hp : 0 < t.row (r+contact t) := by omega
    have hk : r+contact t+1 ≤ n := by omega
    have hhit : t.row ((r+contact t+1)-1) = n+1-(r+contact t+1) := by
      simp only [Nat.add_sub_cancel]; omega
    have := contact_ge t (k := r+contact t+1) (by omega) hk hhit
    omega

abbrev Pieces (n : ℕ) := Σ i : Fin (n+1), Stair i.val × Stair (n-i.val)

private theorem pair_heq {n} {a b : Fin (n+1)} (h : a = b)
    {u : Stair a.val} {u' : Stair b.val} {v : Stair (n-a.val)} {v' : Stair (n-b.val)}
    (hu : ∀ r, u.row r = u'.row r) (hv : ∀ r, v.row r = v'.row r) :
    HEq (u,v) (u',v') := by
  subst b
  rw [Stair.ext_row hu, Stair.ext_row hv]

noncomputable def dissect (n : ℕ) : Pieces n ≃ Stair (n+1) where
  toFun p := glue p.1 p.2.1 p.2.2
  invFun t := ⟨⟨contact t, by have := contact_le t; omega⟩, rightPiece t, lowerPiece t⟩
  right_inv t := by
    apply Stair.ext_row
    intro r
    change (if r < contact t then n+1-contact t + (t.row r - (n+1-contact t))
      else t.row ((r-contact t)+contact t)) = t.row r
    split
    · next hr =>
        have h := t.anti (show r ≤ contact t-1 by omega)
        rw [contact_hits t (by omega)] at h
        omega
    · next hr => rw [Nat.sub_add_cancel (by omega)]
  left_inv := by
    rintro ⟨i,u,v⟩
    have hi := contact_glue i u v
    have hfin : (⟨contact (glue i u v), by have := contact_le (glue i u v); omega⟩ : Fin (n+1)) = i := Fin.ext hi
    apply Sigma.ext hfin
    apply pair_heq hfin
    · intro r
      change (if r < i.val then n+1-i.val + u.row r else v.row (r-i.val)) - (n+1-contact (glue i u v)) = u.row r
      rw [hi]
      split
      · omega
      · next hr =>
          have hu := u.zero_from (r := r) (by omega)
          have hv := v.bound (r-i.val)
          omega
    · intro r
      change (if r+contact (glue i u v) < i.val then _ else _) = v.row r
      rw [hi, if_neg (by omega), Nat.add_sub_cancel]
end

open Finset
noncomputable section

private theorem exists_zero {n} (u : Stair n) : ∃ r, u.row r = 0 :=
  ⟨n, u.zero_from (by omega)⟩
def height {n} (u : Stair n) := Nat.find (exists_zero u)
theorem height_spec {n} (u : Stair n) : u.row (height u) = 0 := Nat.find_spec (exists_zero u)
theorem row_pos_iff {n} (u : Stair n) (r) : 0 < u.row r ↔ r < height u := by
  constructor
  · intro h; by_contra! he
    have := u.anti he; rw [height_spec] at this; omega
  · intro h
    have := Nat.find_min (exists_zero u) h
    omega
def diagram {n} (u : Stair n) := List.ofFn (fun r : Fin (height u) => u.row r)
theorem diagram_length {n} (u : Stair n) : (diagram u).length = height u := by simp [diagram]
theorem diagram_row {n} (u : Stair n) (r : ℕ) : (diagram u).getD r 0 = u.row r := by
  by_cases hr : r < height u
  · rw [List.getD_eq_getElem _ _ (by simpa [diagram_length] using hr)]
    simp [diagram]
  · rw [List.getD_eq_default _ _ (by simpa [diagram_length] using Nat.le_of_not_gt hr)]
    have := (row_pos_iff u r).not.mpr hr; omega
theorem diagram_pos {n} (u : Stair n) {x} (hx : x ∈ diagram u) : 0 < x := by
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  exact (row_pos_iff u i).mpr i.isLt

theorem pos_list_ext {a b : List ℕ} (ha : ∀ x ∈ a, 0 < x) (hb : ∀ x ∈ b, 0 < x)
    (eq : ∀ r, a.getD r 0 = b.getD r 0) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons b bs =>
      have := eq 0; simp at this; have := hb b (by simp); omega
  | cons a as ih =>
    cases b with
    | nil => have := eq 0; simp at this; have := ha a (by simp); omega
    | cons b bs =>
      have h : a = b := by simpa using eq 0
      rw [h]
      congr 1
      exact ih (fun x hx => ha x (by simp [hx])) (fun x hx => hb x (by simp [hx]))
          (fun r => by simpa using eq (r+1))

theorem diagram_glue {n} (i : Fin (n+1)) (u : Stair i.val) (v : Stair (n-i.val)) :
    diagram (glue i u v) =
      List.ofFn (fun r : Fin i.val => n+1-i.val + u.row r) ++ diagram v := by
  apply pos_list_ext (fun _ => diagram_pos _)
  · intro x hx
    rcases List.mem_append.mp hx with h | h
    · obtain ⟨r,rfl⟩ := List.mem_ofFn.mp h; have := i.isLt; omega
    · exact diagram_pos _ h
  · intro r
    rw [diagram_row]
    by_cases hr : r < i.val
    · rw [List.getD_append _ _ _ _ (by simpa using hr)]
      rw [List.getD_eq_getElem _ _ (by simpa using hr)]
      simp [glue,hr]
    · rw [List.getD_append_right _ _ _ _ (by simpa using Nat.le_of_not_gt hr)]
      rw [List.length_ofFn, diagram_row]
      simp [glue,hr]

theorem lower_glue {n} (i : Fin (n+1)) (u : Stair i.val) (v : Stair (n-i.val)) :
    (diagram (glue i u v)).drop i.val = diagram v := by
  rw [diagram_glue, List.drop_append]; simp

private theorem pos_filter_ofFn {s n} (u : Stair s) (hn : height u ≤ n) :
    ((List.ofFn (fun r : Fin n => u.row r)).filter (0 < ·)) = diagram u := by
  have e : List.ofFn (fun r : Fin n => u.row r) =
      diagram u ++ List.replicate (n-height u) 0 := by
    apply List.ext_getElem
    · simp [diagram_length]; omega
    · intro r hr hs
      by_cases h : r < height u
      · rw [List.getElem_append_left (by simpa [diagram_length] using h)]
        simp [diagram]
      · rw [List.getElem_append_right (by simpa [diagram_length] using Nat.le_of_not_gt h)]
        simp only [List.getElem_ofFn, List.getElem_replicate]
        have := (row_pos_iff u r).not.mpr h; omega
  rw [e, List.filter_append]
  simpa using (show ∀ a ∈ diagram u, 0 < a from fun _ hx => diagram_pos u hx)

theorem right_glue {n} (i : Fin (n+1)) (u : Stair i.val) (v : Stair (n-i.val)) :
    (((diagram (glue i u v)).map (fun x => x - (n+1-i.val))).filter (0 < ·)) = diagram u := by
  rw [diagram_glue, List.map_append, List.filter_append, ← List.ofFn_comp']
  have hv (x : ℕ) (hx : x ∈ diagram v) : x ≤ n+1-i.val := by
    obtain ⟨r,rfl⟩ := List.mem_ofFn.mp hx
    have := v.bound r; omega
  have hz : (((diagram v).map (fun x => x-(n+1-i.val))).filter (0 < ·)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro z hz; obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    have := hv x hx; simp [Nat.sub_eq_zero_of_le this]
  rw [hz, List.append_nil]
  simpa [Function.comp_def] using pos_filter_ofFn u (n := i.val) (by
    by_contra! h
    have hp := (row_pos_iff u i.val).mpr h
    have := u.zero_from (r := i.val) (by omega); omega)

def area {n} (u : Stair n) := (diagram u).sum
theorem row_sum {s n} (u : Stair s) (hn : height u ≤ n) :
    ∑ r : Fin n, u.row r = area u := by
  rw [← List.sum_ofFn]
  have h := pos_filter_ofFn u hn
  rw [area, ← h]
  generalize List.ofFn _ = l
  induction l with
  | nil => simp
  | cons a t ih => by_cases h : 0 < a <;> simp_all [Nat.eq_zero_of_not_pos]

theorem height_le {n} (u : Stair n) : height u ≤ n := by
  by_contra! h
  have := (row_pos_iff u n).mpr h
  have := u.zero_from (r := n) (by omega); omega

theorem area_glue {n} (i : Fin (n+1)) (u : Stair i.val) (v : Stair (n-i.val)) :
    area (glue i u v) = i.val * (n+1-i.val) + area u + area v := by
  change (diagram (glue i u v)).sum = _
  rw [diagram_glue, List.sum_append, List.sum_ofFn, Finset.sum_add_distrib,
    row_sum u (height_le u)]
  simp [area]

theorem bi_glue {n} (i : Fin (n+1)) (u : Stair i.val) (v : Stair (n-i.val))
    (hi : 0 < i.val) : bi (diagram (glue i u v)) = i.val := by
  let t := glue i u v
  have hic : contact t = i.val := contact_glue _ _ _
  have hit : t.row (i.val-1) = n+1-i.val := by
    have h := contact_hits t (by omega); rwa [hic] at h
  have hmem : i.val ∈ Icc 1 (diagram t).length := by
    rw [diagram_length, mem_Icc]
    have hpos : 0 < t.row (i.val-1) := by rw [hit]; have := i.isLt; omega
    have := (row_pos_iff t _).mp hpos; omega
  have hs (k : ℕ) (hk : k ∈ Icc 1 (diagram t).length) : score (diagram t) k ≤ n+1 := by
    obtain ⟨hk1,hk2⟩ := mem_Icc.mp hk
    have hp := (row_pos_iff t (k-1)).mpr (by rw [diagram_length] at hk2; omega)
    have hb := t.bound (k-1)
    simp only [score, diagram_row]; omega
  have his : score (diagram t) i.val = n+1 := by
    simp only [score, diagram_row, hit]; have := i.isLt; omega
  have hm : maxScore (diagram t) = n+1 :=
    le_antisymm (Finset.sup_le hs) (his.ge.trans (Finset.le_sup (f := score (diagram t)) hmem))
  change bi (diagram t) = _
  apply Nat.le_antisymm
  · apply Finset.sup_le
    intro k hk
    obtain ⟨hk', he⟩ := mem_filter.mp hk
    obtain ⟨hk1,hk2⟩ := mem_Icc.mp hk'
    rw [hm, score, diagram_row] at he
    have hp := (row_pos_iff t (k-1)).mpr (by rw [diagram_length] at hk2; omega)
    exact (contact_ge t hk1 (by omega) (by omega)).trans_eq hic
  · apply Finset.le_sup (f := id)
    exact mem_filter.mpr ⟨hmem,his.trans hm.symm⟩

theorem bj_glue {n} (i : Fin (n+1)) (u : Stair i.val) (v : Stair (n-i.val))
    (hi : 0 < i.val) : bj (diagram (glue i u v)) = n+1-i.val := by
  rw [bj, bi_glue i u v hi, diagram_row]
  change (if i.val-1 < i.val then _ else _) = _
  rw [if_pos (by omega), u.zero_from (r := i.val-1) (by omega), Nat.add_zero]
end

open Finset
noncomputable section

def tri : ℕ → ℕ
  | 0 => 0
  | n+1 => tri n + n

theorem tri_add (a b : ℕ) : tri (a+b) = tri a + tri b + a*b := by
  induction b with
  | zero => simp [tri]
  | succ b ih =>
    rw [Nat.add_succ, tri, ih, tri, Nat.mul_succ]; omega

theorem tri_split {n} (i : Fin (n+1)) :
    tri (n+1) = i.val*(n+1-i.val) + tri i.val + tri (n-i.val) + (n-i.val) := by
  have hi := i.isLt
  have e : n+1 = i.val+(n-i.val+1) := by omega
  conv_lhs => rw [e, tri_add, tri]
  rw [show n+1-i.val = n-i.val+1 by omega]
  omega

theorem tri_closed (n : ℕ) : tri n = n*(n-1)/2 := by
  have h : 2*tri n = n*(n-1) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      cases n with
      | zero => rfl
      | succ n =>
        simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero] at ih ⊢
        rw [tri, Nat.mul_add, ih]; ring
  omega

theorem diagram_zero {n} (u : Stair n) (h : n = 0) : diagram u = [] := by
  subst n
  apply pos_list_ext (fun _ => diagram_pos _) (by simp)
  intro r
  rw [diagram_row, List.getD_nil, u.zero_from (by omega)]

theorem area_le {n} (t : Stair n) : area t ≤ tri n := by
  induction n using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => simp [area, diagram_zero t rfl, tri]
    | succ n =>
      obtain ⟨⟨i,u,v⟩,rfl⟩ := (dissect n).surjective t
      change area (glue i u v) ≤ _
      rw [area_glue, tri_split i]
      have h₁ := ih i.val i.isLt u
      have h₂ := ih (n-i.val) (by omega) v
      omega

private theorem glue_none {n} (i : Fin (n+1)) (u : Stair i.val) (v : Stair (n-i.val))
    (hi : i.val = 0) : diagram (glue i u v) = diagram v := by
  rw [diagram_glue]
  have he : List.ofFn (fun r : Fin i.val => n+1-i.val+u.row r) = [] :=
    List.eq_nil_of_length_eq_zero (by simpa using hi)
  rw [he, List.nil_append]

private theorem step_weight {n} (i : Fin (n+1)) (u : Stair i.val) (v : Stair (n-i.val))
    (hi : 0 < i.val) (k : ℕ) :
    fF (k+1) (diagram (glue i u v)) =
    (n+1).choose i.val * fF k (diagram u) * fF k (diagram v) := by
  have he : diagram (glue i u v) ≠ [] := by
    intro hh; have hl := congrArg List.length hh
    rw [diagram_glue, List.length_append, List.length_ofFn, List.length_nil] at hl
    omega
  rw [fF, if_neg he, bi_glue i u v hi, bj_glue i u v hi, lower_glue, right_glue]
  have h := i.isLt
  rw [show i.val+(n+1-i.val) = n+1 by omega, Nat.choose_symm (by omega : i.val ≤ n+1)]
  ac_rfl

/-- The extra recursion fuel in the registered definition has no effect once it covers the diagram. -/
theorem weight_stable {n} (t : Stair n) {k : ℕ} (hk : area t ≤ k) :
    fF k (diagram t) = f (diagram t) := by
  induction n using Nat.strong_induction_on generalizing k with
  | h s ih =>
    cases s with
    | zero =>
      rw [diagram_zero t rfl]
      cases k <;> simp [f,fF]
    | succ n =>
      obtain ⟨⟨i,u,v⟩,rfl⟩ := (dissect n).surjective t
      change fF k (diagram (glue i u v)) = _
      change area (glue i u v) ≤ k at hk
      by_cases hi : i.val = 0
      · have hd := glue_none i u v hi
        change fF k (diagram (glue i u v)) = f (diagram (glue i u v))
        rw [hd]
        apply ih (n-i.val) (by omega) v
        simpa only [area,hd] using hk
      · have hi' : 0 < i.val := Nat.pos_of_ne_zero hi
        have hr : 0 < i.val * (n+1-i.val) := Nat.mul_pos hi' (by have := i.isLt; omega)
        have ha := area_glue i u v
        change fF k (diagram (glue i u v)) =
          fF (area (glue i u v)) (diagram (glue i u v))
        obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
        generalize he : area (glue i u v) = a
        obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show a ≠ 0 by omega)
        rw [step_weight i u v hi', step_weight i u v hi',
          ih i.val i.isLt u (by omega : area u ≤ l),
          ih (n-i.val) (by omega) v (by omega : area v ≤ l),
          ih i.val i.isLt u (by omega : area u ≤ b),
          ih (n-i.val) (by omega) v (by omega : area v ≤ b)]

theorem weight_glue {n} (i : Fin (n+1)) (u : Stair i.val) (v : Stair (n-i.val)) :
    f (diagram (glue i u v)) = (n+1).choose i.val * f (diagram u) * f (diagram v) := by
  by_cases hi : i.val = 0
  · rw [glue_none i u v hi, diagram_zero u hi, show (n+1).choose i.val = 1 by rw [hi, Nat.choose_zero_right]]
    simp [f,fF]
  · have hi' : 0 < i.val := Nat.pos_of_ne_zero hi
    have hr : 0 < i.val * (n+1-i.val) := Nat.mul_pos hi' (by have := i.isLt; omega)
    have ha := area_glue i u v
    change fF (area (glue i u v)) _ = _
    generalize he : area (glue i u v) = a
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show a ≠ 0 by omega)
    rw [step_weight i u v hi', weight_stable u (by omega), weight_stable v (by omega)]
end

open Finset
noncomputable section

private def partList {m} (p : Nat.Partition m) := p.parts.sort (· ≥ ·)
private theorem part_sum {m} (p : Nat.Partition m) : (partList p).sum = m := by
  have h := congrArg Multiset.sum (Multiset.sort_eq p.parts (· ≥ ·))
  exact h.trans p.parts_sum

private theorem list_bound (l : List ℕ) (hp : ∀ x ∈ l, 0 < x) {r : ℕ}
    (hr : r < l.length) : r + l.getD r 0 ≤ l.sum := by
  induction l generalizing r with
  | nil => simp at hr
  | cons a t ih =>
    have ha := hp a (by simp)
    cases r with
    | zero => simp
    | succ r =>
      simp only [List.length_cons, Nat.succ_lt_succ_iff] at hr
      have h := ih (fun x hx => hp x (by simp [hx])) hr
      simp only [List.getD_cons_succ, List.sum_cons]
      omega

private def stairOfPart {m n} (h : m < n) (p : Nat.Partition m) : Stair n where
  row r := (partList p).getD r 0
  anti := by
    intro r s hrs
    change (partList p).getD s 0 ≤ (partList p).getD r 0
    by_cases hs : s < (partList p).length
    · have hr : r < (partList p).length := by omega
      rw [List.getD_eq_getElem _ _ hs, List.getD_eq_getElem _ _ hr]
      have hsrt : (partList p).SortedGE := List.sortedGE_iff_pairwise.mpr (Multiset.pairwise_sort _ _)
      exact hsrt (show (⟨r,hr⟩ : Fin (partList p).length) ≤ ⟨s,hs⟩ from hrs)
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hs)]; omega
  bound := by
    intro r
    by_cases hr : r < (partList p).length
    · have hh := list_bound (partList p)
          (fun _ hx => p.parts_pos ((Multiset.mem_sort _).mp hx)) hr
      rw [part_sum] at hh
      omega
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hr)]; omega

private theorem diagram_part {m n} (h : m < n) (p : Nat.Partition m) :
    diagram (stairOfPart h p) = partList p := by
  apply pos_list_ext (fun _ => diagram_pos _) (fun _ hx => p.parts_pos ((Multiset.mem_sort _).mp hx))
  exact diagram_row _

private def asPart {m n} (t : { t : Stair n // area t = m }) : Nat.Partition m where
  parts := diagram t.val
  parts_pos := fun h => diagram_pos t.val h
  parts_sum := t.property

private theorem partList_asPart {m n} (t : { t : Stair n // area t = m }) :
    partList (asPart t) = diagram t.val := by
  change Multiset.sort (↑(diagram t.val) : Multiset ℕ) (· ≥ ·) = _
  rw [Multiset.coe_sort]
  apply List.mergeSort_eq_self
  apply List.sortedGE_iff_pairwise.mp
  intro a b h
  have hh := t.val.anti (show a.val ≤ b.val from h)
  rwa [← diagram_row t.val a.val, ← diagram_row t.val b.val,
    List.getD_eq_getElem _ _ a.isLt, List.getD_eq_getElem _ _ b.isLt] at hh

/-- Every partition of m fits once the staircase index exceeds m. -/
noncomputable def partsEquiv {m n} (h : m < n) :
    { t : Stair n // area t = m } ≃ Nat.Partition m where
  toFun := asPart
  invFun p := ⟨stairOfPart h p, by rw [area, diagram_part, part_sum]⟩
  left_inv t := by
    apply Subtype.ext
    apply Stair.ext_row
    intro r
    change (partList (asPart t)).getD r 0 = t.val.row r
    rw [partList_asPart, diagram_row]
  right_inv p := by
    apply Nat.Partition.ext
    change (↑(diagram (stairOfPart h p)) : Multiset ℕ) = p.parts
    rw [diagram_part]
    exact Multiset.sort_eq p.parts _

theorem weight_partsEquiv {m n} (h : m < n) (t : { t : Stair n // area t = m }) :
    f (diagram t.val) = f (((partsEquiv h) t).parts.sort (· ≥ ·)) :=
  congrArg f (partList_asPart t).symm
end

open Polynomial Finset
noncomputable section

def term {n} (t : Stair n) : Polynomial ℕ :=
  C (f (diagram t)) * X ^ (tri n - area t)

private theorem term_glue {n} (i : Fin (n+1)) (u : Stair i.val) (v : Stair (n-i.val)) :
    term (glue i u v) = ((n+1).choose i.val : Polynomial ℕ) * term u *
      (X ^ (n-i.val) * term v) := by
  have ht := tri_split i
  have ha := area_glue i u v
  have he : tri (n+1) - area (glue i u v) =
      (tri i.val - area u) + ((n-i.val) + (tri (n-i.val) - area v)) := by
    have := area_le u; have := area_le v; omega
  simp only [term, weight_glue, he, map_mul, pow_add]
  rw [show C ((n+1).choose i.val) = ((n+1).choose i.val : Polynomial ℕ) from
    map_natCast (Polynomial.C : ℕ →+* Polynomial ℕ) ((n+1).choose i.val)]
  ring

/-- The whole row is the generating polynomial of the staircase diagrams by complementary area. -/
theorem row_staircase (n : ℕ) : P n = ∑ t : Stair n, term t := by
  classical
  induction n using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero =>
      simp [P, rows, term, diagram_zero _ rfl, f, fF, tri]
    | succ n =>
      rw [row_binary, ← (dissect n).sum_comp term, Finset.sum_range _]
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro i _
      rw [Fintype.sum_prod_type]
      rw [ih i.val i.isLt, ih (n-i.val) (by omega)]
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro v _
      exact (term_glue i u v).symm

theorem coefficient_by_area (m n : ℕ) (hm : m ≤ tri n) :
    (P n).coeff (tri n - m) = ∑ t : Stair n, if area t = m then f (diagram t) else 0 := by
  rw [row_staircase, Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro t _
  rw [term, C_mul_X_pow_eq_monomial, coeff_monomial]
  exact if_congr (by have := area_le t; omega) rfl rfl

end

open Polynomial Finset
noncomputable section

/-- Row n already has the conjectured coefficient as soon as n > m. -/
theorem stabilized (m n : ℕ) (hn : m < n) :
    (P n).coeff (n*(n-1)/2-m) = ∑ p : Nat.Partition m, f (p.parts.sort (· ≥ ·)) := by
  classical
  have hm : m ≤ tri n := by
    cases n with
    | zero => omega
    | succ n => rw [tri]; omega
  rw [← tri_closed, coefficient_by_area _ _ hm, ← Finset.sum_filter]
  rw [Finset.sum_subtype (p := fun t : Stair n => area t = m) _ (by simp)]
  exact Fintype.sum_equiv (partsEquiv hn) _ _ (weight_partsEquiv hn)

theorem eventual_eq :
    ∀ m : ℕ, ∀ᶠ n in Filter.atTop,
      (P n).coeff (n * (n - 1) / 2 - m) =
        ∑ p : Nat.Partition m, f (p.parts.sort (· ≥ ·)) := by
  intro m
  exact Filter.eventually_atTop.mpr ⟨m+1, fun n hn => stabilized m n (by omega)⟩
end

end A232434Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a232434.main := A232434Proof.eventual_eq
