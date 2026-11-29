import OMAStatements.S_oeis_a270668
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.List.OfFn
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Matrix.Basic
import Mathlib.RingTheory.PowerSeries.Basic

/-! # Perfect matchings as local arrows

A domino points from each of its cells to the other. On a board with a prescribed
hole the center points to itself. Conversely, local arrows with opposite arrows
at their destinations determine a unique involutive partner map. -/
namespace Conjectures.Domino

inductive Dir | idle | west | east | down | up deriving DecidableEq, Repr

instance : Fintype Dir where
  elems := {.idle,.west,.east,.down,.up}
  complete d := by cases d <;> decide

def Dir.flip : Dir → Dir
  | .idle => .idle | .west => .east | .east => .west | .down => .up | .up => .down

abbrev Row := Fin 5
abbrev Board (w : ℕ) := Fin w × Row

def Moves {w : ℕ} (d : Dir) (p q : Board w) : Prop :=
  match d with
  | .idle => q=p
  | .west => q.2=p.2 ∧ q.1.val+1=p.1.val
  | .east => q.2=p.2 ∧ p.1.val+1=q.1.val
  | .down => q.1=p.1 ∧ q.2.val+1=p.2.val
  | .up => q.1=p.1 ∧ p.2.val+1=q.2.val

theorem moves_flip {w : ℕ} {d : Dir} {p q : Board w} (h : Moves d p q) :
    Moves d.flip q p := by cases d <;> simp_all [Moves,Dir.flip,eq_comm,and_comm]

theorem unique_direction {w : ℕ} {p q : Board w} {d e : Dir}
    (h : Moves d p q) (k : Moves e p q) : d=e := by
  cases d <;> cases e <;> simp_all [Moves,Prod.ext_iff,Fin.ext_iff] <;> omega

theorem unique_neighbor {w : ℕ} {p q r : Board w} {d : Dir}
    (h : Moves d p q) (k : Moves d p r) : q=r := by
  cases d <;> simp_all [Moves,Prod.ext_iff,Fin.ext_iff] <;> omega

def Adjacent {w : ℕ} (p q : Board w) : Prop :=
  (p.1=q.1 ∧ (p.2.val+1=q.2.val ∨ q.2.val+1=p.2.val)) ∨
  (p.2=q.2 ∧ (p.1.val+1=q.1.val ∨ q.1.val+1=p.1.val))

theorem adjacent_iff {w : ℕ} {p q : Board w} : Adjacent p q ↔ ∃ d, d≠.idle ∧ Moves d p q := by
  constructor
  · rintro (⟨h,h'|h'⟩|⟨h,h'|h'⟩)
    · exact ⟨.up,by decide,h.symm,h'⟩
    · exact ⟨.down,by decide,h.symm,h'⟩
    · exact ⟨.east,by decide,h.symm,h'⟩
    · exact ⟨.west,by decide,h.symm,h'⟩
  · rintro ⟨d,hn,h⟩
    cases d <;> simp_all [Adjacent,Moves,eq_comm]

def IsHole {w : ℕ} (mid : ℕ) (p : Board w) := p.1.val=mid ∧ p.2.val=2

def Tiling {w : ℕ} (mid : ℕ) (f : Board w → Board w) : Prop :=
  ∀ p, (IsHole mid p → f p=p) ∧ (¬IsHole mid p → Adjacent p (f p) ∧ f (f p)=p)

def Local {w : ℕ} (mid : ℕ) (v : Board w → Dir) : Prop :=
  ∀ p, (v p=.idle ↔ IsHole mid p) ∧ ∃ q, Moves (v p) p q ∧ v q=(v p).flip

noncomputable def readArrow {w : ℕ} (p q : Board w) : Dir := by
  classical
  exact if h : ∃ d, Moves d p q then h.choose else .idle

theorem read_moves {w : ℕ} {d : Dir} {p q : Board w} (h : Moves d p q) :
    readArrow p q=d := by
  unfold readArrow
  rw [dif_pos (show ∃ d, Moves d p q from ⟨d,h⟩)]
  exact unique_direction (p:=p) (q:=q) (Classical.choose_spec (show ∃ e, Moves e p q from ⟨d,h⟩)) h

theorem tiling_moves {w mid : ℕ} {f : Board w → Board w} (hf : Tiling mid f) (p : Board w) :
    Moves (readArrow p (f p)) p (f p) := by
  by_cases hp : IsHole mid p
  · rw [(hf p).1 hp,read_moves (d:=.idle) (p:=p) (q:=p) rfl]
    rfl
  · obtain ⟨d,_,hd⟩:=adjacent_iff.mp ((hf p).2 hp).1
    rwa [read_moves hd]

theorem tiling_local {w mid : ℕ} {f : Board w → Board w} (hf : Tiling mid f) :
    Local mid (fun p => readArrow p (f p)) := by
  intro p
  dsimp only
  have hm:=tiling_moves hf p
  refine ⟨⟨?_,?_⟩,f p,hm,?_⟩
  · intro he
    by_contra hn
    obtain ⟨d,hd,hm'⟩:=adjacent_iff.mp ((hf p).2 hn).1
    exact hd ((read_moves hm').symm.trans he)
  · intro hp
    rw [(hf p).1 hp]
    exact read_moves (d:=.idle) rfl
  · have inv : f (f p)=p := by
      by_cases hp : IsHole mid p
      · rw [(hf p).1 hp,(hf p).1 hp]
      · exact ((hf p).2 hp).2
    rw [inv]
    exact read_moves (moves_flip hm)

noncomputable def neighbor {w mid : ℕ} {v : Board w → Dir} (hv : Local mid v) (p : Board w) :=
  ((hv p).2).choose

theorem neighbor_spec {w mid : ℕ} {v : Board w → Dir} (hv : Local mid v) (p : Board w) :
    Moves (v p) p (neighbor hv p) ∧ v (neighbor hv p)=(v p).flip := ((hv p).2).choose_spec

theorem neighbor_tiling {w mid : ℕ} {v : Board w → Dir} (hv : Local mid v) :
    Tiling mid (neighbor hv) := by
  intro p
  have hp:=neighbor_spec hv p
  constructor
  · intro hh
    have h:=hp.1
    rwa [(hv p).1.mpr hh] at h
  · intro hh
    refine ⟨adjacent_iff.mpr ⟨_,fun h => hh ((hv p).1.mp h),hp.1⟩,?_⟩
    have h:=(neighbor_spec hv (neighbor hv p)).1
    rw [hp.2] at h
    exact unique_neighbor h (moves_flip hp.1)

noncomputable def tilingEquiv (w mid : ℕ) :
    {f : Board w → Board w // Tiling mid f} ≃ {v : Board w → Dir // Local mid v} where
  toFun f := ⟨_,tiling_local f.2⟩
  invFun v := ⟨_,neighbor_tiling v.2⟩
  left_inv f := by
    apply Subtype.ext; funext p
    exact unique_neighbor (neighbor_spec (tiling_local f.2) p).1 (tiling_moves f.2 p)
  right_inv v := by
    apply Subtype.ext; funext p
    exact read_moves (neighbor_spec v.2 p).1

end Conjectures.Domino

/-! # Five-cell columns and boundary masks

A bit at a vertical cut records a horizontal domino crossing in that row.
The masks computed independently from the two adjacent columns must agree.
A vertical pair or prescribed hole is checked within its own column. -/
namespace Conjectures.Domino

abbrev Col := Dir × Dir × Dir × Dir × Dir
abbrev Mask := Fin 32

def row (c : Col) : Row → Dir := ![c.1,c.2.1,c.2.2.1,c.2.2.2.1,c.2.2.2.2]
def pack (f : Row → Dir) : Col := (f 0,f 1,f 2,f 3,f 4)
@[simp] theorem row_pack (f : Row → Dir) (y : Row) : row (pack f) y=f y := by
  fin_cases y <;> rfl
@[simp] theorem pack_row (c : Col) : pack (row c)=c := rfl

def bits (a b c d e : Bool) : Mask :=
  ⟨a.toNat+2*b.toNat+4*c.toNat+8*d.toNat+16*e.toNat,by
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide⟩

def bit (p : Mask) (y : Row) := p.val.testBit y.val

def side (c : Col) (d : Dir) : Mask :=
  bits (c.1==d) (c.2.1==d) (c.2.2.1==d) (c.2.2.2.1==d) (c.2.2.2.2==d)

theorem bit_bits : ∀ a b c d e : Bool, ∀ y : Row,
    bit (bits a b c d e) y=(![a,b,c,d,e] y) := by decide

@[simp] theorem bit_side (c : Col) (d : Dir) (y : Row) :
    bit (side c d) y=true ↔ row c y=d := by
  unfold side
  rw [bit_bits]
  fin_cases y <;> simp [row]

theorem mask_ext : ∀ l r : Mask, (∀ y, bit l y=true ↔ bit r y=true) → l=r := by
  set_option maxRecDepth 12000 in decide

@[simp] theorem bit_zero : ∀ y : Row, bit 0 y=false := by decide

def Vertical (hole : Bool) (c : Col) : Prop :=
  ∀ y : Row, (row c y=.idle ↔ hole=true ∧ y.val=2) ∧
    (row c y=.up → ∃ z : Row, y.val+1=z.val ∧ row c z=.down) ∧
    (row c y=.down → ∃ z : Row, z.val+1=y.val ∧ row c z=.up)

instance (h : Bool) (c : Col) : Decidable (Vertical h c) := by unfold Vertical; infer_instance

def Horizontal {w : ℕ} (v : Fin w → Col) : Prop :=
  ∀ (x : Fin w) (y : Row),
    (row (v x) y=.east → ∃ z : Fin w, x.val+1=z.val ∧ row (v z) y=.west) ∧
    (row (v x) y=.west → ∃ z : Fin w, z.val+1=x.val ∧ row (v z) y=.east)

theorem local_iff {w mid : ℕ} (v : Fin w → Col) :
    Local mid (fun p => row (v p.1) p.2) ↔
      (∀ x : Fin w, Vertical (decide (x.val=mid)) (v x)) ∧ Horizontal v := by
  constructor
  · intro h
    have hm (x : Fin w) (y : Row) := (h (x,y)).2
    constructor
    · intro x y
      refine ⟨by simpa [IsHole] using (h (x,y)).1,?_,?_⟩
      · intro hd
        obtain ⟨⟨z,t⟩,ha,hb⟩:=hm x y
        simp [hd,Moves,Dir.flip] at ha hb
        obtain ⟨rfl,he⟩:=ha
        exact ⟨_,he,hb⟩
      · intro hd
        obtain ⟨⟨z,t⟩,ha,hb⟩:=hm x y
        simp [hd,Moves,Dir.flip] at ha hb
        obtain ⟨rfl,he⟩:=ha
        exact ⟨_,he,hb⟩
    · intro x y
      constructor <;> intro hd <;> obtain ⟨⟨z,t⟩,ha,hb⟩:=hm x y <;>
        simp [hd,Moves,Dir.flip] at ha hb <;> obtain ⟨rfl,he⟩:=ha <;> exact ⟨_,he,hb⟩
  · rintro ⟨hv,hh⟩ ⟨x,y⟩
    dsimp only
    refine ⟨by simpa [IsHole] using (hv x y).1,?_⟩
    cases hd : row (v x) y with
    | idle => exact ⟨(x,y),rfl,hd⟩
    | west =>
      obtain ⟨z,hz,h⟩:=(hh x y).2 hd
      exact ⟨(z,y),⟨rfl,hz⟩,h⟩
    | east =>
      obtain ⟨z,hz,h⟩:=(hh x y).1 hd
      exact ⟨(z,y),⟨rfl,hz⟩,h⟩
    | down =>
      obtain ⟨z,hz,h⟩:=(hv x y).2.2 hd
      exact ⟨(x,z),⟨rfl,hz⟩,h⟩
    | up =>
      obtain ⟨z,hz,h⟩:=(hv x y).2.1 hd
      exact ⟨(x,z),⟨rfl,hz⟩,h⟩

def Joined {w : ℕ} (l r : Mask) (v : Fin w → Col) : Prop :=
  Fin.cons (α:=fun _ => Mask) l (fun i => side (v i) .east) = Fin.snoc (α:=fun _ => Mask) (fun i => side (v i) .west) r

theorem before_bit {w : ℕ} (v : Fin w → Col) (j : Fin (w+1)) (y : Row) :
    bit (Fin.cons (α:=fun _ => Mask) (0 : Mask) (fun i => side (v i) .east) j) y=true ↔
      ∃ x : Fin w, x.val+1=j.val ∧ row (v x) y=.east := by
  induction j using Fin.cases with
  | zero => simp
  | succ i =>
    simp only [Fin.cons_succ,bit_side,Fin.val_succ,Nat.add_right_cancel_iff,← Fin.ext_iff]
    simp

theorem after_bit {w : ℕ} (v : Fin w → Col) (j : Fin (w+1)) (y : Row) :
    bit (Fin.snoc (α:=fun _ => Mask) (fun i => side (v i) .west) (0 : Mask) j) y=true ↔
      ∃ x : Fin w, x.val=j.val ∧ row (v x) y=.west := by
  induction j using Fin.lastCases with
  | last =>
    simp only [Fin.snoc_last,bit_zero,Bool.false_eq_true,Fin.val_last,false_iff,not_exists,
      not_and]
    intro x hx
    omega
  | cast i =>
    simp only [Fin.snoc_castSucc,bit_side,Fin.val_castSucc,← Fin.ext_iff]
    simp

theorem joined_iff {w : ℕ} (v : Fin w → Col) : Joined 0 0 v ↔ Horizontal v := by
  have eqv (j : Fin (w+1)) (y : Row) (h : Joined 0 0 v) :=
    (before_bit v j y).symm.trans ((congrArg (fun k : Fin (w+1) → Mask => bit (k j) y) h) ▸ (after_bit v j y))
  constructor
  · intro h x y
    constructor
    · intro hd
      exact (eqv x.succ y h).mp ⟨x,rfl,hd⟩ |>.imp fun z hz => ⟨hz.1.symm,hz.2⟩
    · intro hd
      exact (eqv x.castSucc y h).mpr ⟨x,rfl,hd⟩
  · intro h
    funext j
    apply mask_ext
    intro y
    rw [before_bit,after_bit]
    constructor
    · rintro ⟨x,hx,hd⟩
      obtain ⟨z,hz,hh⟩:=(h x y).1 hd
      exact ⟨z,hz.symm.trans hx,hh⟩
    · rintro ⟨x,hx,hd⟩
      obtain ⟨z,hz,hh⟩:=(h x y).2 hd
      exact ⟨z,hz.trans hx,hh⟩

end Conjectures.Domino

/-! # Recovering a column from its boundary masks

Scan upwards from the bottom. A horizontal arrow or the hole is prescribed.
Every other cell completes a vertical domino from below or starts one upwards.
Consequently each pair of masks allows at most one column. -/
namespace Conjectures.Domino

def nextDir (west east hole : Bool) (prev : Dir) : Dir :=
  if west then .west else if east then .east else if hole then .idle
  else if prev==.up then .down else .up

def recover (h : Bool) (l r : Mask) : Col :=
  let d0 := nextDir (bit l 0) (bit r 0) false .idle
  let d1 := nextDir (bit l 1) (bit r 1) false d0
  let d2 := nextDir (bit l 2) (bit r 2) h d1
  let d3 := nextDir (bit l 3) (bit r 3) false d2
  let d4 := nextDir (bit l 4) (bit r 4) false d3
  (d0,d1,d2,d3,d4)

def ColumnFits (h : Bool) (l r : Mask) (c : Col) : Prop :=
  Vertical h c ∧ side c .west=l ∧ side c .east=r

instance (h : Bool) (l r : Mask) (c : Col) : Decidable (ColumnFits h l r c) := by
  unfold ColumnFits; infer_instance

def allowed (h : Bool) (l r : Mask) : Bool := decide (ColumnFits h l r (recover h l r))

theorem bit_side_value (c : Col) (d : Dir) (y : Row) : bit (side c d) y=(row c y==d) := by
  apply Bool.eq_iff_iff.mpr
  simp

theorem next_correct (d prev : Dir) (hole : Bool) (hh : d=.idle ↔ hole=true)
    (hp : d=.down ↔ prev=.up) : nextDir (d==.west) (d==.east) hole prev=d := by
  cases d <;> cases prev <;> cases hole <;> simp_all [nextDir]

theorem down_up {h : Bool} {c : Col} (hc : Vertical h c) (i j : Row)
    (hij : i.val+1=j.val) : row c j=.down ↔ row c i=.up := by
  constructor
  · intro hd
    obtain ⟨z,hz,hh⟩:=(hc j).2.2 hd
    have : z=i := Fin.ext (by omega)
    rwa [this] at hh
  · intro hd
    obtain ⟨z,hz,hh⟩:=(hc i).2.1 hd
    have : z=j := Fin.ext (by omega)
    rwa [this] at hh

/-- The same vertical matching test written as five hole tests, four interior
seam tests and two exterior boundary tests. -/
def verticalBits (h : Bool) (c : Col) : Bool :=
  let (a,b,d,e,f):=c
  a != .idle && b != .idle && (d==.idle)==h && e != .idle && f != .idle &&
    a != .down && f != .up && ((a==.up)==(b==.down)) && ((b==.up)==(d==.down)) &&
    ((d==.up)==(e==.down)) && ((e==.up)==(f==.down))

theorem vertical_bits_iff (h : Bool) (c : Col) : verticalBits h c=true ↔ Vertical h c := by
  let f := row c
  have equiv_bool (a b : Bool) : (a==b)=true ↔ (a=true ↔ b=true) := by cases a <;> cases b <;> decide
  have eqv : verticalBits h c=true ↔
      f 0≠.idle ∧ f 1≠.idle ∧ (f 2=.idle ↔ h=true) ∧ f 3≠.idle ∧ f 4≠.idle ∧
      f 0≠.down ∧ f 4≠.up ∧ (f 0=.up ↔ f 1=.down) ∧ (f 1=.up ↔ f 2=.down) ∧
      (f 2=.up ↔ f 3=.down) ∧ (f 3=.up ↔ f 4=.down) := by
    simp only [verticalBits,Bool.and_eq_true, bne_iff_ne,equiv_bool,beq_iff_eq]
    simp [f,row,and_assoc]
  rw [eqv]
  constructor
  · rintro ⟨a,b,d,e,g,s,t,u,v,w,z⟩ y
    change (f y=.idle ↔ h=true ∧ y.val=2) ∧
      (f y=.up → ∃ j : Row, y.val+1=j.val ∧ f j=.down) ∧
      (f y=.down → ∃ j : Row, j.val+1=y.val ∧ f j=.up)
    fin_cases y
    · exact ⟨by simp [a],fun hu => ⟨1,rfl,u.mp hu⟩,fun hd => (s hd).elim⟩
    · exact ⟨by simp [b],fun hu => ⟨2,rfl,v.mp hu⟩,fun hd => ⟨0,rfl,u.mpr hd⟩⟩
    · exact ⟨by simpa using d,fun hu => ⟨3,rfl,w.mp hu⟩,fun hd => ⟨1,rfl,v.mpr hd⟩⟩
    · exact ⟨by simp [e],fun hu => ⟨4,rfl,z.mp hu⟩,fun hd => ⟨2,rfl,w.mpr hd⟩⟩
    · exact ⟨by simp [g],fun hu => (t hu).elim,fun hd => ⟨3,rfl,z.mpr hd⟩⟩
  · intro hv
    refine ⟨?_,?_,?_,?_,?_,?_,?_,(down_up hv 0 1 rfl).symm,(down_up hv 1 2 rfl).symm,
      (down_up hv 2 3 rfl).symm,(down_up hv 3 4 rfl).symm⟩
    · simpa [f] using (hv 0).1
    · simpa [f] using (hv 1).1
    · simpa [f] using (hv 2).1
    · simpa [f] using (hv 3).1
    · simpa [f] using (hv 4).1
    · intro hd; obtain ⟨j,hj,_⟩:=(hv 0).2.2 hd; change j.val+1=0 at hj; omega
    · intro hu; obtain ⟨j,hj,_⟩:=(hv 4).2.1 hu; change 4+1=j.val at hj; omega

def legal (h : Bool) (l r : Mask) : Bool :=
  let c:=recover h l r
  verticalBits h c && (side c .west==l) && (side c .east==r)

theorem legal_iff (h : Bool) (l r : Mask) : allowed h l r=true ↔ legal h l r=true := by
  rw [allowed,decide_eq_true_eq]
  simp [legal,ColumnFits,vertical_bits_iff,and_assoc]

theorem recover_valid (h : Bool) (c : Col) (hc : Vertical h c) :
    recover h (side c .west) (side c .east)=c := by
  have step (y : Row) (hole : Bool) (prev : Dir)
      (hh : hole=true ↔ h=true ∧ y.val=2) (hd : row c y=.down ↔ prev=.up) :
      nextDir (bit (side c .west) y) (bit (side c .east) y) hole prev=row c y := by
    rw [bit_side_value,bit_side_value]
    exact next_correct _ _ _ ((hc y).1.trans hh.symm) hd
  have zero : row c 0≠.down := by
    intro he
    obtain ⟨z,hz,_⟩:=(hc 0).2.2 he
    change z.val+1=0 at hz
    omega
  dsimp only [recover]
  rw [step 0 false .idle (by simp) (by simp [zero]),
    step 1 false _ (by simp) (down_up hc 0 1 rfl),
    step 2 h _ (by simp) (down_up hc 1 2 rfl),
    step 3 false _ (by simp) (down_up hc 2 3 rfl),
    step 4 false _ (by simp) (down_up hc 3 4 rfl)]
  rfl

theorem fits_recover {h : Bool} {l r : Mask} {c : Col} (hc : ColumnFits h l r c) :
    recover h l r=c := by
  obtain ⟨hv,rfl,rfl⟩:=hc
  exact recover_valid _ _ hv

theorem column_card (h : Bool) (l r : Mask) :
    Fintype.card {c : Col // ColumnFits h l r c} = if allowed h l r then 1 else 0 := by
  classical
  by_cases hh : allowed h l r=true
  · rw [if_pos hh,Fintype.card_eq_one_iff]
    exact ⟨⟨_,of_decide_eq_true hh⟩,fun c => Subtype.ext (fits_recover c.2).symm⟩
  · rw [if_neg hh,Fintype.card_eq_zero_iff]
    exact ⟨fun c => hh (decide_eq_true (fits_recover c.2 ▸ c.2))⟩

end Conjectures.Domino

/-! # Counting strips by transfer matrices

Splitting off the first column partitions the tilings by the mask at the
first interior cut. Within each part the first-column choice and the
remaining strip are independent. Iteration gives a matrix product. -/
namespace Conjectures.Domino
open Matrix
open scoped Classical BigOperators

def Good {w : ℕ} (flags : Fin w → Bool) (l r : Mask) (v : Fin w → Col) : Prop :=
  (∀ x, Vertical (flags x) (v x)) ∧ Joined l r v

theorem joined_cons {n : ℕ} (c : Col) (v : Fin n → Col) (l r : Mask) :
    Joined l r (Fin.cons (α:=fun _ => Col) c v) ↔
      side c .west=l ∧ Joined (side c .east) r v := by
  have eqs (d : Dir) : (fun i => side (Fin.cons (α:=fun _ => Col) c v i) d) =
      Fin.cons (α:=fun _ => Mask) (side c d) (fun i => side (v i) d) := by
    funext i; induction i using Fin.cases <;> rfl
  simp only [Joined,eqs,← Fin.cons_snoc_eq_snoc_cons,Fin.cons_inj,eq_comm (a:=l)]

theorem good_cons {n : ℕ} (h : Bool) (hs : Fin n → Bool) (c : Col) (v : Fin n → Col)
    (l r : Mask) : Good (Fin.cons (α:=fun _ => Bool) h hs) l r (Fin.cons (α:=fun _ => Col) c v) ↔
      Vertical h c ∧ side c .west=l ∧ Good hs (side c .east) r v := by
  simp only [Good,Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ,joined_cons]
  tauto

theorem good_head {n : ℕ} (hs : Fin (n+1) → Bool) (v : Fin (n+1) → Col) (l r : Mask) :
    Good hs l r v ↔ Vertical (hs 0) (v 0) ∧ side (v 0) .west=l ∧
      Good (Fin.tail hs) (side (v 0) .east) r (Fin.tail v) := by
  simpa only [Fin.cons_self_tail] using good_cons (hs 0) (Fin.tail hs) (v 0) (Fin.tail v) l r

noncomputable def splitFirst {n : ℕ} (hs : Fin (n+1) → Bool) (l r : Mask) :
    {v : Fin (n+1) → Col // Good hs l r v} ≃
      Σ q : Mask, {c : Col // ColumnFits (hs 0) l q c} ×
        {v : Fin n → Col // Good (Fin.tail hs) q r v} where
  toFun f :=
    let h := (good_head hs f.1 l r).mp f.2
    ⟨_,⟨f.1 0,h.1,h.2.1,rfl⟩,⟨_,h.2.2⟩⟩
  invFun t :=
    let c := t.2.1
    let v := t.2.2
    ⟨Fin.cons (α:=fun _ => Col) c.val v.val,(good_head ..).mpr (by
      simp only [Fin.cons_zero,Fin.tail_cons]
      exact ⟨c.2.1,c.2.2.1,c.2.2.2.symm ▸ v.2⟩)⟩
  left_inv f := Subtype.ext (Fin.cons_self_tail f.1)
  right_inv := by
    rintro ⟨q,⟨c,hc⟩,⟨v,hv⟩⟩
    obtain ⟨_,_,rfl⟩:=hc
    rfl

def mat (h : Bool) : Matrix Mask Mask ℚ := fun l r => if allowed h l r then 1 else 0

theorem empty_joined (l r : Mask) (v : Fin 0 → Col) : Joined l r v ↔ l=r := by
  constructor
  · intro h; exact congrFun h 0
  · rintro rfl; funext i; fin_cases i; rfl

theorem count_empty (hs : Fin 0 → Bool) (l r : Mask) :
    (Fintype.card {v : Fin 0 → Col // Good hs l r v} : ℚ) = (1 : Matrix Mask Mask ℚ) l r := by
  classical
  rw [Matrix.one_apply]
  split_ifs with h
  · subst r
    norm_cast
    rw [Fintype.card_eq_one_iff]
    exact ⟨⟨Fin.elim0,fun i => i.elim0,(empty_joined ..).mpr rfl⟩,
      fun _ => Subtype.ext (Subsingleton.elim _ _)⟩
  · norm_cast
    rw [Fintype.card_eq_zero_iff]
    exact ⟨fun v => h ((empty_joined ..).mp v.2.2)⟩

theorem strip_count {w : ℕ} (hs : Fin w → Bool) (l r : Mask) :
    (Fintype.card {v : Fin w → Col // Good hs l r v} : ℚ) =
      ((List.ofFn hs).map mat).prod l r := by
  induction w generalizing l with
  | zero => simpa using count_empty hs l r
  | succ n ih =>
    rw [Fintype.card_congr (splitFirst hs l r),Fintype.card_sigma,Nat.cast_sum,List.ofFn_succ,
      List.map_cons,List.prod_cons,Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro q _
    rw [Fintype.card_prod,Nat.cast_mul,column_card,ih]
    simp only [mat,apply_ite Nat.cast, Nat.cast_one,Nat.cast_zero]
    rfl

noncomputable def columnEquiv (w mid : ℕ) :
    {v : Board w → Dir // Local mid v} ≃
      {c : Fin w → Col // Good (fun x => decide (x.val=mid)) 0 0 c} where
  toFun v := ⟨fun x => pack (fun y => v.1 (x,y)),by
    have ht:= (local_iff (mid:=mid) (fun x : Fin w => pack (fun y => v.1 (x,y)))).mp
      (by simpa only [row_pack,Prod.mk.eta] using v.2)
    exact ⟨ht.1,(joined_iff _).mpr ht.2⟩⟩
  invFun c := ⟨_,(local_iff c.1).mpr ⟨c.2.1,(joined_iff _).mp c.2.2⟩⟩
  left_inv v := by apply Subtype.ext; funext ⟨x,y⟩; exact row_pack _ _
  right_inv c := by apply Subtype.ext; funext x; exact pack_row _

end Conjectures.Domino

/-! # The centered board as a matrix product

The left and right halves each contain the same number of ordinary columns.
The intervening column has its middle row occupied by the unique hole. -/
namespace Conjectures.Domino
open Matrix
open scoped Classical BigOperators

export OMA.S_oeis_a270668 (Cell center Adj T)

theorem matching_card (m : ℕ) :
    T m 2 = Fintype.card {f : Board (2*m+1) → Board (2*m+1) // Tiling m f} := by
  classical
  unfold T
  rw [Fintype.card_of_subtype]
  intro f
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  have center_iff (p : Cell m 2) : IsHole m p ↔ p=center m 2 := by
    simp [IsHole,center,Prod.ext_iff,Fin.ext_iff]
  constructor
  · rintro ⟨hc,hn⟩ p
    constructor
    · intro hp; rwa [(center_iff p).mp hp]
    · intro hp; exact hn p (fun he => hp ((center_iff p).mpr he))
  · intro hf
    refine ⟨(hf (center m 2)).1 ((center_iff _).mpr rfl),fun p hp => ?_⟩
    exact (hf p).2 (fun hh => hp ((center_iff p).mp hh))

theorem flag_list (m : ℕ) :
    (List.ofFn fun x : Fin (2*m+1) => decide (x.val=m)) =
      List.replicate m false ++ [true] ++ List.replicate m false := by
  apply List.ext_getElem
  · simp; omega
  · intro i hi hj
    simp only [List.getElem_ofFn]
    by_cases hl : i < m
    · rw [List.getElem_append_left (by simp; omega),List.getElem_append_left (by simpa using hl)]
      simp [show i≠m by omega]
    by_cases he : i=m
    · subst i; rw [List.getElem_append_left (by simp)]
      rw [List.getElem_append_right (by simp)]
      simp
    · rw [List.getElem_append_right (by simp; omega)]
      simp [he]

def blocks (m : ℕ) : Matrix Mask Mask ℚ := mat false ^ m * mat true * mat false ^ m

theorem board_count (m : ℕ) : (T m 2 : ℚ) = blocks m 0 0 := by
  rw [matching_card,Fintype.card_congr (tilingEquiv _ _),Fintype.card_congr (columnEquiv _ _),
    strip_count,flag_list]
  simp [blocks,List.prod_append,mul_assoc]

end Conjectures.Domino

/-! # Sparse transfer tables for the five rows

Bit zero denotes the bottom row. Each list contains the possible outgoing
masks for one incoming mask. The two finite certificates compare every
entry with the upward reconstruction of the actual column. -/
namespace Conjectures.Domino
open Matrix

def ordinary (p : Mask) : List Mask :=
  match p.val with
  | 0 => [1, 4, 7, 16, 19, 25, 28, 31]
  | 1 => [0, 6, 18, 24, 30]
  | 2 => [5, 17, 29]
  | 3 => [4, 16, 28]
  | 4 => [0, 3, 24, 27]
  | 5 => [2, 26]
  | 6 => [1, 25]
  | 7 => [0, 24]
  | 8 => [17, 20, 23]
  | 9 => [16, 22]
  | 10 => [21]
  | 11 => [20]
  | 12 => [16, 19]
  | 13 => [18]
  | 14 => [17]
  | 15 => [16]
  | 16 => [0, 3, 9, 12, 15]
  | 17 => [2, 8, 14]
  | 18 => [1, 13]
  | 19 => [0, 12]
  | 20 => [8, 11]
  | 21 => [10]
  | 22 => [9]
  | 23 => [8]
  | 24 => [1, 4, 7]
  | 25 => [0, 6]
  | 26 => [5]
  | 27 => [4]
  | 28 => [0, 3]
  | 29 => [2]
  | 30 => [1]
  | 31 => [0]
  | _ => []

def punctured (p : Mask) : List Mask :=
  match p.val with
  | 0 => [0, 3, 24, 27]
  | 1 => [2, 26]
  | 2 => [1, 25]
  | 3 => [0, 24]
  | 8 => [16, 19]
  | 9 => [18]
  | 10 => [17]
  | 11 => [16]
  | 16 => [8, 11]
  | 17 => [10]
  | 18 => [9]
  | 19 => [8]
  | 24 => [0, 3]
  | 25 => [2]
  | 26 => [1]
  | 27 => [0]
  | _ => []

def neighbors (h : Bool) (p : Mask) := if h then punctured p else ordinary p

theorem neighbors_spec (h : Bool) (p : Mask) : ∀ q : Mask,
    allowed h p q=true ↔ q ∈ neighbors h p := by
  simp only [legal_iff]
  cases h <;> fin_cases p <;> decide

theorem neighbors_nodup (h : Bool) (p : Mask) : (neighbors h p).Nodup := by
  cases h <;> fin_cases p <;> decide

theorem neighbors_symmetric (h : Bool) (p : Mask) : ∀ q : Mask,
    q ∈ neighbors h p ↔ p ∈ neighbors h q := by
  cases h <;> fin_cases p <;> decide

theorem mat_transpose (h : Bool) : (mat h)ᵀ=mat h := by
  ext p q
  simp only [Matrix.transpose_apply,mat]
  exact if_congr ((neighbors_spec h q p).trans
    ((neighbors_symmetric h q p).trans (neighbors_spec h p q).symm)) rfl rfl

theorem sparse_mulVec (h : Bool) (u : Mask → ℚ) (p : Mask) :
    (mat h *ᵥ u) p=((neighbors h p).map u).sum := by
  classical
  rw [← List.sum_toFinset u (neighbors_nodup h p)]
  have hs : (neighbors h p).toFinset=Finset.univ.filter (fun q => allowed h p q=true) := by
    ext q; simp [neighbors_spec]
  rw [hs,Finset.sum_filter]
  unfold Matrix.mulVec dotProduct
  apply Finset.sum_congr rfl
  intro q _
  by_cases hh : allowed h p q=true <;> simp [mat,hh]

end Conjectures.Domino

/-! # A finite certificate for the transfer orbit

Start with a single empty boundary. A pair of ordinary columns advances
the vector by one stage. The table records its first ten stages, grouping
masks only when all ten displayed values agree. Both the transitions and
the quadratic relation between these vectors are checked in Lean. -/
namespace Conjectures.Domino
open Matrix

def profileClass (p : Mask) : Fin 6 :=
  match p.val with
  | 0 => 0
  | 3 | 24 => 1
  | 6 | 12 => 2
  | 9 | 18 => 3
  | 15 | 27 | 30 => 4
  | _ => 5

def entries (t : Fin 10) : Fin 6 → ℤ :=
  ![![1, 0, 0, 0, 0, 0],
    ![8, 3, 2, 1, 1, 0],
    ![95, 41, 25, 16, 15, 0],
    ![1183, 520, 312, 208, 192, 0],
    ![14824, 6533, 3910, 2623, 2415, 0],
    ![185921, 81967, 49039, 32928, 30305, 0],
    ![2332097, 1028208, 615120, 413088, 380160, 0],
    ![29253160, 12897651, 7715890, 5181761, 4768673, 0],
    ![366944287, 161785081, 96786185, 64998896, 59817135, 0],
    ![4602858719, 2029392536, 1214062056, 815330480, 750331584, 0]] t

def sampleZ (t : Fin 10) (p : Mask) : ℤ := entries t (profileClass p)
def sample (t : Fin 10) (p : Mask) : ℚ := (sampleZ t p : ℚ)

theorem sample_eq (t : Fin 10) : sample t = fun p => (sampleZ t p : ℚ) := rfl

theorem cast_totals {α : Type*} (l : List α) (f : α → ℤ) :
    (((l.map f).sum : ℤ) : ℚ) = (l.map fun x => (f x : ℚ)).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih]

theorem sample_zero : sample 0=Pi.single 0 1 := by
  funext p; fin_cases p <;> decide

theorem sample_step_check (j : Fin 9) : ∀ p : Mask,
    ((neighbors false p).map (fun q => ((neighbors false q).map (sampleZ j.castSucc)).sum)).sum =
      sampleZ j.succ p := by
  fin_cases j <;> decide

theorem sample_step (j : Fin 9) :
    (mat false)^2 *ᵥ sample j.castSucc = sample j.succ := by
  funext p
  rw [pow_two,← Matrix.mulVec_mulVec,sparse_mulVec]
  rw [show mat false *ᵥ sample j.castSucc =
    (fun q => ((neighbors false q).map (sample j.castSucc)).sum) from
      funext (sparse_mulVec false (sample j.castSucc))]
  have h:=congrArg (fun z : ℤ => (z : ℚ)) (sample_step_check j p)
  simpa only [cast_totals,sample_eq] using h

def orbit (k : ℕ) : Mask → ℚ := ((mat false)^2)^k *ᵥ Pi.single 0 1

theorem orbit_sample (t : Fin 10) : orbit t.val=sample t := by
  induction t using Fin.induction with
  | zero => rw [sample_zero]; change (mat false^2)^0 *ᵥ _=_; rw [pow_zero,one_mulVec]
  | succ i ih =>
    change ((mat false)^2)^(i.val+1) *ᵥ _ = _
    rw [pow_succ',← Matrix.mulVec_mulVec]
    change (mat false)^2 *ᵥ orbit i.val=_
    change (mat false)^2 *ᵥ orbit i.castSucc.val=_
    rw [ih,sample_step]

theorem quadratic_certificate (g : Fin 6) : ∀ h : Fin 6,
    (-1 : ℤ) * (entries 0 g * entries 0 h) + (192 : ℤ) * (entries 1 g * entries 1 h) + (-5760 : ℤ) * (entries 2 g * entries 2 h) + (49283 : ℤ) * (entries 3 g * entries 3 h) + (-147264 : ℤ) * (entries 4 g * entries 4 h) + (147264 : ℤ) * (entries 5 g * entries 5 h) + (-49283 : ℤ) * (entries 6 g * entries 6 h) + (5760 : ℤ) * (entries 7 g * entries 7 h) + (-192 : ℤ) * (entries 8 g * entries 8 h) + (1 : ℤ) * (entries 9 g * entries 9 h) = 0 := by
  fin_cases g <;> decide

def firstValues : Fin 9 → ℤ := ![1, 196, 31329, 4941729, 777852100, 122398521025, 19259046351169, 3030333168565444, 476810204277773601]

theorem initial_certificate (t : Fin 9) :
    (∑ p : Mask, sampleZ t.castSucc p * ((neighbors true p).map (sampleZ t.castSucc)).sum)
      =firstValues t := by fin_cases t <;> decide

theorem initial_rational (t : Fin 9) :
    (∑ p : Mask, sample t.castSucc p * ((neighbors true p).map (sample t.castSucc)).sum)
      =(firstValues t : ℚ) := by
  have h:=congrArg (fun z : ℤ => (z : ℚ)) (initial_certificate t)
  simpa only [Int.cast_sum,Int.cast_mul,cast_totals,sample_eq] using h

end Conjectures.Domino

/-! # Propagating the quadratic certificate to every board

The outer product of the two boundary vectors evolves linearly. A matrix
identity at the initial cut therefore remains true after any number of
two-column advances. Pairing it with the punctured-column matrix gives
the ninth-order recurrence for the board counts. -/
namespace Conjectures.Domino
open Matrix

def twoCol := (mat false)^2

def tensor (k : ℕ) : Matrix Mask Mask ℚ := vecMulVec (orbit k) (orbit k)

def advance : Matrix Mask Mask ℚ →ₗ[ℚ] Matrix Mask Mask ℚ where
  toFun U := twoCol * U * twoColᵀ
  map_add' x y := by simp [mul_add,add_mul]
  map_smul' c x := by simp [Matrix.smul_mul]

theorem advance_tensor (k : ℕ) : advance (tensor k)=tensor (k+1) := by
  change twoCol * vecMulVec (orbit k) (orbit k) * twoColᵀ = _
  rw [mul_vecMulVec,vecMulVec_mul,← mulVec_transpose,transpose_transpose]
  have he : twoCol *ᵥ orbit k=orbit (k+1) := by
    change twoCol *ᵥ twoCol^k *ᵥ _=twoCol^(k+1) *ᵥ _
    rw [Matrix.mulVec_mulVec,pow_succ' twoCol k]
  rw [he]; rfl

def relation {V : Type*} [AddCommGroup V] [Module ℚ V] (u : ℕ → V) (k : ℕ) : V :=
  (-1 : ℚ) • u (k+0) +
  (192 : ℚ) • u (k+1) +
  (-5760 : ℚ) • u (k+2) +
  (49283 : ℚ) • u (k+3) +
  (-147264 : ℚ) • u (k+4) +
  (147264 : ℚ) • u (k+5) +
  (-49283 : ℚ) • u (k+6) +
  (5760 : ℚ) • u (k+7) +
  (-192 : ℚ) • u (k+8) +
  (1 : ℚ) • u (k+9)

theorem tensor_start : relation tensor 0=0 := by
  ext p q
  have small (j : ℕ) (hj : j < 10) : tensor j p q =
      (entries ⟨j,hj⟩ (profileClass p) : ℚ)*(entries ⟨j,hj⟩ (profileClass q) : ℚ) := by
    change orbit j p * orbit j q=_
    rw [show orbit j=sample ⟨j,hj⟩ from orbit_sample ⟨j,hj⟩]
    rfl
  simp (disch:=decide) only [relation,Nat.zero_add,Matrix.add_apply,Matrix.smul_apply,
    smul_eq_mul,Matrix.zero_apply,small]
  exact_mod_cast quadratic_certificate (profileClass p) (profileClass q)

theorem tensor_relation (k : ℕ) : relation tensor k=0 := by
  induction k with
  | zero => exact tensor_start
  | succ k ih =>
    have h:=congrArg advance ih
    simpa only [relation,map_add,map_smul,map_zero,advance_tensor,Nat.succ_add] using h

def evaluate : Matrix Mask Mask ℚ →ₗ[ℚ] ℚ where
  toFun U := ∑ p : Mask, ∑ q : Mask, mat true p q * U p q
  map_add' x y := by simp [mul_add,Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [Matrix.smul_apply,RingHom.id_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring

noncomputable def boardValue (k : ℕ) : ℚ := T (2*k) 2

theorem orbit_col (k : ℕ) (p : Mask) : orbit k p=(mat false^(2*k)) p 0 := by
  simp only [orbit,← pow_mul,mulVec_single_one]
  rfl

theorem evaluate_tensor (k : ℕ) : evaluate (tensor k)=boardValue k := by
  rw [boardValue,board_count]
  change (∑ p : Mask, ∑ q : Mask, mat true p q * (orbit k p * orbit k q))=_
  simp only [blocks,Matrix.mul_apply,Finset.sum_mul,orbit_col]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  have symm : (mat false^(2*k))ᵀ=mat false^(2*k) := by rw [transpose_pow,mat_transpose]
  have he := congrArg (fun M : Matrix Mask Mask ℚ => M 0 y) symm
  change (mat false^(2*k)) y 0=(mat false^(2*k)) 0 y at he
  rw [he];ring

theorem board_recurrence (k : ℕ) : relation boardValue k=0 := by
  have h:=congrArg evaluate (tensor_relation k)
  simpa only [relation,map_add,map_smul,map_zero,evaluate_tensor] using h

theorem initial_values (t : Fin 9) : boardValue t.val=firstValues t := by
  rw [← evaluate_tensor]
  change (∑ p : Mask, ∑ q : Mask, mat true p q * (orbit t.val p * orbit t.val q))=_
  rw [show orbit t.val=sample t.castSucc from orbit_sample t.castSucc]
  rw [← initial_rational]
  apply Finset.sum_congr rfl
  intro p _
  rw [← sparse_mulVec]
  simp only [Matrix.mulVec,dotProduct,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  ring

end Conjectures.Domino

/-! # A270668 · Domino tilings with the central square removed

Mathar conjectured a rational generating function for five-row boards of
length 4k+1. Each domino induces opposite arrows on its two cells. Cutting
the board into columns gives transfer matrices indexed by its five-bit
boundary masks. A finite quadratic identity among the first ten boundary
vectors persists under every transfer and gives the denominator below.
The first nine counts determine the numerator.

Source: https://oeis.org/A270668
-/
namespace Conjectures.Domino
open PowerSeries
open scoped PowerSeries
noncomputable section

theorem mathar_generating_function :
    (PowerSeries.mk fun k => (T (2*k) 2 : ℚ)) *
      ((X-1)*(X^2-7*X+1)*(X^2-23*X+1)*(X^4-161*X^3+576*X^2-161*X+1)) =
      -1-4*X+543*X^2-6238*X^3+17032*X^4-6238*X^5+543*X^6-4*X^7-X^8 := by
  let F : ℚ⟦X⟧ := PowerSeries.mk boardValue
  let P : ℚ⟦X⟧ :=
    C (-1 : ℚ)*X^0 +
    C (-4 : ℚ)*X^1 +
    C (543 : ℚ)*X^2 +
    C (-6238 : ℚ)*X^3 +
    C (17032 : ℚ)*X^4 +
    C (-6238 : ℚ)*X^5 +
    C (543 : ℚ)*X^6 +
    C (-4 : ℚ)*X^7 +
    C (-1 : ℚ)*X^8
  have h :
      C (-1 : ℚ)*(X^0*F) +
      C (192 : ℚ)*(X^1*F) +
      C (-5760 : ℚ)*(X^2*F) +
      C (49283 : ℚ)*(X^3*F) +
      C (-147264 : ℚ)*(X^4*F) +
      C (147264 : ℚ)*(X^5*F) +
      C (-49283 : ℚ)*(X^6*F) +
      C (5760 : ℚ)*(X^7*F) +
      C (-192 : ℚ)*(X^8*F) +
      C (1 : ℚ)*(X^9*F)=P := by

    ext n
    by_cases hn : n < 9
    · have small (j : ℕ) (hj : j < 9) : boardValue j=firstValues ⟨j,hj⟩ := initial_values ⟨j,hj⟩
      interval_cases n <;>
        simp (disch:=decide) only [map_add,coeff_C_mul,coeff_X_pow_mul',P,coeff_X_pow,F,coeff_mk] <;>
        norm_num [small,firstValues]
    · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 9 ≤ n by omega)
      rw [Nat.add_comm] at hk
      subst n
      have shift (i j : ℕ) (he : k+9=j+i) : coeff (k+9) (X^i*F)=coeff j F :=
        he ▸ coeff_X_pow_mul F i j
      simp only [map_add,coeff_C_mul,P,coeff_X_pow,
        shift 0 (k+9) (by omega),
        shift 1 (k+8) (by omega),
        shift 2 (k+7) (by omega),
        shift 3 (k+6) (by omega),
        shift 4 (k+5) (by omega),
        shift 5 (k+4) (by omega),
        shift 6 (k+3) (by omega),
        shift 7 (k+2) (by omega),
        shift 8 (k+1) (by omega),
        shift 9 (k+0) (by omega),F,coeff_mk]

      simp (disch:=omega) only [if_neg,mul_zero,add_zero]
      have hr:=board_recurrence k
      simp only [relation,smul_eq_mul,Nat.add_zero] at hr
      linear_combination -hr
  change F*_ = _
  simp only [P,map_neg,map_one,map_ofNat] at h
  linear_combination h

end
end Conjectures.Domino

theorem OMA.solution : type_of% @OMA.S_oeis_a270668.main := Conjectures.Domino.mathar_generating_function
