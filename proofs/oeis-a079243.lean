import OMAStatements.S_oeis_a079243
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.NumberTheory.Divisors
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.EquivFin

/-! # Anticommutative semigroups and rectangular bands

An associative operation in which different elements never commute is
a rectangular band. Choosing a basepoint gives its two coordinates.
-/

namespace Conjectures.RectangularBands
noncomputable section

export OMA.S_oeis_a079243 (Op Good Isomorphic isoSetoid Classes)

-- The classification starts here.
variable {X Y : Type} {f : Op X} {g : Op Y}

theorem idem (h : Good f) (x : X) : f x x = x :=
  h.anti _ _ (h.assoc x x x)

theorem sandwich (h : Good f) (x y : X) : f (f x y) x = x := by
  apply h.anti
  calc
    f (f (f x y) x) x = f (f x y) (f x x) := h.assoc .. 
    _ = f (f x y) x := by rw [idem h]
    _ = f (f x (f x y)) x := by rw [← h.assoc x x y,idem h]
    _ = f x (f (f x y) x) := h.assoc ..

theorem outer (h : Good f) (x y z : X) : f (f x y) z = f x z := by
  calc
    f (f x y) z = f (f (f (f x z) x) y) z := by rw [sandwich h]
    _ = f x (f (f z (f x y)) z) := by simp only [h.assoc]
    _ = f x z := by rw [sandwich h]

theorem inner (h : Good f) (x y z : X) : f x (f y z) = f x z :=
  (h.assoc ..).symm.trans (outer h ..)

def Row (f : Op X) (o : X) := {x : X // f x o = x}
def Col (f : Op X) (o : X) := {x : X // f o x = x}

def coords (h : Good f) (o : X) : X ≃ Row f o × Col f o where
  toFun x := (⟨f x o, outer h ..⟩, ⟨f o x, inner h ..⟩)
  invFun p := f p.1.1 p.2.1
  left_inv x := by dsimp; rw [outer h,inner h,idem h]
  right_inv p := by
    apply Prod.ext <;> apply Subtype.ext
    · exact (outer h ..).trans p.1.2
    · exact (inner h ..).trans p.2.2

theorem coords_op (h : Good f) (o x y : X) :
    coords h o (f x y) = ((coords h o x).1, (coords h o y).2) := by
  apply Prod.ext <;> apply Subtype.ext
  · exact outer h ..
  · exact inner h ..

def rowChange (h : Good f) (o p : X) : Row f o ≃ Row f p where
  toFun x := ⟨f x.1 p,outer h ..⟩
  invFun x := ⟨f x.1 o,outer h ..⟩
  left_inv x := Subtype.ext ((outer h ..).trans x.2)
  right_inv x := Subtype.ext ((outer h ..).trans x.2)

def rowMap (e : X ≃ Y) (m : ∀ x y, e (f x y) = g (e x) (e y)) (o : X) :
    Row f o ≃ Row g (e o) where
  toFun x := ⟨e x.1,(m ..).symm.trans (congrArg e x.2)⟩
  invFun y := ⟨e.symm y.1,e.injective (by simpa [m] using y.2)⟩
  left_inv x := Subtype.ext (e.symm_apply_apply _)
  right_inv y := Subtype.ext (e.apply_symm_apply _)

theorem row_card_iso (hg : Good g) (o : X) (p : Y) (hi : Isomorphic f g) :
    Nat.card (Row f o) = Nat.card (Row g p) := by
  obtain ⟨e,m⟩ := hi
  exact Nat.card_congr ((rowMap e m o).trans (rowChange hg (e o) p))

end
end Conjectures.RectangularBands

/-! # The two coordinate sizes classify finite rectangular bands -/

namespace Conjectures.RectangularBands
noncomputable section
variable {X Y L R : Type} {f : Op X} {g : Op Y}

theorem row_mul_col (h : Good f) (o : X) :
    Nat.card (Row f o) * Nat.card (Col f o) = Nat.card X :=
  (Nat.card_prod ..).symm.trans (Nat.card_congr (coords h o)).symm

def equivOfPositiveCards {A B : Type} (ha : 0 < Nat.card A)
    (eq : Nat.card A = Nat.card B) : A ≃ B :=
  (Nat.equivFinOfCardPos ha.ne').trans ((finCongr eq).trans
    (Nat.equivFinOfCardPos (eq ▸ ha).ne').symm)

theorem iso_of_row_card (hf : Good f) (hg : Good g) (o : X) (p : Y)
    (hx : 0 < Nat.card X) (hc : Nat.card X = Nat.card Y)
    (hr : Nat.card (Row f o) = Nat.card (Row g p)) : Isomorphic f g := by
  have hp := row_mul_col hf o
  have hq := row_mul_col hg p
  have lr : 0 < Nat.card (Row f o) := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hp; omega
  have lc : 0 < Nat.card (Col f o) := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hp; omega
  have eqc : Nat.card (Col f o) = Nat.card (Col g p) := by
    apply Nat.mul_left_cancel lr
    calc
      _ = Nat.card X := hp
      _ = Nat.card Y := hc
      _ = _ := by rw [hr]; exact hq.symm
  let d := (equivOfPositiveCards lr hr).prodCongr (equivOfPositiveCards lc eqc)
  let e := (coords hf o).trans (d.trans (coords hg p).symm)
  refine ⟨e,fun x y => (coords hg p).injective ?_⟩
  simp [e,d,coords_op,Equiv.prodCongr_apply]

def grid (L R : Type) : Op (L × R) := fun x y => (x.1,y.2)

def transportGrid (e : X ≃ L × R) : Op X :=
  fun x y => e.symm (grid L R (e x) (e y))

theorem transport_mul (e : X ≃ L × R) (x y : X) :
    e (transportGrid e x y) = grid L R (e x) (e y) := e.apply_symm_apply _

theorem good_transport (e : X ≃ L × R) (hne : ∃ x y : X, x ≠ y) :
    Good (transportGrid e) := by
  have ha : ∀ x y z, transportGrid e (transportGrid e x y) z =
      transportGrid e x (transportGrid e y z) := by
    intro x y z
    apply e.injective
    simp only [transport_mul,grid]
  have hb : ∀ x y, transportGrid e x y = transportGrid e y x → x = y := by
    intro x y h
    have v := congrArg e h
    simp only [transport_mul,grid,Prod.mk.injEq] at v
    exact e.injective (Prod.ext v.1 v.2.symm)
  obtain ⟨a,b,ne⟩ := hne
  exact ⟨ha,hb,fun comm => ne (hb a b (comm a b)),
    fun antiassoc => antiassoc a a a (ha a a a)⟩

def gridRow (o : L × R) : Row (grid L R) o ≃ L where
  toFun x := x.1.1
  invFun l := ⟨(l,o.2),rfl⟩
  left_inv x := Subtype.ext x.2
  right_inv _ := rfl

theorem transport_row_card (e : X ≃ L × R) (o : X) :
    Nat.card (Row (transportGrid e) o) = Nat.card L :=
  Nat.card_congr ((rowMap e (transport_mul e) o).trans (gridRow (e o)))

end
end Conjectures.RectangularBands

/-! # A079243. Howroyd's divisor count

The invariant of an isomorphism class is the number of first coordinates.
Every divisor is realized, including the two projection operations.
-/

namespace Conjectures.RectangularBands
noncomputable section

def base (n : ℕ) (hn : 1 < n) : Fin n := ⟨0,by omega⟩

def index {n : ℕ} (hn : 1 < n) (a : {f : Op (Fin n) // Good f}) : ↥n.divisors :=
  ⟨Nat.card (Row a.1 (base n hn)), Nat.mem_divisors.mpr ⟨
    ⟨Nat.card (Col a.1 (base n hn)), ((row_mul_col a.2 _).trans (Nat.card_fin n)).symm⟩, by omega⟩⟩

def classIndex {n : ℕ} (hn : 1 < n) : Classes n → ↥n.divisors :=
  Quotient.lift (index hn) (fun _ b h =>
    Subtype.ext (row_card_iso b.2 (base n hn) (base n hn) h))

theorem classIndex_bijective {n : ℕ} (hn : 1 < n) : Function.Bijective (classIndex hn) := by
  classical
  constructor
  · intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro a b e
    apply Quotient.sound
    apply iso_of_equal_rows a b
    exact congrArg Subtype.val e
  · intro d
    let q := n / d.val
    have eq : d.val*q=n := Nat.mul_div_cancel' (Nat.mem_divisors.mp d.2).1
    let e : Fin n ≃ Fin d.val × Fin q := equivOfPositiveCards
      (by rw [Nat.card_fin];omega) (by simp only [Nat.card_prod,Nat.card_fin,eq])
    let o := base n hn
    have hne : ∃ x y : Fin n, x ≠ y := ⟨o, ⟨1,hn⟩, by intro h; exact Nat.zero_ne_one (congrArg Fin.val h)⟩
    let a : {f : Op (Fin n) // Good f} := ⟨transportGrid e,good_transport e hne⟩
    refine ⟨Quotient.mk (isoSetoid n) a,Subtype.ext ?_⟩
    exact (transport_row_card e o).trans (Nat.card_fin _)
where
  iso_of_equal_rows (a b : {f : Op (Fin n) // Good f})
      (h : Nat.card (Row a.1 (base n hn)) = Nat.card (Row b.1 (base n hn))) :
      Isomorphic a.1 b.1 :=
    iso_of_row_card a.2 b.2 (base n hn) (base n hn) (by rw [Nat.card_fin];omega) rfl h

theorem divisor_count (n : ℕ) (hn : 1 < n) :
    Nat.card (Classes n) = n.divisors.card :=
  (Nat.card_congr (Equiv.ofBijective _ (classIndex_bijective hn))).trans
    (Nat.card_eq_finsetCard _)

theorem small_count (n : ℕ) (hn : n ≤ 1) : Nat.card (Classes n) = 0 := by
  have he (x y : Fin n) : x = y := Fin.ext (by have := x.isLt; have := y.isLt; omega)
  haveI : IsEmpty (Classes n) := ⟨fun q => Quotient.inductionOn q (fun a =>
    a.2.noncomm (fun x y => by rw [he x y]))⟩
  exact Nat.card_of_isEmpty

end
end Conjectures.RectangularBands

theorem OMA.solution : type_of% @OMA.S_oeis_a079243.main :=
  ⟨Conjectures.RectangularBands.divisor_count, Conjectures.RectangularBands.small_count⟩
