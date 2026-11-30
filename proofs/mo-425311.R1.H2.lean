import OMAReductions.R_mo_425311_R1
import Mathlib
/-!
Three explicit common tilings for lattice dominoes. Keevash and Lim proved
the general result (arXiv:2611.33154). The rectangle construction specializes
their reduction of parallel directions to progressions. The other constructions
use subset sums and a finite 16-cell pattern, verified in Lean.
-/

namespace DominoCharts
open OMA.S_mo_425311
open Finset

/-- A finite injective chart makes each pair of positions one translate of the domino. -/
theorem tile_chart {ι : Type*} [Fintype ι] (a b : Lattice) (start : ι → Lattice)
    (B : Finset Lattice)
    (cover : ∀ z, z ∈ B ↔ ∃ i : ι, ∃ c : Bool, z = start i + (if c then b else a))
    (unique : ∀ i j : ι, ∀ c e : Bool,
      start i + (if c then b else a) = start j + (if e then b else a) → i = j) :
    TilesByTranslation {a,b} B := by
  classical
  refine ⟨univ.image start, ?_, ?_⟩
  · intro x hx y hy hxy
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := mem_image.mp hy
    apply Set.disjoint_left.mpr
    rintro z ⟨u, hu, rfl⟩ ⟨v, hv, hz⟩
    have hu' : u = a ∨ u = b := by simpa using hu
    have hv' : v = a ∨ v = b := by simpa using hv
    apply hxy
    apply congrArg start
    rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
    · exact unique _ _ false false hz.symm
    · exact unique _ _ false true hz.symm
    · exact unique _ _ true false hz.symm
    · exact unique _ _ true true hz.symm
  · ext z
    change z ∈ B ↔ _
    rw [cover]
    simp only [Set.mem_iUnion, Set.mem_image, Finset.mem_coe, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨i, c, rfl⟩
      refine ⟨start i, ⟨i,rfl⟩, (if c then b else a), ?_, rfl⟩
      cases c <;> simp
    · rintro ⟨_, ⟨i,rfl⟩, u, hu, rfl⟩
      rcases (by simpa using hu : u = a ∨ u = b) with rfl | rfl
      · exact ⟨i,false,rfl⟩
      · exact ⟨i,true,rfl⟩

/-- Split a finite row of even length into pairs with a prescribed positive gap. -/
def index {q d : ℕ} (v : Fin q × Fin d) (c : Bool) : ℕ :=
  d * (2*v.1.val + c.toNat) + v.2.val

theorem index_bound {q d : ℕ} (v : Fin q × Fin d) (c : Bool) :
    index v c < 2*(q*d) := by
  have hc : c.toNat ≤ 1 := by cases c <;> decide
  have h : 2*v.1.val+c.toNat+1 ≤ 2*q := by have := v.1.isLt; omega
  have hm := Nat.mul_le_mul_left d h
  have hr := v.2.isLt
  unfold index
  rw [Nat.mul_add d _ 1, Nat.mul_one] at hm
  calc
    _ < d*(2*v.1.val+c.toNat)+d := by omega
    _ ≤ d*(2*q) := hm
    _ = _ := by ring

theorem index_injective {q d : ℕ} {v w : Fin q × Fin d} {c e : Bool}
    (h : index v c = index w e) : v = w ∧ c = e := by
  have hd : 0 < d := lt_of_le_of_lt (Nat.zero_le _) v.2.isLt
  have hq := congrArg (fun x : ℕ => x/d) h
  have hr := congrArg (fun x : ℕ => x%d) h
  simp only [index, Nat.mul_add_div hd, Nat.div_eq_of_lt v.2.isLt,
    Nat.div_eq_of_lt w.2.isLt, Nat.add_zero] at hq
  simp only [index, Nat.mul_add_mod, Nat.mod_eq_of_lt v.2.isLt,
    Nat.mod_eq_of_lt w.2.isLt] at hr
  have hp : v.1.val=w.1.val ∧ c=e := by
    cases c <;> cases e <;> simp_all [Bool.toNat] <;> omega
  exact ⟨Prod.ext (Fin.ext hp.1) (Fin.ext hr), hp.2⟩

theorem index_surjective {q d x : ℕ} (hd : 0 < d) (hx : x < 2*(q*d)) :
    ∃ v : Fin q × Fin d, ∃ c : Bool, index v c = x := by
  have hb : x/d < 2*q := (Nat.div_lt_iff_lt_mul hd).mpr (by simpa [mul_assoc] using hx)
  let v : Fin q × Fin d := (⟨x/d/2, by omega⟩,⟨x%d,Nat.mod_lt _ hd⟩)
  let c : Bool := decide (x/d%2=1)
  have hc : 2*(x/d/2)+c.toNat = x/d := by
    by_cases h : x/d%2=1 <;> simp [c,h,Bool.toNat] <;> omega
  refine ⟨v,c,?_⟩
  change d*(2*(x/d/2)+c.toNat)+x%d=x
  rw [hc, Nat.div_add_mod]

end DominoCharts


namespace DominoCharts
open OMA.S_mo_425311
open Finset

def rows {T : Type*} [Fintype T] (w : ℕ) (pos : ℕ → T → Lattice) : Finset Lattice :=
  univ.image (fun z : Fin w × T => pos z.1 z.2)

/-- Every row is paired in alternating blocks of length d. All other coordinates are free. -/
theorem tiles_rows {T : Type*} [Fintype T] (pos : ℕ → T → Lattice)
    (inj : Function.Injective (fun z : ℕ × T => pos z.1 z.2))
    (a b : Lattice) (q d : ℕ) (hd : 0 < d)
    (step : ∀ k t, pos (k+d) t = pos k t + (b-a)) :
    TilesByTranslation {a,b} (rows (2*(q*d)) pos) := by
  classical
  let start := fun z : (Fin q × Fin d) × T => pos (index z.1 false) z.2 - a
  have chart (z : (Fin q × Fin d) × T) (c : Bool) :
      start z + (if c then b else a) = pos (index z.1 c) z.2 := by
    cases c with
    | false => exact sub_add_cancel _ _
    | true =>
      have he : index z.1 true = index z.1 false+d := by simp [index, Bool.toNat]; ring
      rw [he, step]
      dsimp [start]
      abel
  apply tile_chart a b start
  · intro z
    constructor
    · intro hz
      obtain ⟨⟨x,t⟩,_,rfl⟩ := mem_image.mp hz
      obtain ⟨v,c,he⟩ := index_surjective hd x.isLt
      exact ⟨(v,t),c, by rw [chart,he]⟩
    · rintro ⟨⟨v,t⟩,c,rfl⟩
      rw [chart]
      exact mem_image.mpr ⟨(⟨index v c,index_bound v c⟩,t),mem_univ _,rfl⟩
  · intro z w c e he
    rw [chart,chart] at he
    have coords := @inj (index z.1 c,z.2) (index w.1 e,w.2) he
    exact Prod.ext (index_injective (congrArg Prod.fst coords)).1
      (congrArg (fun z : ℕ × T => z.2) coords)

def grid (w : ℕ) (pos : ℕ → ℕ → Lattice) : Finset Lattice :=
  rows w (fun k (j : Fin w) => pos k j.val)

theorem grid_swap (w : ℕ) (pos : ℕ → ℕ → Lattice) :
    grid w pos = grid w (fun i j => pos j i) := by
  ext z
  constructor <;> intro hz <;> obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp hz <;>
    exact mem_image.mpr ⟨(j,i),mem_univ _,rfl⟩

theorem grid_nonempty {w : ℕ} (hw : 0<w) (pos : ℕ → ℕ → Lattice) :
    (grid w pos).Nonempty := by
  let i : Fin w := ⟨0,hw⟩
  exact ⟨pos i i, mem_image.mpr ⟨(i,i),mem_univ _,rfl⟩⟩

theorem tiles_grid_left {L d : ℕ} (hd : 0 < d) (hdL : d ∣ L)
    (pos : ℕ → ℕ → Lattice) (hi : Function.Injective (fun z : ℕ × ℕ => pos z.1 z.2))
    (a b : Lattice) (hs : ∀ k j, pos (k+d) j = pos k j + (b-a)) :
    TilesByTranslation {a,b} (grid (2*L) pos) := by
  obtain ⟨q,rfl⟩ := hdL
  rw [Nat.mul_comm d q]
  refine tiles_rows (T := Fin (2*(q*d))) (fun k j => pos k j.val) ?_ a b q d hd
    (fun k j => hs k j.val)
  rintro ⟨x,i⟩ ⟨y,j⟩ he
  have e := @hi (x,i.val) (y,j.val) he
  exact Prod.ext (congrArg (fun z : ℕ × ℕ => z.1) e)
    (Fin.ext (congrArg (fun z : ℕ × ℕ => z.2) e))

theorem tiles_grid_right {L d : ℕ} (hd : 0<d) (hdL : d∣L)
    (pos : ℕ → ℕ → Lattice) (hi : Function.Injective (fun z : ℕ × ℕ => pos z.1 z.2))
    (a b : Lattice) (hs : ∀ k j, pos k (j+d) = pos k j + (b-a)) :
    TilesByTranslation {a,b} (grid (2*L) pos) := by
  rw [grid_swap]
  apply tiles_grid_left hd hdL _ _ a b (fun k j => hs j k)
  intro p r he
  have e := @hi (p.2,p.1) (r.2,r.1) he
  exact Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e)

end DominoCharts


namespace DominoCharts
open OMA.S_mo_425311
open Finset

def det (u v : Lattice) : ℤ := u.1*v.2-u.2*v.1

def lin (u v : Lattice) (z : Lattice) : Lattice :=
  (z.1*u.1 + z.2*v.1, z.1*u.2+z.2*v.2)

theorem lin_injective {u v : Lattice} (h : det u v ≠ 0) :
    Function.Injective (lin u v) := by
  intro x y he
  have h1 := congrArg Prod.fst he
  have h2 := congrArg Prod.snd he
  dsimp [lin] at h1 h2
  have e1 : (x.1-y.1) * det u v = 0 := by
    unfold det
    linear_combination v.2*h1 - v.1*h2
  have e2 : (x.2-y.2) * det u v = 0 := by
    unfold det
    linear_combination u.1*h2 - u.2*h1
  exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp e1).resolve_right h))
    (sub_eq_zero.mp ((mul_eq_zero.mp e2).resolve_right h))

@[simp] theorem lin_add (u v x y : Lattice) : lin u v (x+y) = lin u v x + lin u v y := by
  apply Prod.ext <;> dsimp [lin] <;> ring

def point (u v : Lattice) (i j : ℕ) : Lattice := lin u v (i,j)

theorem point_injective {u v : Lattice} (h : det u v ≠ 0) :
    Function.Injective (fun z : ℕ × ℕ => point u v z.1 z.2) := by
  intro x y he
  have e := lin_injective h he
  apply Prod.ext
  · exact Int.ofNat_inj.mp (congrArg (fun z : Lattice => z.1) e)
  · exact Int.ofNat_inj.mp (congrArg (fun z : Lattice => z.2) e)

def TwoDirections {n : ℕ} (D : Fin n → Finset Lattice) : Prop :=
  ∃ u v : Lattice, det u v ≠ 0 ∧ ∀ i, ∃ (a b : Lattice) (d : ℕ),
    0 < d ∧ D i = {a,b} ∧ (b-a=lin u v (d,0) ∨ b-a=lin u v (0,d))

theorem common_two_directions {n : ℕ} {D : Fin n → Finset Lattice} (h : TwoDirections D) :
    ∃ B : Finset Lattice, B.Nonempty ∧ ∀ i, TilesByTranslation (D i) B := by
  classical
  obtain ⟨u,v,hdet,hD⟩ := h
  choose a b d hd hpair hdir using hD
  let L := ∏ i, d i
  have hL : 0 < L := Finset.prod_pos (fun i _ => hd i)
  refine ⟨grid (2*L) (point u v), grid_nonempty (by omega) _, ?_⟩
  intro i
  rw [hpair]
  have hdiv : d i ∣ L := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  rcases hdir i with h | h
  · apply tiles_grid_left (hd i) hdiv _ (point_injective hdet) (a i) (b i)
    intro k j
    rw [h]
    change lin u v _ = lin u v _ + _
    rw [←lin_add]
    congr 1
  · apply tiles_grid_right (hd i) hdiv _ (point_injective hdet) (a i) (b i)
    intro k j
    rw [h]
    change lin u v _ = lin u v _ + _
    rw [←lin_add]
    congr 1

end DominoCharts


namespace DominoCharts
open OMA.S_mo_425311
open Finset

def subPoint {n : ℕ} (v : Fin n → Lattice) (s : Finset (Fin n)) : Lattice :=
  ∑ i ∈ s, v i

def Dissociated {n : ℕ} (D : Fin n → Finset Lattice) : Prop :=
  ∃ a b : Fin n → Lattice, (∀ i, D i = {a i,b i}) ∧
    Function.Injective (subPoint (fun i => b i-a i))

/-- The distinct subset sums form a common figure. Removing the ith bit gives
the index of the translate in the tiling by the ith domino. -/
theorem common_dissociated {n : ℕ} {D : Fin n → Finset Lattice} (h : Dissociated D) :
    ∃ B : Finset Lattice, B.Nonempty ∧ ∀ i, TilesByTranslation (D i) B := by
  classical
  obtain ⟨a,b,hpair,hinj⟩ := h
  let v := fun i => b i-a i
  let pos := subPoint v
  let B := (univ : Finset (Finset (Fin n))).image pos
  refine ⟨B,⟨pos ∅,mem_image.mpr ⟨∅,mem_univ _,rfl⟩⟩,?_⟩
  intro i
  rw [hpair]
  let T := {s : Finset (Fin n) // i ∉ s}
  let code := fun (s : T) (c : Bool) => if c then insert i s.val else s.val
  let start := fun (s : T) => pos s.val - a i
  have chart (s : T) (c : Bool) :
      start s + (if c then b i else a i) = pos (code s c) := by
    cases c with
    | false => exact sub_add_cancel _ _
    | true =>
      change pos s.val - a i + b i = ∑ j ∈ insert i s.val, v j
      rw [sum_insert s.property]
      change pos s.val - a i + b i = (b i-a i) + pos s.val
      abel
  apply tile_chart (a i) (b i) start
  · intro z
    constructor
    · rintro hz
      obtain ⟨s,_,rfl⟩ := mem_image.mp hz
      by_cases hi : i∈s
      · let t : T := ⟨s.erase i,notMem_erase i s⟩
        exact ⟨t,true,by rw [chart]; change pos s=pos (insert i (s.erase i)); rw [insert_erase hi]⟩
      · exact ⟨⟨s,hi⟩,false,by rw [chart];rfl⟩
    · rintro ⟨s,c,rfl⟩
      rw [chart]
      exact mem_image.mpr ⟨code s c,mem_univ _,rfl⟩
  · intro s t c e he
    rw [chart,chart] at he
    have eqcode := hinj he
    have eraseCode (z : T) (f : Bool) : (code z f).erase i = z.val := by
      cases f <;> simp [code,z.property]
    exact Subtype.ext ((eraseCode s c).symm.trans
      ((congrArg (fun X : Finset (Fin n) => X.erase i) eqcode).trans (eraseCode t e)))

end DominoCharts

namespace DominoCharts
open OMA.S_mo_425311
open Finset

def triangleCells : Finset Lattice := {(0,0),(0,1),(1,0),(1,1),(1,2),(1,3),(2,1),(2,2),(2,3),(2,4),(3,1),(3,2),(3,3),(3,4),(4,2),(4,3)}
def edgeVector : Fin 3 → Lattice := ![(1,0),(0,1),(1,1)]
def edgeStart : Fin 3 → Fin 8 → Lattice := ![![(0,0),(0,1),(1,2),(1,3),(2,1),(2,4),(3,2),(3,3)],![(0,0),(1,0),(1,2),(2,1),(2,3),(3,1),(3,3),(4,2)],![(0,0),(0,1),(1,0),(1,3),(2,2),(2,3),(3,1),(3,2)]]

def vertex (d : Fin 3) (p : Fin 8 × Bool) : Lattice :=
  edgeStart d p.1 + (if p.2 then edgeVector d else 0)

theorem triangle_cover : ∀ d : Fin 3,
    (univ : Finset (Fin 8 × Bool)).image (vertex d) = triangleCells := by decide +kernel

theorem triangle_unique : ∀ (d : Fin 3) (p q : Fin 8 × Bool),
    vertex d p = vertex d q → p=q := by decide +kernel

def Triangle {n : ℕ} (D : Fin n → Finset Lattice) : Prop :=
  ∃ u v : Lattice, det u v ≠ 0 ∧ ∀ i, ∃ (a b : Lattice) (d : Fin 3),
    D i={a,b} ∧ b-a=lin u v (edgeVector d)

theorem common_triangle {n : ℕ} {D : Fin n → Finset Lattice} (h : Triangle D) :
    ∃ B : Finset Lattice, B.Nonempty ∧ ∀ i, TilesByTranslation (D i) B := by
  classical
  obtain ⟨u,v,hd,hD⟩ := h
  have nonempty : triangleCells.Nonempty := ⟨(0,0),by decide⟩
  refine ⟨triangleCells.image (lin u v),nonempty.image _,?_⟩
  intro i
  obtain ⟨a,b,d,hpair,hdir⟩ := hD i
  rw [hpair]
  let start := fun j => lin u v (edgeStart d j)-a
  have chart (j : Fin 8) (c : Bool) :
      start j + (if c then b else a) = lin u v (vertex d (j,c)) := by
    cases c with
    | false => simp [start,vertex]
    | true =>
      change lin u v (edgeStart d j)-a+b=lin u v (edgeStart d j+edgeVector d)
      rw [lin_add,←hdir]
      abel
  apply tile_chart a b start
  · intro z
    constructor
    · intro hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      rw [←triangle_cover d] at hx
      obtain ⟨⟨j,c⟩,_,rfl⟩ := mem_image.mp hx
      exact ⟨j,c,(chart j c).symm⟩
    · rintro ⟨j,c,rfl⟩
      rw [chart]
      apply mem_image.mpr
      refine ⟨_,?_,rfl⟩
      rw [←triangle_cover d]
      exact mem_image.mpr ⟨(j,c),mem_univ _,rfl⟩
  · intro j k c e he
    rw [chart,chart] at he
    exact congrArg (fun z : Fin 8 × Bool => z.1) (triangle_unique d _ _ (lin_injective hd he))
end DominoCharts

theorem OMA.solution : OMA.R_mo_425311_R1.H2 := by
  intro n D h
  rcases h with h | h | h
  · exact DominoCharts.common_two_directions h
  · exact DominoCharts.common_dissociated h
  · exact DominoCharts.common_triangle h
