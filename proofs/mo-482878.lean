import OMAStatements.S_mo_482878
import Mathlib

namespace Conjectures.SymplecticWalk
export OMA.S_mo_482878 (Path Shape Step columns coord dimensionProduct glTranspose height orderedCells rectangle start weylDimension weylNumerator)
end Conjectures.SymplecticWalk

/-! Centering an odd power at two neighboring points gives an odd monic polynomial after averaging. -/
namespace Conjectures.SymplecticWalk
open Finset Polynomial
noncomputable section

def binCoeff (j r : ℕ) (a : ℚ) : ℚ :=
  ((2*j+1).choose (2*r+1) : ℚ) * a^(2*(j-r))

def centerPoly (j : ℕ) (a : ℚ) : Polynomial ℚ :=
  ∑ r ∈ range (j+1), C (binCoeff j r a) * X^r

lemma binCoeff_top (j : ℕ) (a : ℚ) : binCoeff j j a = 1 := by simp [binCoeff]

lemma poly_coeff (j r : ℕ) (a : ℚ) :
    (centerPoly j a).coeff r = if r ≤ j then binCoeff j r a else 0 := by
  unfold centerPoly
  simp only [finsetSum_coeff,coeff_C_mul,coeff_X_pow,mul_ite,mul_one,mul_zero]
  simp

lemma poly_degree (j : ℕ) (a : ℚ) : (centerPoly j a).natDegree = j := by
  apply le_antisymm
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro r hr
    simp [poly_coeff,not_le.mpr hr]
  · apply le_natDegree_of_ne_zero
    simp [poly_coeff,binCoeff_top]

lemma poly_monic (j : ℕ) (a : ℚ) : (centerPoly j a).Monic := by
  unfold Monic leadingCoeff
  simp [poly_degree,poly_coeff,binCoeff_top]

lemma split_pairs (f : ℕ → ℚ) (d : ℕ) :
    ∑ i ∈ range (2*d), f i = ∑ j ∈ range d, (f (2*j)+f (2*j+1)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show 2*(d+1)=2*d+1+1 by omega,sum_range_succ,sum_range_succ,ih,sum_range_succ (f:=fun j => f (2*j)+f (2*j+1))]
    ring

lemma centered_power (v a : ℚ) (j : ℕ) :
    (v-a)^(2*j+1)+(v+a)^(2*j+1) = 2*v*(centerPoly j a).eval (v^2) := by
  rw [sub_eq_add_neg,add_pow,add_pow,← Finset.sum_add_distrib]
  rw [show 2*j+1+1 = 2*(j+1) by omega,split_pairs]
  simp only [centerPoly,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  have h : r ≤ j := by simpa using hr
  have e0 : 2*j+1-2*r = 2*(j-r)+1 := by omega
  have e1 : 2*j+1-(2*r+1) = 2*(j-r) := by omega
  simp only [e0,e1,pow_add,pow_one,pow_mul,neg_sq,binCoeff]
  ring

end
end Conjectures.SymplecticWalk

/-! Averaging the odd alternant over simultaneous half-steps. -/
namespace Conjectures.SymplecticWalk
open Matrix Finset Polynomial
noncomputable section

def oddDet {n : ℕ} (x : Fin n → ℚ) : ℚ :=
  (Matrix.of fun i j : Fin n => x i^(2*j.val+1)).det

lemma odd_vandermonde {n : ℕ} (x : Fin n → ℚ) :
    oddDet x = (∏ i, x i) * (vandermonde (fun i => x i^2)).det := by
  rw [← Matrix.det_mul_column]
  unfold oddDet
  congr 1
  ext i j
  simp only [Matrix.of_apply,Matrix.vandermonde_apply,pow_add,pow_one,pow_mul]
  ring

lemma odd_product {n : ℕ} (x : Fin n → ℚ) :
    oddDet x = (∏ i, x i) * ∏ i : Fin n, ∏ j ∈ Ioi i, (x j^2-x i^2) := by
  rw [odd_vandermonde,Matrix.det_vandermonde]

lemma repeated_odd {n : ℕ} (x : Fin n → ℚ) (h : ¬ Function.Injective x) : oddDet x = 0 := by
  classical
  obtain ⟨i,j,eq,ne⟩ := Function.not_injective_iff.mp h
  apply Matrix.det_zero_of_row_eq ne
  funext k
  simp [eq]

def half (t : Bool) : ℚ := if t then 1/2 else -(1/2)

lemma average {n : ℕ} (v : Fin n → ℚ) :
    ∑ b : Fin n → Bool, oddDet (fun i => v i + half (b i)) = 2^n * oddDet v := by
  classical
  let row := fun (i : Fin n) (b : Bool) (j : Fin n) => (v i+half b)^(2*j.val+1)
  have h := (Matrix.detRowAlternating (n:=Fin n) (R:=ℚ)).toMultilinearMap.map_sum row
  change (Matrix.of fun i j => (∑ b : Bool, row i b) j).det =
    ∑ b : Fin n → Bool, oddDet (fun i => v i + half (b i)) at h
  rw [← h]
  have hm : (Matrix.of fun i j => (∑ b : Bool, row i b) j) =
      Matrix.of (fun i j : Fin n => (2*v i) * (centerPoly j.val (1/2)).eval (v i^2)) := by
    ext i j
    simpa [row,half,Fintype.sum_bool,sub_eq_add_neg,add_comm] using centered_power (v i) (1/2) j.val
  rw [hm]
  let A := Matrix.of fun i j : Fin n => (centerPoly j.val (1/2)).eval (v i ^ 2)
  change (Matrix.of fun i j => (2*v i)*A i j).det = _
  rw [Matrix.det_mul_column,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have ha : A.det = (vandermonde (fun i => v i^2)).det :=
    (Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde _ _
      (fun j => poly_degree j.val (1/2)) (fun j => poly_monic j.val (1/2))).symm
  rw [ha,odd_vandermonde]
  ring

end
end Conjectures.SymplecticWalk

/-! Noncolliding vertical-strip paths and the discrete averaging identity. -/
namespace Conjectures.SymplecticWalk
open Finset
noncomputable section


def advance {n : ℕ} (u : Fin n → ℕ) (b : Step n) : Fin n → ℕ := fun i => u i + (b i).toNat

def endpoint {n : ℕ} : (k : ℕ) → (Fin n → ℕ) → Path n k → (Fin n → ℕ)
  | 0,u,_ => u
  | k+1,u,p => endpoint k (advance u (p 0)) (Fin.tail p)

def legal {n : ℕ} : (k : ℕ) → (Fin n → ℕ) → Path n k → Prop
  | 0,u,_ => StrictMono u
  | k+1,u,p => StrictMono u ∧ legal k (advance u (p 0)) (Fin.tail p)

def walkSum {n : ℕ} (k : ℕ) (u : Fin n → ℕ) : ℚ := by
  classical
  exact ∑ p : Path n k, if legal k u p then oddDet (fun i => (endpoint k u p i : ℚ)) else 0

lemma start_legal {n k : ℕ} {u : Fin n → ℕ} {p : Path n k} (h : legal k u p) : StrictMono u := by
  cases k with
  | zero => exact h
  | succ k => exact h.1

lemma end_legal {n k : ℕ} {u : Fin n → ℕ} {p : Path n k} (h : legal k u p) :
    StrictMono (endpoint k u p) := by
  induction k generalizing u with
  | zero => exact h
  | succ k ih => exact ih h.2

lemma sum_succ {n : ℕ} (k : ℕ) (u : Fin n → ℕ) (hu : StrictMono u) :
    walkSum (k+1) u = ∑ b : Step n, walkSum k (advance u b) := by
  classical
  unfold walkSum
  rw [← (Fin.consEquiv (fun _ : Fin (k+1) => Step n)).sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro p _
  simp [legal,endpoint,hu,Fin.consEquiv]

lemma advance_mono {n : ℕ} (u : Fin n → ℕ) (hu : StrictMono u) (b : Step n) :
    Monotone (advance u b) := by
  intro i j hij
  rcases eq_or_lt_of_le hij with e|h
  · subst j; rfl
  · have hlt := hu h
    unfold advance
    cases b i <;> cases b j <;> simp_all <;> omega

def shift {n : ℕ} (u : Fin n → ℕ) (s : ℚ) : Fin n → ℚ := fun i => u i + s

lemma killed {n : ℕ} (u : Fin n → ℕ) (hu : Monotone u) (h : ¬ StrictMono u) (s : ℚ) :
    oddDet (shift u s) = 0 := by
  apply repeated_odd
  intro hinj
  apply h
  apply hu.strictMono_of_injective
  intro i j e
  apply hinj
  simp [shift,e]

lemma walk_formula {n : ℕ} (k : ℕ) (u : Fin n → ℕ) (hu : StrictMono u) :
    walkSum k u = (2:ℚ)^(n*k) * oddDet (shift u (k/2)) := by
  classical
  induction k generalizing u with
  | zero =>
    simp [walkSum,endpoint,legal,hu]
    congr 1
    funext i
    simp [shift]
  | succ k ih =>
    rw [sum_succ k u hu]
    have all (b : Step n) : walkSum k (advance u b) =
        (2:ℚ)^(n*k) * oddDet (shift (advance u b) (k/2)) := by
      by_cases hb : StrictMono (advance u b)
      · exact ih _ hb
      · have hl (p : Path n k) : ¬ legal k (advance u b) p := fun h => hb (start_legal h)
        simp [walkSum,hl,killed _ (advance_mono u hu b) hb]
    simp_rw [all]
    rw [← Finset.mul_sum]
    let v := shift u (((k:ℚ)+1)/2)
    have eq (b : Step n) : shift (advance u b) (k/2) = fun i => v i + half (b i) := by
      funext i
      simp only [v,shift,advance,Nat.cast_add]
      cases b i <;> simp [half] <;> ring
    simp_rw [eq]
    rw [average, Nat.mul_succ, pow_add]
    simp [v,mul_assoc]

end
end Conjectures.SymplecticWalk

/-! Encoding a semistandard transpose tableau by the entries in its columns. -/
namespace Conjectures.SymplecticWalk
open Finset
noncomputable section


lemma start_strict (n : ℕ) : StrictMono (start n) := by
  intro i j hij
  exact Nat.add_lt_add_right hij 1

/-- Number of entries strictly below t in column i, with the columns indexed from right to left. -/
def countAt {n k : ℕ} (p : Path n k) (t : ℕ) (i : Fin n) : ℕ :=
  ∑ q : Fin k, if q.val < t then (p q i).toNat else 0

lemma countAt_zero {n k : ℕ} (p : Path n k) (i : Fin n) : countAt p 0 i = 0 := by simp [countAt]

lemma countAt_tail {n k : ℕ} (p : Path n (k+1)) (t : ℕ) (i : Fin n) :
    countAt p (t+1) i = (p 0 i).toNat + countAt (Fin.tail p) t i := by
  rw [countAt,Fin.sum_univ_succ]
  simp [countAt,Fin.tail]

lemma endpoint_eq {n k : ℕ} (u : Fin n → ℕ) (p : Path n k) (i : Fin n) :
    endpoint k u p i = u i + countAt p k i := by
  induction k generalizing u with
  | zero => simp [endpoint,countAt_zero]
  | succ k ih =>
    rw [endpoint,ih,countAt_tail]
    simp [advance,Nat.add_assoc]

lemma strict_prefix {n k : ℕ} (u : Fin n → ℕ) (p : Path n k) :
    legal k u p ↔ ∀ t ≤ k, StrictMono (fun i => u i + countAt p t i) := by
  induction k generalizing u with
  | zero => simp [legal,countAt]
  | succ k ih =>
    rw [legal,ih]
    constructor
    · rintro ⟨h0,h⟩ (t|t) ht
      · simpa only [countAt_zero,Nat.add_zero] using h0
      · simpa only [advance,countAt_tail,Nat.add_assoc] using h t (by omega)
    · intro h
      refine ⟨?_,?_⟩
      · simpa only [countAt_zero,Nat.add_zero] using h 0 (by omega)
      · intro t ht
        simpa only [countAt_tail,advance,Nat.add_assoc] using h (t+1) (by omega)

lemma start_iff {n : ℕ} (v : Fin n → ℕ) :
    StrictMono (fun i => start n i + v i) ↔ Monotone v := by
  cases n with
  | zero => simp [StrictMono,Monotone]
  | succ n =>
    rw [Fin.strictMono_iff_lt_succ, Fin.monotone_iff_le_succ]
    simp only [start,Fin.val_castSucc,Fin.val_succ]
    constructor <;> intro h i <;> specialize h i <;> omega

/-- A column is encoded by its strictly increasing set of entries.
The prefix counts say that boxes with entries below t form a Young diagram. -/
def tableau {n k : ℕ} (p : Path n k) : Prop := ∀ t ≤ k, Monotone (countAt p t)

lemma tableau_legal {n k : ℕ} (p : Path n k) : tableau p ↔ legal k (start n) p := by
  simp only [tableau,strict_prefix,start_iff]


lemma column_count {n k : ℕ} (p : Path n k) (t : ℕ) (i : Fin n) :
    countAt p t i = ((columns p i).filter fun a => a.val<t).card := by
  classical
  rw [Finset.card_filter]
  unfold countAt columns
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro q _
  cases p q i <;> simp

end
end Conjectures.SymplecticWalk

/-! Ordinary row-weak, column-strict tableau entries, read in increasing order down each column. -/
namespace Conjectures.SymplecticWalk
open Finset
noncomputable section

lemma rank_lt {k : ℕ} (s : Finset (Fin k)) (r : Fin s.card) (t : ℕ) :
    (s.orderEmbOfFin rfl r).val < t ↔ r.val < (s.filter fun a => a.val<t).card := by
  classical
  let S := univ.filter (fun i : Fin s.card => (s.orderEmbOfFin rfl i).val < t)
  have hcard : S.card = (s.filter fun a => a.val<t).card := by
    apply Finset.card_bij (fun i _ => s.orderEmbOfFin rfl i)
    · intro i hi
      exact mem_filter.mpr ⟨s.orderEmbOfFin_mem rfl i,(mem_filter.mp hi).2⟩
    · intro i _ j _ e
      exact (s.orderEmbOfFin rfl).injective e
    · intro a ha
      let a' : s := ⟨a,(mem_filter.mp ha).1⟩
      let i := (s.orderIsoOfFin rfl).symm a'
      have eq : s.orderEmbOfFin rfl i = a := congrArg Subtype.val ((s.orderIsoOfFin rfl).apply_symm_apply a')
      exact ⟨i,mem_filter.mpr ⟨mem_univ _,by rw [eq]; exact (mem_filter.mp ha).2⟩,eq⟩
  rw [← hcard]
  constructor
  · intro h
    have sub : Iic r ⊆ S := by
      intro i hi
      apply mem_filter.mpr
      exact ⟨mem_univ _,lt_of_le_of_lt ((s.orderEmbOfFin rfl).monotone (mem_Iic.mp hi)) h⟩
    have hc := card_le_card sub
    rw [Fin.card_Iic] at hc
    omega
  · intro h
    by_contra hh
    have sub : S ⊆ Iio r := by
      intro i hi
      apply mem_Iio.mpr
      by_contra hn
      have hle := (s.orderEmbOfFin rfl).monotone (le_of_not_gt hn)
      exact hh (lt_of_le_of_lt hle (mem_filter.mp hi).2)
    have hc := card_le_card sub
    rw [Fin.card_Iio] at hc
    omega


lemma entries_iff {n k : ℕ} (p : Path n k) : orderedCells p ↔ tableau p := by
  classical
  constructor
  · intro ord t ht i j hij
    rw [column_count,column_count]
    let s := columns p i
    let u := columns p j
    let a := (s.filter (fun z => z.val<t)).card
    change a ≤ (u.filter _).card
    by_cases ha : a=0
    · simp [ha]
    have le : a ≤ s.card := card_le_card (filter_subset _ _)
    let r : Fin s.card := ⟨a-1,by omega⟩
    have hsmall : (s.orderEmbOfFin rfl r).val < t := (rank_lt s r t).mpr (by change a-1 < a; omega)
    obtain ⟨hr,hord⟩ := ord i j hij r
    have hu : ((u.orderEmbOfFin rfl) ⟨r.val,hr⟩).val < t := lt_of_le_of_lt hord hsmall
    have bound := (rank_lt u ⟨r.val,hr⟩ t).mp hu
    change a-1 < (u.filter _).card at bound
    omega
  · intro tab i j hij r
    let s := columns p i
    let u := columns p j
    let t := (s.orderEmbOfFin rfl r).val+1
    have ht : t ≤ k := by have := (s.orderEmbOfFin rfl r).isLt; dsimp [t]; omega
    have hs := (rank_lt s r t).mp (by exact Nat.lt_succ_self _)
    have hm := tab t ht hij
    rw [column_count,column_count] at hm
    have hu : r.val < (u.filter fun z => z.val<t).card := lt_of_lt_of_le hs hm
    have hr : r.val < u.card := lt_of_lt_of_le hu (card_le_card (filter_subset _ _))
    refine ⟨hr,?_⟩
    have hsmall := (rank_lt u ⟨r.val,hr⟩ t).mpr hu
    exact Nat.lt_succ_iff.mp hsmall

end
end Conjectures.SymplecticWalk

/-! The two Weyl dimensions as a tableau count and an odd Vandermonde quotient. -/
namespace Conjectures.SymplecticWalk
open Finset
noncomputable section




lemma height_full {n k : ℕ} (p : Path n k) (i : Fin n) :
    (height p i).val = countAt p k i := by
  rw [column_count]
  change (columns p i).card = _
  rw [Finset.filter_eq_self.mpr (fun j _ => j.isLt)]

lemma height_mem {n k : ℕ} {p : Path n k} (hp : orderedCells p) : height p ∈ rectangle n k := by
  classical
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  intro i j hij
  change (height p i).val ≤ (height p j).val
  rw [height_full,height_full]
  exact (entries_iff p).mp hp k (le_refl _) hij


def base (n : ℕ) : ℚ := oddDet (fun i => (start n i:ℚ))

def numerator {n k : ℕ} (lam : Shape n k) : ℚ :=
  oddDet (fun i => (start n i + (lam i).val : ℕ))

/-- Type-C Weyl dimension formula, with uᵢ=i+1+λᵢ in increasing order. -/
def spDimension {n k : ℕ} (lam : Shape n k) : ℚ := numerator lam / base n

lemma numerator_end {n k : ℕ} (p : Path n k) :
    numerator (height p) = oddDet (fun i => (endpoint k (start n) p i : ℚ)) := by
  unfold numerator
  congr 1
  funext i
  rw [height_full,endpoint_eq]

lemma sum_by_tableaux (n k : ℕ) :
    (∑ lam ∈ rectangle n k, (glTranspose lam : ℚ) * spDimension lam) =
    walkSum k (start n) / base n := by
  classical
  unfold glTranspose
  simp only [Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,Finset.sum_mul]
  rw [Finset.sum_comm]
  unfold walkSum
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : orderedCells p
  · have hl := (tableau_legal p).mp ((entries_iff p).mp h)
    rw [if_pos hl]
    rw [Finset.sum_eq_single (height p)]
    · simp [h,spDimension,numerator_end]
    · intro a _ ha
      simp [Ne.symm ha]
    · exact fun hbad => (hbad (height_mem h)).elim
  · have hl : ¬ legal k (start n) p := fun e => h ((entries_iff p).mpr ((tableau_legal p).mpr e))
    simp [h,hl]

end
end Conjectures.SymplecticWalk

/-! Evaluate the Weyl quotient and telescope its triangular denominator. -/
namespace Conjectures.SymplecticWalk
open Finset
noncomputable section


lemma coord_pos {n : ℕ} (i : Fin n) : 0 < coord i := by unfold coord; positivity
lemma coord_lt {n : ℕ} {i j : Fin n} (h : i<j) : coord i < coord j := by
  unfold coord
  have hc : (i.val : ℚ) < (j.val : ℚ) := Nat.cast_lt.mpr (show i.val < j.val from h)
  linarith

def factor {n : ℕ} (k : ℕ) (i j : Fin n) : ℚ :=
  (k+coord i+coord j)/(coord i+coord j)

lemma pair_ratio {n : ℕ} (k : ℕ) (i j : Fin n) (h : i<j) :
    ((coord j + k/2)^2 - (coord i + k/2)^2)/(coord j^2-coord i^2) = factor k i j := by
  have h1 := coord_pos i
  have h2 := coord_pos j
  have h3 := coord_lt h
  have h4 : coord j^2-coord i^2 ≠ 0 := by nlinarith
  have h5 : coord i+coord j ≠ 0 := by linarith
  unfold factor
  field_simp [h4,h5]
  ring

lemma diag_ratio {n : ℕ} (k : ℕ) (i : Fin n) :
    (coord i + k/2)/coord i = factor k i i := by
  have h1 := coord_pos i
  have h2 : coord i+coord i ≠ 0 := by linarith
  unfold factor
  field_simp [h1.ne',h2]
  ring

lemma swap_strict {n : ℕ} (f : Fin n → Fin n → ℚ) :
    (∏ i, ∏ j ∈ Ioi i, f i j) = ∏ j, ∏ i ∈ Iio j, f i j := by
  classical
  have hl (i : Fin n) : (∏ j ∈ Ioi i, f i j) = ∏ j, if i<j then f i j else 1 := by
    rw [← Finset.prod_filter]
    congr 1
    ext j; simp
  have hr (j : Fin n) : (∏ i ∈ Iio j, f i j) = ∏ i, if i<j then f i j else 1 := by
    rw [← Finset.prod_filter]
    congr 1
    ext i; simp
  simp_rw [hl,hr]
  rw [Finset.prod_comm]

lemma ratio (n k : ℕ) :
    oddDet (shift (start n) (k/2)) / base n = ∏ j : Fin n, ∏ i ∈ Iic j, factor k i j := by
  have es (i : Fin n) : (start n i : ℚ) = coord i := by simp [start,coord]
  unfold base
  simp only [odd_product,shift,es]
  rw [mul_div_mul_comm,← Finset.prod_div_distrib,← Finset.prod_div_distrib]
  simp_rw [← Finset.prod_div_distrib,diag_ratio]
  have hp (i : Fin n) : (∏ j ∈ Ioi i,
      ((coord j+k/2)^2-(coord i+k/2)^2)/(coord j^2-coord i^2)) =
      ∏ j ∈ Ioi i, factor k i j := Finset.prod_congr rfl (fun j hj => pair_ratio k i j (mem_Ioi.mp hj))
  simp_rw [hp]
  rw [swap_strict,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  rw [Finset.Iic_eq_cons_Iio, Finset.prod_cons]

lemma rational_telescope (b : ℚ) (hb : 0 < b) (m : ℕ) :
    (∏ r ∈ range m, (b+r+1)/(b+r)) = (b+m)/b := by
  induction m with
  | zero => simp [hb.ne']
  | succ m ih =>
    rw [Finset.prod_range_succ,ih,Nat.cast_succ]
    have h : b+(m:ℚ) ≠ 0 := by positivity
    field_simp [hb.ne',h]
    ring

lemma column_telescope {n : ℕ} (j : Fin n) :
    (∏ i ∈ Iic j, (coord i+coord j)/(coord i+coord j-1)) = 2 := by
  have e : (∏ i ∈ Iic j, (coord i+coord j)/(coord i+coord j-1)) =
      ∏ r ∈ range (j.val+1), (coord j+r+1)/(coord j+r) := by
    apply Finset.prod_bij (fun i _ => i.val)
    · intro i hi
      have h : i ≤ j := mem_Iic.mp hi
      exact mem_range.mpr (Nat.lt_succ_of_le h)
    · intro i _ i' _ eq
      exact Fin.ext eq
    · intro a ha
      have h := mem_range.mp ha
      exact ⟨⟨a,by omega⟩,mem_Iic.mpr (by exact Nat.le_of_lt_succ h),rfl⟩
    · intro i _
      unfold coord
      ring_nf
  rw [e,rational_telescope _ (coord_pos j)]
  unfold coord
  push_cast
  have h : (j.val:ℚ)+1 ≠ 0 := by positivity
  field_simp
  ring


lemma final_product (n k : ℕ) (hk : 0<k) :
    (2:ℚ)^(n*k) * ∏ j : Fin n, ∏ i ∈ Iic j, factor k i j = dimensionProduct n k := by
  have one (i j : Fin n) : ((k:ℚ)+coord i+coord j)/(coord i+coord j-1) =
      factor k i j * ((coord i+coord j)/(coord i+coord j-1)) := by
    have h : coord i+coord j ≠ 0 := (add_pos (coord_pos _) (coord_pos _)).ne'
    unfold factor
    field_simp [h]
  unfold dimensionProduct
  simp_rw [one,Finset.prod_mul_distrib,column_telescope]
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [show n*k = n*(k-1)+n by rw [← Nat.mul_succ]; congr 1; omega,pow_add]
  ring

theorem dimension_identity (n k : ℕ) (hk : 0<k) :
    (∑ lam ∈ rectangle n k, (glTranspose lam : ℚ)*spDimension lam) = dimensionProduct n k := by
  rw [sum_by_tableaux,walk_formula _ _ (start_strict n),mul_div_assoc,ratio,final_product n k hk]



theorem unrestricted (n k : ℕ) (hk : 0<k) :
    (∑ lam ∈ rectangle n k, (glTranspose lam : ℚ)*weylDimension lam) =
      dimensionProduct n k := by
  simpa only [weylDimension,weylNumerator,spDimension,numerator,base,odd_product]
    using dimension_identity n k hk

end
end Conjectures.SymplecticWalk
theorem OMA.solution : type_of% @OMA.S_mo_482878.main := fun n k _ hk =>
  Conjectures.SymplecticWalk.unrestricted n k hk
