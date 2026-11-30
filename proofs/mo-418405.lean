import OMAStatements.S_mo_418405
import Mathlib

/-! Complete coefficient formula for MathOverflow 418405. Formal proof by @NOELOO6. -/

/-! The degree-d coefficient of the negative-binomial product, expanded by allocating the two exponents at every grid cell. -/
namespace Conjectures.SchurGrid
variable {K : Type*} [Field K] [CharZero K]
open scoped BigOperators
open Finset PowerSeries

abbrev Grid (m n : ℕ) := Fin m × Fin n

def degreeGrids (m n d : ℕ) : Finset (Grid m n →₀ ℕ) :=
  Finset.finsuppAntidiag Finset.univ d

abbrev Atom (m n d : ℕ) := (k : ↥(degreeGrids m n d)) × ((i : Grid m n) → Fin (k.val i+1))

noncomputable def cell (w x y : K) : PowerSeries K :=
  PowerSeries.rescale (-(x+y)) (PowerSeries.binomialSeries K (-w))

noncomputable def productCoeff {m n : ℕ} (d : ℕ) (w : K) (x : Fin m → K) (y : Fin n → K) : K :=
  PowerSeries.coeff d (∏ i : Grid m n, cell w (x i.1) (y i.2))

noncomputable def cellWeight (w : K) (r h : ℕ) : K :=
  (-1:K)^r * Ring.choose (-w) r * (r.choose h : K)

noncomputable def weight {m n d : ℕ} (w : K) (a : Atom m n d) : K :=
  ∏ i, cellWeight w (a.1.val i) (a.2 i).val

def rowDegree {m n d : ℕ} (a : Atom m n d) (i : Fin m) : ℕ := ∑ j : Fin n, (a.2 (i,j)).val
def colDegree {m n d : ℕ} (a : Atom m n d) (j : Fin n) : ℕ :=
  ∑ i : Fin m, (a.1.val (i,j) - (a.2 (i,j)).val)

noncomputable def mon {n : ℕ} (x : Fin n → K) (e : Fin n → ℕ) : K := ∏ i, x i ^ e i

lemma cell_coeff (w x y : K) (r : ℕ) : PowerSeries.coeff r (cell w x y) =
    ∑ h : Fin (r+1), cellWeight w r h.val * x^h.val * y^(r-h.val) := by
  rw [cell,PowerSeries.coeff_rescale,PowerSeries.binomialSeries_coeff,smul_eq_mul,mul_one]
  rw [show -(x+y)=(-1:K)*(x+y) by ring,mul_pow,add_pow, Finset.mul_sum,Finset.sum_mul]
  rw [Fin.sum_univ_eq_sum_range (fun h => cellWeight w r h * x^h * y^(r-h)) (r+1)]
  apply Finset.sum_congr rfl
  intro h _
  unfold cellWeight
  ring

lemma atom_monomial {m n d : ℕ} (w : K) (x : Fin m → K) (y : Fin n → K) (a : Atom m n d) :
    (∏ i : Grid m n, cellWeight w (a.1.val i) (a.2 i).val *
      x i.1 ^ (a.2 i).val * y i.2 ^ (a.1.val i-(a.2 i).val)) =
      weight w a * mon x (rowDegree a) * mon y (colDegree a) := by
  simp only [Finset.prod_mul_distrib,weight,mon]
  congr 1
  · congr 1
    rw [Fintype.prod_prod_type]
    apply Finset.prod_congr rfl
    intro i _
    simp [rowDegree,Finset.prod_pow_eq_pow_sum]
  · rw [Fintype.prod_prod_type,Finset.prod_comm]
    apply Finset.prod_congr rfl
    intro j _
    simp [colDegree,Finset.prod_pow_eq_pow_sum]

lemma product_expansion {m n : ℕ} (d : ℕ) (w : K) (x : Fin m → K) (y : Fin n → K) :
    productCoeff d w x y = ∑ a : Atom m n d, weight w a * mon x (rowDegree a) * mon y (colDegree a) := by
  classical
  rw [productCoeff,PowerSeries.coeff_prod,Fintype.sum_sigma]
  change (∑ k ∈ degreeGrids m n d, ∏ i : Grid m n, PowerSeries.coeff (k i) (cell w (x i.1) (y i.2))) = _
  rw [← Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro k _
  simp_rw [cell_coeff]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro choice _
  exact atom_monomial w x y ⟨k,choice⟩

lemma product_symm {m n : ℕ} (d : ℕ) (w : K) (x : Fin m → K) (y : Fin n → K)
    (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) :
    productCoeff d w (x ∘ σ) (y ∘ τ)=productCoeff d w x y := by
  unfold productCoeff
  congr 1
  exact (σ.prodCongr τ).prod_comp (fun i : Grid m n => cell w (x i.1) (y i.2))

end Conjectures.SchurGrid

namespace Conjectures.SchurGrid
variable {K : Type*} [Field K] [CharZero K]
open Finset Matrix

noncomputable def sgn {n : ℕ} (σ : Equiv.Perm (Fin n)) : K := (Equiv.Perm.sign σ : ℤ)
noncomputable def alternant {n : ℕ} (x : Fin n → K) (e : Fin n → ℕ) : K :=
  (Matrix.of fun i j => x i ^ e j).det
def stair {n : ℕ} (i : Fin n) := i.val
def shifted {n : ℕ} (e : Fin n → ℕ) (i : Fin n) := i.val + e i

lemma alternant_sum {n : ℕ} (x : Fin n → K) (e : Fin n → ℕ) :
    alternant x e = ∑ σ : Equiv.Perm (Fin n), sgn σ * mon (x ∘ σ) e := by
  rw [alternant,Matrix.det_apply']
  rfl

lemma mon_shift {n : ℕ} (x : Fin n → K) (e : Fin n → ℕ) :
    mon x (shifted e)=mon x stair * mon x e := by
  simp [mon,shifted,stair,pow_add,Finset.prod_mul_distrib]

/-- Antisymmetrize after multiplying by the staircase monomial. -/
noncomputable def project {n : ℕ} (x : Fin n → K) : ((Fin n → K) → K) →ₗ[K] K :=
  ∑ σ : Equiv.Perm (Fin n), (sgn σ * mon (x ∘ σ) stair) • LinearMap.proj (x ∘ σ)

lemma project_apply {n : ℕ} (x : Fin n → K) (F : (Fin n → K) → K) :
    project x F= ∑ σ : Equiv.Perm (Fin n), sgn σ * mon (x ∘ σ) stair * F (x ∘ σ) := by
  classical
  simp [project,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]

lemma project_invariant {n : ℕ} (x : Fin n → K) (F : (Fin n → K) → K)
    (inv : ∀ σ : Equiv.Perm (Fin n), F (x ∘ σ)=F x) :
    project x F=alternant x stair * F x := by
  simp [project_apply,alternant_sum,inv,Finset.sum_mul]

lemma project_mon {n : ℕ} (x : Fin n → K) (e : Fin n → ℕ) :
    project x (fun X => mon X e)=alternant x (shifted e) := by
  rw [project_apply,alternant_sum]
  simp [mon_shift,mul_assoc]

lemma project_scaled {n : ℕ} (x : Fin n → K) (c : K) (F : (Fin n → K) → K) :
    project x (fun X => c*F X)=c*project x F := (project x).map_smul c F

lemma project_separated {m n : ℕ} (d : ℕ) (w : K) (x : Fin m → K) (y : Fin n → K) :
    productCoeff d w x y * alternant x stair * alternant y stair =
      ∑ a : Atom m n d, weight w a * alternant x (shifted (rowDegree a)) *
        alternant y (shifted (colDegree a)) := by
  classical
  let F := productCoeff (m:=m) (n:=n) d w
  have iy (X : Fin m → K) : project y (F X)=alternant y stair * F X y := by
    apply project_invariant
    intro τ
    exact product_symm d w X y (Equiv.refl _) τ
  have ix : project x (fun X => F X y)=alternant x stair*F x y := by
    apply project_invariant
    intro σ
    exact product_symm d w x y σ (Equiv.refl _)
  have closed : project x (fun X => project y (F X)) =
      productCoeff d w x y * alternant x stair * alternant y stair := by
    simp_rw [iy]
    rw [project_scaled,ix]
    dsimp [F]
    ring
  rw [←closed]
  have yform (X : Fin m → K) : project y (F X) =
      ∑ a : Atom m n d, weight w a * mon X (rowDegree a) * alternant y (shifted (colDegree a)) := by
    have eq : F X = ∑ a : Atom m n d, fun Y => weight w a * mon X (rowDegree a) * mon Y (colDegree a) := by
      funext Y
      simpa only [Finset.sum_apply] using product_expansion d w X Y
    rw [eq,map_sum]
    simp only [project_scaled,project_mon]
  simp_rw [yform]
  have eq : (fun X => ∑ a : Atom m n d, weight w a * mon X (rowDegree a) * alternant y (shifted (colDegree a))) =
      ∑ a : Atom m n d, fun X => (weight w a*alternant y (shifted (colDegree a))) * mon X (rowDegree a) := by
    funext X
    simp only [Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [eq,map_sum]
  simp only [project_scaled,project_mon]
  apply Finset.sum_congr rfl
  intro a _
  ring

end Conjectures.SchurGrid

namespace Conjectures.SchurGrid
variable {K : Type*} [Field K] [CharZero K]
open Finset Matrix

noncomputable def sorted {n : ℕ} (e : Fin n → ℕ) := e ∘ Tuple.sort e
noncomputable def sortSign {n : ℕ} (e : Fin n → ℕ) : K := sgn (Tuple.sort e).symm

def regular {m n d : ℕ} (a : Atom m n d) : Prop :=
  Function.Injective (shifted (rowDegree a)) ∧ Function.Injective (shifted (colDegree a))

noncomputable def terms (m n d : ℕ) : Finset (Atom m n d) := by
  classical
  exact Finset.univ.filter regular

abbrev Label (m n : ℕ) := (Fin m → ℕ) × (Fin n → ℕ)
noncomputable def label {m n d : ℕ} (a : Atom m n d) : Label m n :=
  (sorted (shifted (rowDegree a)), sorted (shifted (colDegree a)))

noncomputable def labels (m n d : ℕ) : Finset (Label m n) := (terms m n d).image label
noncomputable def signedWeight {m n d : ℕ} (w : K) (a : Atom m n d) : K :=
  weight w a * sortSign (shifted (rowDegree a)) * sortSign (shifted (colDegree a))

/-- Each strictly increasing exponent tuple represents the partition obtained by subtracting the staircase and reversing. -/
noncomputable def schurCoeff {m n : ℕ} (d : ℕ) (w : K) (l : Label m n) : K :=
  ∑ a ∈ (terms m n d).filter (fun a => label a=l), signedWeight w a

noncomputable def schur {n : ℕ} (x : Fin n → K) (l : Fin n → ℕ) : K :=
  alternant x l / alternant x stair

lemma sort_alternant {n : ℕ} (x : Fin n → K) (e : Fin n → ℕ) :
    alternant x e=sortSign e * alternant x (sorted e) := by
  let M : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => x i ^ sorted e j
  have eq : M.submatrix id (Tuple.sort e).symm = Matrix.of (fun i j => x i ^ e j) := by
    ext i j
    simp [M,sorted,Matrix.submatrix]
  have h := Matrix.det_permute' (Tuple.sort e).symm M
  rw [eq] at h
  exact h

lemma repeated_zero {n : ℕ} (x : Fin n → K) (e : Fin n → ℕ) (h : ¬ Function.Injective e) : alternant x e=0 := by
  classical
  obtain ⟨i,j,eq,ne⟩ := Function.not_injective_iff.mp h
  apply Matrix.det_zero_of_column_eq ne
  intro k
  simp [eq]

lemma canonical_labels {m n d : ℕ} {l : Label m n} (hl : l ∈ labels m n d) :
    StrictMono l.1 ∧ StrictMono l.2 := by
  classical
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hl
  have h : regular a := (Finset.mem_filter.mp ha).2
  exact ⟨(Tuple.monotone_sort _).strictMono_of_injective (h.1.comp (Tuple.sort _).injective),
    (Tuple.monotone_sort _).strictMono_of_injective (h.2.comp (Tuple.sort _).injective)⟩

set_option maxHeartbeats 2000000 in
theorem bialternant_identity {m n : ℕ} (d : ℕ) (w : K) (x : Fin m → K) (y : Fin n → K) :
    productCoeff d w x y * alternant x stair * alternant y stair =
      ∑ l ∈ labels m n d, schurCoeff d w l * alternant x l.1 * alternant y l.2 := by
  classical
  rw [project_separated]
  let term := fun a : Atom m n d => weight w a * alternant x (shifted (rowDegree a)) *
    alternant y (shifted (colDegree a))
  have drop : (∑ a, term a) = ∑ a ∈ terms m n d, term a := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro a _ ha
    have hn : ¬ regular a := fun h => ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    rcases not_and_or.mp hn with hx|hy
    · simp [term,repeated_zero _ _ hx]
    · simp [term,repeated_zero _ _ hy]
  change (∑ a, term a)=_
  rw [drop]
  have group := Finset.sum_fiberwise_of_maps_to (s:=terms m n d) (t:=labels m n d)
    (g:=label) (fun a ha => Finset.mem_image_of_mem label ha) term
  rw [← group]
  apply Finset.sum_congr rfl
  intro l _
  rw [schurCoeff,Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  have hl : label a=l := (Finset.mem_filter.mp ha).2
  subst l
  rw [show term a = weight w a * alternant x (shifted (rowDegree a)) * alternant y (shifted (colDegree a)) from rfl,
    sort_alternant x (shifted (rowDegree a)),sort_alternant y (shifted (colDegree a))]
  unfold label signedWeight
  ring

theorem schur_expansion {m n : ℕ} (d : ℕ) (w : K) (x : Fin m → K) (y : Fin n → K)
    (hx : alternant x stair ≠ 0) (hy : alternant y stair ≠ 0) :
    productCoeff d w x y = ∑ l ∈ labels m n d, schurCoeff d w l * schur x l.1 * schur y l.2 := by
  apply mul_right_cancel₀ (mul_ne_zero hx hy)
  rw [← mul_assoc,bialternant_identity,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro l _
  unfold schur
  field_simp

end Conjectures.SchurGrid

namespace Conjectures.SchurGrid

lemma map_choose {K L : Type*} [Field K] [Field L] [CharZero K] [CharZero L]
    (f : K →+* L) (x : K) (n : ℕ) : f (Ring.choose x n)=Ring.choose (f x) n := by
  have hp (p : Polynomial ℤ) : f (p.smeval x)=p.smeval (f x) := by
    rw [←Polynomial.aeval_eq_smeval,←Polynomial.aeval_eq_smeval,Polynomial.aeval_def,Polynomial.aeval_def,
      Polynomial.hom_eval₂]
    congr 1
    exact Subsingleton.elim _ _
  have h := congrArg f (Ring.descPochhammer_eq_factorial_smul_choose x n)
  rw [hp,Ring.descPochhammer_eq_factorial_smul_choose,nsmul_eq_mul,nsmul_eq_mul,map_mul,map_natCast] at h
  exact mul_left_cancel₀ (show (n.factorial:L)≠0 by exact_mod_cast Nat.factorial_ne_zero n) h.symm

lemma map_coefficient {K L : Type*} [Field K] [Field L] [CharZero K] [CharZero L]
    (f : K →+* L) {m n : ℕ} (d : ℕ) (w : K) (l : Label m n) :
    f (schurCoeff d w l)=schurCoeff d (f w) l := by
  classical
  simp only [schurCoeff,signedWeight,sortSign,sgn,weight,cellWeight,map_sum,map_prod,map_mul,map_pow,
    map_choose,map_neg,map_one,map_natCast,map_intCast]

abbrev CoordinateRing (m n : ℕ) := MvPolynomial (Fin m ⊕ Fin n) ℂ
abbrev CoordinateField (m n : ℕ) := FractionRing (CoordinateRing m n)

noncomputable def variableAt {m n : ℕ} (i : Fin m ⊕ Fin n) : CoordinateField m n :=
  algebraMap (CoordinateRing m n) (CoordinateField m n) (MvPolynomial.X i)
noncomputable def xvar (m n : ℕ) (i : Fin m) : CoordinateField m n := variableAt (Sum.inl i)
noncomputable def yvar (m n : ℕ) (i : Fin n) : CoordinateField m n := variableAt (Sum.inr i)

lemma independentVars (m n : ℕ) : Function.Injective (variableAt (m:=m) (n:=n)) :=
  (IsFractionRing.injective (CoordinateRing m n) (CoordinateField m n)).comp MvPolynomial.X_injective

/-- The formal bivariate Schur expansion, valid coefficientwise for every complex exponent.
The Vandermondes of the independent indeterminates are nonzero in the rational function field. -/
theorem formal_expansion (m n d : ℕ) (w : ℂ) :
    let z := algebraMap ℂ (CoordinateField m n) w
    productCoeff d z (xvar m n) (yvar m n) =
      ∑ l ∈ labels m n d, algebraMap ℂ (CoordinateField m n) (schurCoeff d w l) * schur (xvar m n) l.1 * schur (yvar m n) l.2 := by
  dsimp only
  simp_rw [map_coefficient]
  apply schur_expansion
  · exact Matrix.det_vandermonde_ne_zero_iff.mpr ((independentVars m n).comp Sum.inl_injective)
  · exact Matrix.det_vandermonde_ne_zero_iff.mpr ((independentVars m n).comp Sum.inr_injective)

end Conjectures.SchurGrid

theorem OMA.solution : type_of% @OMA.S_mo_418405.main := by
  intro m n d w
  exact ⟨fun _ h => Conjectures.SchurGrid.canonical_labels h, Conjectures.SchurGrid.formal_expansion m n d w⟩
