import OMAReductions.R_oeis_a353071_R1
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.Nat.Dist
import Mathlib.Data.Nat.Init
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic


namespace LightsGrid
open Finset
abbrev F := ZMod 2
abbrev Row (n : ℕ) := Fin n → F
abbrev Cell (n : ℕ) := Fin n × Fin n
abbrev Board (n : ℕ) := Cell n → F

/-- One-based indexing with zero boundary values. -/
def sample {n : ℕ} (a : Row n) (k : ℕ) : F := ∑ i, if i.val+1=k then a i else 0

@[simp] theorem sample_in {n : ℕ} (a : Row n) (j : Fin n) : sample a (j.val+1)=a j := by
  classical
  simp [sample,Fin.val_inj]

@[simp] theorem sample_zero {n : ℕ} (a : Row n) : sample a 0=0 := by simp [sample]
@[simp] theorem sample_end {n : ℕ} (a : Row n) : sample a (n+1)=0 := by
  apply sum_eq_zero
  intro i _
  rw [if_neg (by have := i.isLt; omega)]

theorem sample_add {n : ℕ} (a b : Row n) (k : ℕ) :
    sample (a+b) k = sample a k + sample b k := by
  simp only [sample,←sum_add_distrib,Pi.add_apply]
  apply sum_congr rfl
  intro i _
  split <;> simp

theorem sample_smul {n : ℕ} (c : F) (a : Row n) (k : ℕ) :
    sample (c • a) k=c*sample a k := by
  simp only [sample,mul_sum,Pi.smul_apply,smul_eq_mul]
  apply sum_congr rfl
  intro i _
  split <;> simp

/-- Horizontal adjacency with zero values outside the row. -/
def path (n : ℕ) : Row n →ₗ[F] Row n where
  toFun v i := sample v i.val+sample v (i.val+2)
  map_add' a b := by ext i; simp [sample_add]; abel
  map_smul' c a := by ext i; simp [sample_smul,mul_add]

def row {n : ℕ} (a : Board n) (k : ℕ) : Row n := fun i => sample (fun j => a (i,j)) k

def toggleMatrix (n : ℕ) : Matrix (Cell n) (Cell n) F :=
  fun x y => if Nat.dist x.1.val y.1.val + Nat.dist x.2.val y.2.val ≤ 1 then 1 else 0

private theorem local_weight {n : ℕ} (i j x y : Fin n) (a : F) :
    (if Nat.dist i.val x.val+Nat.dist j.val y.val ≤ 1 then (1:F) else 0)*a =
      (if x=i ∧ y=j then a else 0) +
      (if x.val+1=i.val ∧ y=j then a else 0) +
      (if x.val+1=i.val+2 ∧ y=j then a else 0) +
      (if x=i ∧ y.val+1=j.val then a else 0) +
      (if x=i ∧ y.val+1=j.val+2 then a else 0) := by
  split_ifs <;> simp only [one_mul,zero_mul,add_zero,zero_add]
    <;> (exfalso; simp only [←Fin.val_inj,Nat.dist] at *; omega)

private theorem sum_xy {n : ℕ} (a : Board n) (p q : Fin n → Prop)
    [DecidablePred p] [DecidablePred q] :
    (∑ xy : Cell n, if p xy.1 ∧ q xy.2 then a xy else 0) =
    ∑ x, if p x then ∑ y, if q y then a (x,y) else 0 else 0 := by
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  by_cases hx : p x <;> simp [hx]

/-- Multiplying by the registered toggle matrix reads the five adjacent cells. -/
theorem toggle_eq {n : ℕ} (a : Board n) (i j : Fin n) :
    (toggleMatrix n).mulVec a (i,j) =
      row a (j.val+1) i + path n (row a (j.val+1)) i + row a j.val i + row a (j.val+2) i := by
  classical
  change (∑ xy : Cell n, (if Nat.dist i.val xy.1.val+Nat.dist j.val xy.2.val ≤ 1
    then (1:F) else 0)*a xy) = _
  simp_rw [local_weight]
  simp only [sum_add_distrib]
  rw [sum_xy a (·=i) (·=j), sum_xy a (fun x => x.val+1=i.val) (·=j),
    sum_xy a (fun x => x.val+1=i.val+2) (·=j),sum_xy a (·=i) (fun y => y.val+1=j.val),
    sum_xy a (·=i) (fun y => y.val+1=j.val+2)]
  simp only [sum_ite_eq',mem_univ,if_true,row,sample_in]
  have erow : row a (j.val+1) = fun x => a (x,j) := by funext x; exact sample_in _ j
  rw [erow]
  change _ = a (i,j) + (sample (fun x => a (x,j)) i.val +
    sample (fun x => a (x,j)) (i.val+2)) + sample (fun y => a (i,y)) j.val +
    sample (fun y => a (i,y)) (j.val+2)
  unfold sample
  abel

/-- A row determines the remaining rows of a null pattern. -/
def chase {n : ℕ} (first : Row n) : ℕ → Row n
  | 0 => 0
  | 1 => first
  | k+2 => (1+path n) (chase first (k+1))+chase first k

theorem two_zero (x : F) : x+x=0 := by exact CharTwo.add_self_eq_zero x

theorem row_recurrence {n : ℕ} (a : Board n) (silent : (toggleMatrix n).mulVec a=0)
    (j : Fin n) : row a (j.val+2) = (1+path n) (row a (j.val+1)) + row a j.val := by
  ext i
  have eqn := congrFun silent (i,j)
  rw [toggle_eq] at eqn
  change _ = (0:F) at eqn
  change _ = (row a (j.val+1) i + path n (row a (j.val+1)) i)+row a j.val i
  generalize (row a (j.val+1) i + path n (row a (j.val+1)) i + row a j.val i) = t at *
  calc
    _ = 0 + row a (j.val+2) i := by simp
    _ = (t+t)+row a (j.val+2) i := by rw [two_zero]
    _ = t := by rw [add_assoc,eqn,add_zero]

theorem chase_silent {n : ℕ} (a : Board n) (h : (toggleMatrix n).mulVec a=0)
    (k : ℕ) (hk : k ≤ n+1) : row a k = chase (row a 1) k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => ext i; simp [row,chase]
    | 1 => rfl
    | j+2 =>
      have hj : j < n := by omega
      rw [row_recurrence a h ⟨j,hj⟩,ih (j+1) (by omega) (by omega),ih j (by omega) (by omega)]
      rfl

def fromFirst {n : ℕ} (v : Row n) : Board n := fun xy => chase v (xy.2.val+1) xy.1

theorem row_fromFirst {n : ℕ} (v : Row n) (terminal : chase v (n+1)=0)
    (k : ℕ) (hk : k ≤ n+1) : row (fromFirst v) k=chase v k := by
  by_cases hz : k=0
  · subst k; ext i; simp [row,chase]
  by_cases he : k=n+1
  · subst k; rw [terminal]; ext i; simp [row]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hz
  have hj : j < n := by omega
  ext i
  exact sample_in _ (⟨j,hj⟩ : Fin n)

theorem fromFirst_silent {n : ℕ} (v : Row n) (terminal : chase v (n+1)=0) :
    (toggleMatrix n).mulVec (fromFirst v)=0 := by
  funext xy
  obtain ⟨i,j⟩ := xy
  rw [toggle_eq,row_fromFirst v terminal _ (by have := j.isLt; omega),
    row_fromFirst v terminal _ (by have := j.isLt; omega),row_fromFirst v terminal _ (by have := j.isLt; omega)]
  change (chase v (j.val+1) i + path n (chase v (j.val+1)) i + chase v j.val i) +
    (chase v (j.val+1) i + path n (chase v (j.val+1)) i + chase v j.val i)=0
  exact two_zero _

/-- First-row chasing bijects silent toggle patterns with rows satisfying the far boundary. -/
def kernelEquiv (n : ℕ) :
    {a : Board n // (toggleMatrix n).mulVec a=0} ≃ {v : Row n // chase v (n+1)=0} where
  toFun a := ⟨row a.1 1, by rw [←chase_silent a.1 a.2 _ (by omega)]; ext i; simp [row]⟩
  invFun v := ⟨fromFirst v.1,fromFirst_silent v.1 v.2⟩
  left_inv a := by
    apply Subtype.ext
    funext xy
    obtain ⟨i,j⟩ := xy
    change chase (row a.1 1) (j.val+1) i = a.1 (i,j)
    rw [←chase_silent a.1 a.2 _ (by have := j.isLt; omega)]
    exact sample_in _ j
  right_inv v := by
    apply Subtype.ext
    exact row_fromFirst v.1 v.2 1 (by omega)

end LightsGrid

namespace LightsCyclic
open Polynomial Finset
open scoped Polynomial
abbrev F := ZMod 2

/-- The characteristic polynomials of the path, in characteristic two. -/
noncomputable def pathPoly : ℕ → F[X]
  | 0 => 1
  | 1 => X
  | k+2 => X*pathPoly (k+1)+pathPoly k

theorem path_monic_degree : ∀ n, (pathPoly n).Monic ∧ (pathPoly n).natDegree=n :=
  Nat.twoStepInduction (by simp [pathPoly]) (by simp [pathPoly]) (fun n a b => by
    rw [pathPoly]
    have dm : (X*pathPoly (n+1)).natDegree=n+2 := by
      rw [natDegree_X_mul b.1.ne_zero,b.2]
    have lt : (pathPoly n).natDegree < (X*pathPoly (n+1)).natDegree := by rw [a.2,dm]; omega
    exact ⟨(monic_X.mul b.1).add_of_left (degree_lt_degree lt),
      (natDegree_add_eq_left_of_natDegree_lt lt).trans dm⟩)

noncomputable def encode (n : ℕ) : (Fin n → F) →ₗ[F] AdjoinRoot (pathPoly n) where
  toFun x := ∑ i : Fin n, x i • AdjoinRoot.mk (pathPoly n) (pathPoly i.val)
  map_add' x y := by simp [add_smul,sum_add_distrib]
  map_smul' c x := by simp [smul_sum,smul_smul]

theorem encode_injective (n : ℕ) : Function.Injective (encode n) := by
  classical
  let B : Matrix (Fin n) (Fin n) F := Matrix.of fun i j => (pathPoly j.val).coeff i.val
  have hB : B.det=1 := Matrix.det_matrixOfPolynomials _ (fun i => (path_monic_degree i.val).2)
    (fun i => (path_monic_degree i.val).1)
  have invert : IsUnit B := (Matrix.isUnit_iff_isUnit_det _).mpr (hB ▸ isUnit_one)
  let red := AdjoinRoot.modByMonicHom (path_monic_degree n).1
  have red_basis (i : Fin n) :
      red (AdjoinRoot.mk (pathPoly n) (pathPoly i.val))=pathPoly i.val := by
    rw [AdjoinRoot.modByMonicHom_mk,modByMonic_eq_self_iff (path_monic_degree n).1]
    apply degree_lt_degree
    simpa only [(path_monic_degree _).2] using i.isLt
  have value (x : Fin n → F) (k : Fin n) : (red (encode n x)).coeff k.val = B.mulVec x k := by
    change (red (∑ i : Fin n, x i • AdjoinRoot.mk (pathPoly n) (pathPoly i.val))).coeff k.val=_
    simp only [map_sum,map_smul,red_basis,finsetSum_coeff,coeff_smul,smul_eq_mul]
    simp [B,Matrix.mulVec,dotProduct,mul_comm]
  intro x y eq
  apply Matrix.mulVec_injective_of_isUnit invert
  funext k
  rw [←value,←value,eq]

noncomputable def encodeEquiv (n : ℕ) : (Fin n → F) ≃ₗ[F] AdjoinRoot (pathPoly n) := by
  letI := (path_monic_degree n).1.finite_adjoinRoot
  have dim : Module.finrank F (Fin n → F) = Module.finrank F (AdjoinRoot (pathPoly n)) := by
    rw [show Module.finrank F (AdjoinRoot (pathPoly n))=(pathPoly n).natDegree from
      finrank_quotient_span_eq_natDegree,(path_monic_degree n).2]
    simp
  exact LinearEquiv.ofBijective (encode n) ⟨encode_injective n,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp (encode_injective n)⟩

/-- Images of the consecutive path polynomials. -/
noncomputable def q (n i : ℕ) := AdjoinRoot.mk (pathPoly n) (pathPoly i)

@[simp] theorem q_boundary (n : ℕ) : q n n=0 := AdjoinRoot.mk_self

theorem q_neighbor (n j : ℕ) : AdjoinRoot.root (pathPoly n)*q n j =
    q n (j+1) + (if j=0 then 0 else q n (j-1)) := by
  cases j with
  | zero => simp [q,pathPoly,AdjoinRoot.mk_X]
  | succ j =>
    simp only [Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
    change AdjoinRoot.root _ * AdjoinRoot.mk _ (pathPoly (j+1)) =
        AdjoinRoot.mk _ (pathPoly (j+2))+AdjoinRoot.mk _ (pathPoly j)
    rw [←AdjoinRoot.mk_X,←map_mul,←map_add]
    apply congrArg (AdjoinRoot.mk (pathPoly n))
    rw [pathPoly,add_assoc,CharTwo.add_self_eq_zero,add_zero]

/-- Horizontal adjacency written as two sums with zero boundary. -/
def horizontal {n : ℕ} (v : Fin n → F) (i : Fin n) : F :=
  (∑ j : Fin n, if j.val+1=i.val then v j else 0) +
  (∑ j : Fin n, if j.val+1=i.val+2 then v j else 0)

theorem next_sum {n : ℕ} (j : Fin n) :
    (∑ i : Fin n, if j.val+1=i.val then q n i.val else 0) = q n (j.val+1) := by
  classical
  by_cases h : j.val+1 < n
  · let t : Fin n := ⟨j.val+1,h⟩
    rw [sum_eq_single t]
    · simp [t]
    · intro i _ hi
      rw [if_neg (fun eq => hi (Fin.ext eq.symm))]
    · simp
  · have e : j.val+1=n := by have := j.isLt; omega
    rw [e,q_boundary]
    apply sum_eq_zero
    intro i _
    rw [if_neg (by have := i.isLt; omega)]

theorem prev_sum {n : ℕ} (j : Fin n) :
    (∑ i : Fin n, if j.val+1=i.val+2 then q n i.val else 0) =
    if j.val=0 then 0 else q n (j.val-1) := by
  classical
  split_ifs with h
  · apply sum_eq_zero
    intro i _
    rw [if_neg (by omega)]
  · let t : Fin n := ⟨j.val-1,by have := j.isLt; omega⟩
    rw [sum_eq_single t]
    · simp [t,show j.val+1=j.val-1+2 by omega]
    · intro i _ hi
      rw [if_neg]; intro eq; apply hi; apply Fin.ext; dsimp [t]; omega
    · simp

theorem encode_horizontal {n : ℕ} (v : Fin n → F) :
    encode n (horizontal v)=AdjoinRoot.root (pathPoly n)*encode n v := by
  classical
  change (∑ i, horizontal v i • q n i.val) = _ * ∑ j, v j • q n j.val
  simp only [horizontal,add_smul,sum_smul,sum_add_distrib]
  rw [Finset.sum_comm (f:=fun i j : Fin n =>
       (if j.val+1=i.val then v j else 0) • q n i.val),
    Finset.sum_comm (f:=fun i j : Fin n =>
       (if j.val+1=i.val+2 then v j else 0) • q n i.val),
    ←sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [mul_smul_comm,q_neighbor,smul_add]
  congr 1
  · rw [←next_sum j,smul_sum]
    apply sum_congr rfl
    intro i _
    split_ifs <;> simp
  · rw [←prev_sum j,smul_sum]
    apply sum_congr rfl
    intro i _
    split_ifs <;> simp

end LightsCyclic

/-! Linear algebra for the square Lights Out nullity formula. -/
namespace LightsOut
open Polynomial
open scoped Polynomial

/-- The nullity of multiplication by g in the polynomial algebra modulo f
is the degree of their greatest common divisor. -/
theorem mul_nullity {K : Type*} [Field K] [DecidableEq K] (f g : K[X]) (hf : f.Monic) :
    Module.finrank K (LinearMap.mulLeft K (AdjoinRoot.mk f g)).ker =
      (GCDMonoid.gcd f g).natDegree := by
  classical
  let I : Ideal K[X] := Ideal.span {f}
  let J : Ideal K[X] := Ideal.span {g}
  let A := AdjoinRoot f
  let h : A →ₗ[K] A := LinearMap.mulLeft K (AdjoinRoot.mk f g)
  let S : Ideal A := J.map (Ideal.Quotient.mk I)
  letI : Module.Finite K A := hf.finite_adjoinRoot
  have spanS : S = Ideal.span {AdjoinRoot.mk f g} := by
    change Ideal.map (Ideal.Quotient.mk I) (Ideal.span {g}) =
      Ideal.span {(Ideal.Quotient.mk I) g}
    rw [Ideal.map_span,Set.image_singleton]
  have ran : LinearMap.range h = S.restrictScalars K := by
    ext x
    change (∃ y, AdjoinRoot.mk f g * y = x) ↔ x ∈ S
    rw [spanS,Ideal.mem_span_singleton]
    exact exists_congr (fun y => eq_comm)
  have supid : I ⊔ J = Ideal.span {GCDMonoid.gcd f g} := by
    rw [_root_.span_gcd]
    exact (Ideal.span_union ({f} : Set K[X]) {g}).symm
  have quot_dim : Module.finrank K (A ⧸ S) = (GCDMonoid.gcd f g).natDegree := by
    let e := DoubleQuot.quotQuotEquivQuotSupₐ K I J
    let e' := Ideal.quotientEquivAlgOfEq K supid
    exact (e.trans e').toLinearEquiv.finrank_eq.trans finrank_quotient_span_eq_natDegree
  have ranks := h.finrank_range_add_finrank_ker
  have quot := (S.restrictScalars K).finrank_quotient_add_finrank
  rw [ran] at ranks
  change Module.finrank K (A ⧸ S) + _ = _ at quot
  change Module.finrank K h.ker = _
  omega

end LightsOut

namespace LightsNullity
open LightsGrid LightsCyclic Polynomial
open scoped Polynomial
abbrev K := ZMod 2

noncomputable def shifted (n : ℕ) : K[X] := (pathPoly n).comp (X+1)

theorem encode_step {n : ℕ} (u : Row n) :
    encode n ((1+path n) u)=(1+AdjoinRoot.root (pathPoly n))*encode n u := by
  change encode n (u+horizontal u)=_
  rw [map_add,encode_horizontal,add_mul,one_mul]

theorem encode_chase {n : ℕ} (v : Row n) : ∀ k,
    encode n (chase v (k+1))=AdjoinRoot.mk (pathPoly n) (shifted k)*encode n v := by
  apply Nat.twoStepInduction
  · simp [shifted,pathPoly,chase]
  · change encode n ((1+path n) v+0)=_
    rw [add_zero,encode_step]
    simp [shifted,pathPoly,AdjoinRoot.mk_X,add_comm]
  · intro k a b
    change encode n ((1+path n) (chase v (k+1+1))+chase v (k+1))=_
    rw [map_add,encode_step,b,a]
    simp only [shifted,pathPoly,add_comp,mul_comp,X_comp,map_add,map_mul,AdjoinRoot.mk_X,map_one]
    ring

noncomputable def multiplier (n : ℕ) := LinearMap.mulLeft K (AdjoinRoot.mk (pathPoly n) (shifted n))

/-- Transfer the original matrix kernel into the polynomial quotient. -/
noncomputable def kernelEquiv (n : ℕ) :
    (toggleMatrix n).toLin'.ker ≃ (multiplier n).ker := by
  let e := LightsGrid.kernelEquiv n
  let a := encodeEquiv n
  have mul (v : Row n) : (multiplier n) (a v)=a (chase v (n+1)) := (encode_chase v n).symm
  let b : {v : Row n // chase v (n+1)=0} ≃ (multiplier n).ker := {
    toFun v := ⟨a v.1, by change (multiplier n) (a v.1)=0; rw [mul,v.2,map_zero]⟩
    invFun x := ⟨a.symm x.1, by
      apply a.injective
      rw [map_zero,←mul,a.apply_symm_apply]
      exact x.2⟩
    left_inv v := Subtype.ext (a.symm_apply_apply _)
    right_inv v := Subtype.ext (a.apply_symm_apply _) }
  exact e.trans b

/-- The nullity of the five-neighbour square grid is a degree of a polynomial gcd. -/
theorem nullity_eq_gcd (n : ℕ) :
    Module.finrank K (toggleMatrix n).toLin'.ker =
    (GCDMonoid.gcd (pathPoly n) (shifted n)).natDegree := by
  letI := (path_monic_degree n).1.finite_adjoinRoot
  have cards := Nat.card_congr (kernelEquiv n)
  rw [Module.natCard_eq_pow_finrank (K:=K) (V:=(toggleMatrix n).toLin'.ker),
    Module.natCard_eq_pow_finrank (K:=K) (V:=(multiplier n).ker)] at cards
  have ranks := Nat.pow_right_injective (show 2 ≤ Nat.card K by simp [K]) cards
  exact ranks.trans (LightsOut.mul_nullity _ _ (path_monic_degree n).1)

end LightsNullity

namespace LightsOut
open Polynomial
open scoped Polynomial

/-- The Fibonacci polynomial evaluated at an arbitrary ring element. -/
def fibEval {R : Type*} [Semiring R] (x : R) : ℕ → R
  | 0 => 0
  | 1 => 1
  | n+2 => x*fibEval x (n+1)+fibEval x n

@[simp] theorem fib_zero {R : Type*} [Semiring R] (x : R) : fibEval x 0=0 := rfl
@[simp] theorem fib_one {R : Type*} [Semiring R] (x : R) : fibEval x 1=1 := rfl
theorem fib_next {R : Type*} [Semiring R] (x : R) (n : ℕ) :
    fibEval x (n+2)=x*fibEval x (n+1)+fibEval x n := rfl

theorem fib_map {R S : Type*} [Semiring R] [Semiring S] (g : R →+* S) (x : R) :
    ∀ n, g (fibEval x n)=fibEval (g x) n :=
  Nat.twoStepInduction (by simp) (by simp) (fun n a b => by simp only [fib_next,map_add,map_mul,a,b])

theorem fib_add {R : Type*} [CommSemiring R] (x : R) (m : ℕ) : ∀ n,
    fibEval x (m+n+1) = fibEval x (m+1)*fibEval x (n+1)+fibEval x m*fibEval x n :=
  Nat.twoStepInduction (by simp) (by
      change fibEval x (m+2) = fibEval x (m+1)*fibEval x 2+fibEval x m*fibEval x 1
      rw [fib_next x m,fib_next x 0]
      simp [mul_comm])
    (fun n a b => by
      change fibEval x ((m+n+1)+2) = _
      rw [fib_next]
      change x*fibEval x (m+(n+1)+1)+fibEval x (m+n+1) = _
      rw [a,b]
      rw [show n+2+1=(n+1)+2 by omega,fib_next x (n+1),fib_next x n]
      ring)

/-- A zero of the sequence gives a projective period. -/
theorem shift_at_zero {R : Type*} [CommSemiring R] (x : R) (m : ℕ)
    (hm : fibEval x m=0) : ∀ n, fibEval x (m+n)=fibEval x (m+1)*fibEval x n := by
  intro n
  cases n with
  | zero => simp [hm]
  | succ n => simpa [hm,Nat.add_assoc] using fib_add x m n

/-- If the first positive zero occurs at m and the next value is a unit,
then all the zeros have indices divisible by m. -/
theorem zero_index {R : Type*} [CommSemiring R]
    (x : R) (m : ℕ) (hm : 0 < m) (zero_m : fibEval x m=0)
    (unit_m : IsUnit (fibEval x (m+1))) (small : ∀ j, 0 < j → j < m → fibEval x j ≠ 0) :
    ∀ n, fibEval x n=0 ↔ m ∣ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases short : n < m
    · by_cases zn : n=0
      · simp [zn]
      · exact iff_of_false (small n (by omega) short) (fun h => (not_le_of_gt short) (Nat.le_of_dvd (by omega) h))
    · have eqn : m+(n-m)=n := by omega
      have shift := shift_at_zero x m zero_m (n-m)
      rw [eqn] at shift
      rw [shift,unit_m.mul_right_eq_zero,ih (n-m) (by omega)]
      constructor
      · intro h; exact eqn ▸ dvd_add dvd_rfl h
      · intro h; exact Nat.dvd_sub h dvd_rfl

end LightsOut

namespace LightsRank
open LightsOut Polynomial
open scoped Polynomial
abbrev K := ZMod 2

theorem consecutive {R : Type*} [CommRing R] (x : R) : ∀ n,
    IsCoprime (fibEval x n) (fibEval x (n+1)) := by
  intro n
  induction n with
  | zero => exact isCoprime_one_right
  | succ n ih =>
    rw [show n+1+1=n+2 by omega,fib_next]
    exact ih.symm.mul_add_right_right x

theorem multiple_zero {R : Type*} [CommSemiring R] (x : R) {m n : ℕ}
    (h : fibEval x m=0) (d : m ∣ n) : fibEval x n=0 := by
  obtain ⟨k,rfl⟩ := d
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm,shift_at_zero x m h,ih,mul_zero]

/-- Testing the maximal proper divisors certifies the first zero and every
subsequent zero, even if the coefficient ring has zero divisors. -/
theorem certify_period {R : Type*} [CommRing R] (x : R) (m : ℕ) (pos : 0 < m)
    (zero : fibEval x m=0)
    (primeTests : ∀ p, p.Prime → p ∣ m → fibEval x (m/p)≠0) :
    ∀ N, fibEval x N=0 ↔ m ∣ N := by
  classical
  let ex : ∃ j, 0 < j ∧ fibEval x j=0 := ⟨m,pos,zero⟩
  let j := Nat.find ex
  have hj : 0 < j ∧ fibEval x j=0 := Nat.find_spec ex
  have unit : IsUnit (fibEval x (j+1)) := by
    have cp := consecutive x j
    rw [hj.2,isCoprime_zero_left] at cp
    exact cp
  have short (i : ℕ) (hi : 0 < i) (lt : i < j) : fibEval x i≠0 := by
    intro e
    have h := Nat.find_min' ex ⟨hi,e⟩
    omega
  have all := zero_index x j hj.1 hj.2 unit short
  have div := (all m).mp zero
  obtain ⟨c,hc⟩ := div
  have c1 : c=1 := by
    by_contra neq
    let p := c.minFac
    have hprime : p.Prime := Nat.minFac_prime neq
    have pc : p ∣ c := Nat.minFac_dvd _
    have pm : p ∣ m := hc ▸ dvd_mul_of_dvd_right pc _
    apply primeTests p hprime pm
    apply (all _).mpr
    rw [hc,Nat.mul_div_assoc j pc]
    exact dvd_mul_right _ _
  have jm : j=m := by simpa [c1] using hc.symm
  simpa [←jm] using all

theorem fib_odd_double {R : Type*} [CommSemiring R] (x : R) (n : ℕ) :
    fibEval x (2*n+1) = fibEval x n ^2 + fibEval x (n+1)^2 := by
  rw [show 2*n+1=n+n+1 by omega,fib_add]
  ring

theorem fib_even_double {R : Type*} [CommSemiring R] (x : R) (two : ∀a:R, a+a=0) (n : ℕ) :
    fibEval x (2*n)=x*fibEval x n^2 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [show 2*(n+1)=(n+1)+n+1 by omega,fib_add, fib_next x n]
    calc
      _ = x*fibEval x (n+1)^2 + (fibEval x n*fibEval x (n+1)+fibEval x n*fibEval x (n+1)) := by ring
      _ = _ := by rw [two,add_zero]

noncomputable def fibP (N : ℕ) : K[X] := fibEval X N
noncomputable def translate (f : K[X]) := f.comp (X+1)
noncomputable def common (N : ℕ) := GCDMonoid.gcd (fibP N) (translate (fibP N))

theorem translate_twice (f : K[X]) : translate (translate f)=f := by
  simp [translate,comp_assoc,add_comp,add_assoc,CharTwo.add_self_eq_zero]

theorem translate_dvd {f g : K[X]} (h : f ∣ g) : translate f ∣ translate g := by
  obtain ⟨a,rfl⟩ := h
  exact ⟨translate a,mul_comp _ _ _⟩

theorem common_invariant (N : ℕ) : translate (common N)=common N := by
  have p : common N ∣ fibP N := gcd_dvd_left _ _
  have q : common N ∣ translate (fibP N) := gcd_dvd_right _ _
  have r := translate_dvd q
  rw [translate_twice] at r
  have d : translate (common N) ∣ common N := dvd_gcd r (translate_dvd p)
  apply eq_of_dvd_of_natDegree_le_of_leadingCoeff d
  · simp only [translate,natDegree_comp,show (X+1 : K[X]).natDegree=1 from natDegree_X_add_C 1,mul_one,le_refl]
  · by_cases z : common N=0
    · simp [z,translate]
    · have tz : translate (common N)≠0 := fun eq => z (by
        have ht := congrArg translate eq
        rw [translate_twice] at ht
        simpa [translate] using ht)
      have only : ∀ y : K, y≠0 → y=1 := by decide
      have one := only
      rw [one _ (leadingCoeff_ne_zero.mpr tz),one _ (leadingCoeff_ne_zero.mpr z)]

end LightsRank

namespace LightsBits
open Polynomial
open scoped Polynomial
abbrev K := ZMod 2
abbrev Bits := List Bool

def bit (b : Bool) : K := if b then 1 else 0
noncomputable def poly : Bits → K[X]
  | [] => 0
  | b::s => C (bit b) + X*poly s

def digit : Bits → ℕ → Bool
  | [],_ => false
  | b::_,0 => b
  | _::s,k+1 => digit s k

theorem digit_out (s : Bits) (k : ℕ) (h : s.length ≤ k) : digit s k=false := by
  induction s generalizing k with
  | nil => rfl
  | cons b s ih =>
    cases k with
    | zero => simp at h
    | succ k => apply ih; simp at h; omega

theorem coeff (s : Bits) (k : ℕ) : (poly s).coeff k=bit (digit s k) := by
  induction s generalizing k with
  | nil => simp [poly,digit,bit]
  | cons a s ih =>
    cases k with
    | zero => simp [poly,digit]
    | succ k => simp [poly,digit,coeff_X_mul,ih]

def same (s t : Bits) : Bool :=
  (List.range (max s.length t.length)).all fun k => digit s k == digit t k

theorem same_iff (s t : Bits) : same s t=true ↔ poly s=poly t := by
  constructor
  · intro h
    ext k
    rw [coeff,coeff]
    by_cases hk : k < max s.length t.length
    · have de := List.all_eq_true.mp h k (List.mem_range.mpr hk)
      exact congrArg bit (beq_iff_eq.mp de)
    · rw [digit_out _ _ (by omega),digit_out _ _ (by omega)]
  · intro eq
    apply List.all_eq_true.mpr
    intro k _
    apply beq_iff_eq.mpr
    have e := congrArg (fun p : K[X] => p.coeff k) eq
    simp only [coeff] at e
    cases h : digit s k <;> cases h' : digit t k <;> simp_all [bit]

def trim : Bits → Bits
  | [] => []
  | b::s => let t:=trim s; if !b && t.isEmpty then [] else b::t

theorem poly_trim (s : Bits) : poly (trim s)=poly s := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    cases b with
    | true => simp [trim,poly,ih]
    | false =>
      cases h : trim s with
      | nil => simp [h,poly] at ih; simp [trim,h,poly,bit,←ih]
      | cons x xs => simp [trim,h,poly,bit,←ih]

def plus : Bits → Bits → Bits
  | [],t => t
  | s,[] => s
  | b::s,c::t => (b.xor c)::plus s t

theorem poly_plus (s t : Bits) : poly (plus s t)=poly s+poly t := by
  induction s generalizing t with
  | nil => simp [plus,poly]
  | cons b s ih =>
    cases t with
    | nil => simp [plus,poly]
    | cons c t =>
      have hb : bit (b.xor c)=bit b+bit c := by cases b <;> cases c <;> decide
      simp only [plus,poly,ih,hb,map_add,mul_add]
      abel

def times : Bits → Bits → Bits
  | [],_ => []
  | b::s,t => plus (if b then t else []) (false::times s t)

theorem poly_times (s t : Bits) : poly (times s t)=poly s*poly t := by
  induction s with
  | nil => simp [times,poly]
  | cons b s ih =>
    cases b <;> simp [times,poly_plus,poly,bit,ih,add_mul,mul_assoc]

/-- Horner reduction. Every xor with g preserves the value in its quotient. -/
def reduce (g : Bits) : Bits → Bits
  | [] => []
  | b::s =>
    let z:=trim (b::reduce g s)
    if (trim g).length ≤ z.length then trim (plus z (trim g)) else z

theorem mk_reduce (g s : Bits) :
    AdjoinRoot.mk (poly g) (poly (reduce g s))=AdjoinRoot.mk (poly g) (poly s) := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    rw [reduce]
    split <;> simp only [poly_trim,poly_plus,map_add,AdjoinRoot.mk_self,add_zero,poly,map_mul,ih]

theorem short_ne {g r : Bits} (gdeg : ℕ) (hd : (poly g).natDegree=gdeg)
    (small : r.length ≤ gdeg) (nz : same r []=false) :
    AdjoinRoot.mk (poly g) (poly r)≠0 := by
  have hn : poly r≠0 := by
    intro e
    have t := (same_iff r []).mpr e
    simp [nz] at t
  intro zero
  have dvd := AdjoinRoot.mk_eq_zero.mp zero
  have lt := natDegree_le_of_dvd dvd hn
  have cz : (poly r).coeff (poly r).natDegree=0 := by
    rw [coeff,digit_out _ _ (by omega)]; rfl
  exact (leadingCoeff_ne_zero.mpr hn) (coeff_natDegree.symm.trans cz)

def degreeCode : Bits → Option ℕ
  | [] => none
  | b::s => match degreeCode s with
    | some k => some (k+1)
    | none => if b then some 0 else none

theorem degree_spec (s : Bits) :
    match degreeCode s with
    | none => ∀ i, digit s i=false
    | some k => digit s k=true ∧ ∀ i, k < i → digit s i=false := by
  induction s with
  | nil => intro _; rfl
  | cons b s ih =>
    cases h : degreeCode s with
    | none =>
      rw [h] at ih
      cases b with
      | false =>
        simp only [degreeCode,h,Bool.false_eq_true,if_false]
        intro i; cases i with | zero => rfl | succ k => exact ih k
      | true =>
        simp only [degreeCode,h,if_true]
        refine ⟨rfl,?_⟩
        intro i hi
        cases i with | zero => omega | succ k => exact ih k
    | some k =>
      rw [h] at ih
      simp only [degreeCode,h]
      refine ⟨ih.1,?_⟩
      intro i hi
      cases i with | zero => omega | succ t => exact ih.2 t (by omega)

theorem poly_eq_zero_of_none {s : Bits} (h : degreeCode s=none) : poly s=0 := by
  have sp := degree_spec s
  rw [h] at sp
  ext i
  simp [coeff,sp,bit]

theorem natDegree_of_some {s : Bits} {k : ℕ} (h : degreeCode s=some k) :
    (poly s).natDegree=k := by
  have sp := degree_spec s
  rw [h] at sp
  have c : (poly s).coeff k ≠ 0 := by simp [coeff,sp.1,bit]
  apply Nat.le_antisymm _ (le_natDegree_of_ne_zero c)
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  simp [coeff,sp.2 i hi,bit]

def subst (s x : Bits) : Bits := s.foldr (fun b rest =>
  plus (if b then [true] else []) (times x rest)) []

theorem poly_subst (s x : Bits) : poly (subst s x)=(poly s).comp (poly x) := by
  induction s with
  | nil => simp [subst,poly]
  | cons b s ih =>
    change poly (plus (if b then [true] else []) (times x (subst s x)))=_
    cases b <;> simp [poly_plus,poly_times,poly,bit,ih,add_comp,mul_comp]

def asNat : Bits → ℕ
  | [] => 0
  | a::s => a.toNat+2*asNat s

def decode : ℕ → ℕ → Bits
  | 0,_ => []
  | n+1,k => decide (k%2=1)::decode n (k/2)

theorem decode_asNat (s : Bits) : decode s.length (asNat s)=s := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    cases b <;> simp [asNat,decode,ih,Nat.add_mul_div_left]

theorem asNat_lt (s : Bits) : asNat s < 2^s.length := by
  induction s with
  | nil => decide
  | cons b s ih =>
    cases b <;> simp only [asNat,List.length_cons,pow_succ,Bool.toNat_false,Bool.toNat_true] <;> omega

theorem digit_get (s : Bits) (i : ℕ) : digit s i = (s[i]?).getD false := by
  induction s generalizing i with
  | nil => simp [digit]
  | cons b s ih => cases i <;> simp [digit,ih]

theorem represent (p : K[X]) (h : p.natDegree < 11) :
    ∃ u : Fin 2048, poly (decode 11 u.val)=p := by
  let v (i : Fin 11) := decide (p.coeff i.val=1)
  let s := List.ofFn v
  have len : s.length=11 := List.length_ofFn
  have small := asNat_lt s
  rw [len] at small
  refine ⟨⟨asNat s,small⟩,?_⟩
  rw [←len,decode_asNat]
  ext k
  rw [coeff]
  by_cases hk : k < 11
  · have digitV : digit s k=v ⟨k,hk⟩ := by
      rw [digit_get]
      change ((List.ofFn v)[k]?).getD false = _
      simp only [List.getElem?_ofFn,dif_pos hk,Option.getD_some]
    rw [digitV]
    have eq : ∀ a : K, a=0 ∨ a=1 := by decide
    rcases eq (p.coeff k) with e | e <;> simp [v,bit,e]
  · rw [digit_out _ _ (by omega), coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < k)]
    rfl

end LightsBits

namespace LightsModFib
open LightsBits LightsRank LightsOut Polynomial
open scoped Polynomial

/-- Fast doubling, with a fixed number of binary digits. Doubling is checked
in the quotient by an arbitrary binary polynomial. -/
def pair (g x : Bits) : ℕ → ℕ → Bits × Bits
  | 0,_ => ([],[true])
  | h+1,n =>
    let (a,b):=pair g x h (n/2)
    let aa:=reduce g (times a a)
    let bb:=reduce g (times b b)
    let mid:=reduce g (plus aa bb)
    if n%2=0 then (reduce g (times x aa),mid) else (mid,reduce g (times x bb))

noncomputable def atRoot (g s : Bits) := AdjoinRoot.mk (poly g) (poly s)

theorem weak_two (g : Bits) (a : AdjoinRoot (poly g)) : a+a=0 := by
  obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective a
  rw [←map_add,CharTwo.add_self_eq_zero,map_zero]

theorem pair_ok (g x : Bits) (h n : ℕ) (size : n < 2^h) :
    atRoot g (pair g x h n).1 = fibEval (atRoot g x) n ∧
    atRoot g (pair g x h n).2 = fibEval (atRoot g x) (n+1) := by
  induction h generalizing n with
  | zero =>
    have z : n=0 := by simpa using size
    subst n
    simp [pair,atRoot,poly,bit]
  | succ h ih =>
    have limit : n/2 < 2^h := by rw [pow_succ] at size; omega
    obtain ⟨a,b⟩ := ih (n/2) limit
    have add (s t : Bits) : atRoot g (reduce g (plus s t)) = atRoot g s+atRoot g t := by
      unfold atRoot; rw [mk_reduce,poly_plus,map_add]
    have mul (s t : Bits) : atRoot g (reduce g (times s t)) = atRoot g s*atRoot g t := by
      unfold atRoot; rw [mk_reduce,poly_times,map_mul]
    by_cases even : n%2=0
    · have e : n=2*(n/2) := by omega
      have e1 : n+1=2*(n/2)+1 := by omega
      simp only [pair,if_pos even,mul,add,a,b]
      constructor
      · conv_rhs => rw [e,fib_even_double _ (weak_two g)]
        ring
      · conv_rhs => rw [e1,fib_odd_double]
        ring
    · have e : n=2*(n/2)+1 := by omega
      have e1 : n+1=2*(n/2+1) := by omega
      simp only [pair,if_neg even,mul,add,a,b]
      constructor
      · conv_rhs => rw [e,fib_odd_double]
        ring
      · conv_rhs => rw [e1,fib_even_double _ (weak_two g)]
        ring

def remFib (g x : Bits) (n : ℕ) := (pair g x 12 n).1

theorem remFib_ok (g x : Bits) (n : ℕ) (bound : n < 4096) :
    atRoot g (remFib g x n)=fibEval (atRoot g x) n :=
  (pair_ok g x 12 n bound).1

def var : Bits := [false,true]
def varShift : Bits := [true,true]

@[simp] theorem poly_var : poly var= X := by simp [var,poly,bit]
@[simp] theorem poly_varShift : poly varShift = X+1 := by simp [varShift,poly,bit,add_comm]

theorem mk_fibP (g : Bits) (n : ℕ) :
    AdjoinRoot.mk (poly g) (fibP n)=fibEval (atRoot g var) n := by
  simpa [fibP,atRoot] using fib_map (AdjoinRoot.mk (poly g)) (X : LightsBits.K[X]) n

theorem translate_fibP (n : ℕ) : LightsRank.translate (fibP n)=fibEval (X+1) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [fibP,LightsRank.translate]
  | one => simp [fibP,LightsRank.translate]
  | more n a b =>
    simp only [fibP,LightsRank.translate,fib_next,add_comp,mul_comp,X_comp] at *
    rw [a,b]

theorem mk_shifted (g : Bits) (n : ℕ) :
    AdjoinRoot.mk (poly g) (LightsRank.translate (fibP n)) = fibEval (atRoot g varShift) n := by
  rw [translate_fibP]
  rw [fib_map (AdjoinRoot.mk (poly g)) (X+1)]
  change _=fibEval (AdjoinRoot.mk _ (poly varShift)) n
  rw [poly_varShift]

end LightsModFib

namespace LightsObstruction
open LightsBits LightsModFib LightsRank LightsOut Polynomial
open scoped Polynomial

abbrev ZeroCheck (g x : Bits) (i : ℕ) : Prop := i < 4096 ∧ same (remFib g x i) []=true

theorem zero_sound {g x : Bits} {i : ℕ} (check : ZeroCheck g x i) :
    fibEval (atRoot g x) i=0 := by
  rw [←remFib_ok _ _ _ check.1]
  unfold atRoot
  rw [(same_iff ..).mp check.2]
  exact map_zero _

abbrev PeriodCheck (g : Bits) (d m : ℕ) : Prop :=
  0 < m ∧ ZeroCheck g var m ∧ ∀ p : Fin (m+1), p.val ∣ m → p.val.Prime →
    let s := remFib g var (m/p.val)
    s.length ≤ d ∧ same s []=false

theorem period_sound {g : Bits} {d m : ℕ} (hd : (poly g).natDegree=d)
    (check : PeriodCheck g d m) (N : ℕ) :
    poly g ∣ fibP N ↔ m ∣ N := by
  rw [←AdjoinRoot.mk_eq_zero,mk_fibP]
  apply certify_period _ m check.1 (zero_sound check.2.1) _ N
  intro p hp pm
  have le := Nat.le_of_dvd check.1 pm
  obtain ⟨small,nz⟩ := check.2.2 ⟨p,by omega⟩ pm hp
  rw [←remFib_ok _ _ _ (lt_of_le_of_lt (Nat.div_le_self ..) check.2.1.1)]
  exact short_ne d hd small nz

abbrev ObstructionCheck (w : Bits) (d m : ℕ) : Prop :=
  d < (degreeCode w).getD 0 ∧ ZeroCheck w var m ∧ ZeroCheck w varShift m

theorem obstruction_sound {w : Bits} {d m N : ℕ} (hn : common N≠0)
    (hd : (common N).natDegree=d) (check : ObstructionCheck w d m) : ¬m ∣ N := by
  intro dvd
  have a : poly w ∣ fibP N := by
    rw [←AdjoinRoot.mk_eq_zero,mk_fibP]
    exact multiple_zero _ (zero_sound check.2.1) dvd
  have b : poly w ∣ LightsRank.translate (fibP N) := by
    rw [←AdjoinRoot.mk_eq_zero,mk_shifted]
    exact multiple_zero _ (zero_sound check.2.2) dvd
  have le := natDegree_le_of_dvd (show poly w ∣ common N from dvd_gcd a b) hn
  have lt := check.1
  cases h : degreeCode w with
  | none => simp [h] at lt
  | some k =>
    have he := natDegree_of_some h
    simp [h] at lt
    omega

end LightsObstruction

namespace LightsTable
open LightsBits LightsModFib LightsObstruction LightsRank Polynomial
open scoped Polynomial

structure Entry where
  dimension : ℕ
  mask : ℕ
  period : ℕ
  reject : ℕ
  doubleWitness : ℕ
deriving DecidableEq, Repr

def rows : List Entry := [
  ⟨2,6,6,0,8⟩,
  ⟨2,7,5,21,0⟩,
  ⟨4,18,30,126,0⟩,
  ⟨4,19,17,261,0⟩,
  ⟨4,20,12,40,0⟩,
  ⟨4,21,5,0,107⟩,
  ⟨6,106,102,1566,0⟩,
  ⟨6,107,10,273,0⟩,
  ⟨6,108,60,216,0⟩,
  ⟨6,109,63,991,0⟩,
  ⟨6,120,12,0,128⟩,
  ⟨6,121,85,367,0⟩,
  ⟨6,126,30,378,0⟩,
  ⟨6,127,63,889,0⟩,
  ⟨8,258,126,2838,0⟩,
  ⟨8,259,315,1801,0⟩,
  ⟨8,260,60,520,0⟩,
  ⟨8,261,17,0,4959⟩,
  ⟨8,272,24,544,0⟩,
  ⟨8,273,10,0,1911⟩,
  ⟨8,278,510,1890,0⟩,
  ⟨8,279,255,1893,0⟩,
  ⟨8,360,60,1560,0⟩,
  ⟨8,361,255,1567,0⟩,
  ⟨8,366,126,2242,0⟩,
  ⟨8,367,85,5441,0⟩,
  ⟨8,378,30,1638,0⟩,
  ⟨8,379,257,89141,0⟩,
  ⟨8,380,204,760,0⟩,
  ⟨8,381,315,1651,0⟩,
  ⟨10,1546,630,4662,0⟩,
  ⟨10,1547,341,57159,0⟩,
  ⟨10,1548,252,3096,0⟩,
  ⟨10,1549,170,4643,0⟩,
  ⟨10,1560,60,4680,0⟩,
  ⟨10,1561,33,57767,0⟩,
  ⟨10,1566,102,27586,0⟩,
  ⟨10,1567,255,4701,0⟩,
  ⟨10,1632,24,3264,0⟩,
  ⟨10,1633,1285,4903,0⟩,
  ⟨10,1638,30,0,4680⟩,
  ⟨10,1639,1071,14737,0⟩,
  ⟨10,1650,510,4958,0⟩,
  ⟨10,1651,315,14605,0⟩,
  ⟨10,1652,1020,3304,0⟩,
  ⟨10,1653,31,64381,0⟩,
  ⟨10,1800,204,31128,0⟩,
  ⟨10,1801,315,12627,0⟩,
  ⟨10,1806,630,5418,0⟩,
  ⟨10,1807,205,5421,0⟩,
  ⟨10,1818,1542,510142,0⟩,
  ⟨10,1819,85,5441,0⟩,
  ⟨10,1820,60,3640,0⟩,
  ⟨10,1821,1023,63689,0⟩,
  ⟨10,1890,510,5166,0⟩,
  ⟨10,1891,1025,5161,0⟩,
  ⟨10,1892,252,3784,0⟩,
  ⟨10,1893,255,5179,0⟩,
  ⟨10,1904,120,3808,0⟩,
  ⟨10,1905,1071,12827,0⟩,
  ⟨10,1910,510,5186,0⟩,
  ⟨10,1911,20,5189,0⟩]

/-- The only periods that survive at each dimension. -/
def allowed (d m : ℕ) : Bool :=
  [(2,6),(4,5),(6,12),(8,10),(8,17),(10,30)].contains (d,m)

def smallDimension (d : ℕ) : Bool := [2,4,6,8,10].contains d

def covered (u : ℕ) : Bool :=
  let s:=decode 11 u
  let d:=(degreeCode s).getD 0
  if smallDimension d && same (subst s varShift) s then
    rows.any (fun e => e.dimension==d && e.mask==u)
  else true

abbrev Valid (e : Entry) : Prop :=
  PeriodCheck (decode 11 e.mask) e.dimension e.period ∧
  (if e.reject=0 then
    allowed e.dimension e.period=true ∧ ObstructionCheck (decode 20 e.doubleWitness) e.dimension (2*e.period)
   else ObstructionCheck (decode 20 e.reject) e.dimension e.period)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cover_verified : (List.range 2048).all covered=true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem interaction_verified : ObstructionCheck (decode 20 4643) 8 170 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem all_verified : rows.all (fun e => decide (Valid e))=true := by decide +kernel

theorem classify (N d : ℕ) (deg : (common N).natDegree=d) (small : smallDimension d=true) :
    ∃ m, allowed d m=true ∧ m ∣ N ∧ ¬(2*m) ∣ N := by
  have ds : d=2 ∨ d=4 ∨ d=6 ∨ d=8 ∨ d=10 := by simpa [smallDimension] using small
  have nonzero : common N≠0 := by intro z; rw [z] at deg; simp at deg; omega
  obtain ⟨u,repr⟩ := represent (common N) (by omega)
  let s:=decode 11 u.val
  change poly s=common N at repr
  have sdeg : (poly s).natDegree=d := repr ▸ deg
  have top : (degreeCode s).getD 0=d := by
    cases eq : degreeCode s with
    | none => exact (nonzero (repr.symm.trans (poly_eq_zero_of_none eq))).elim
    | some k => simpa [eq] using (natDegree_of_some eq).symm.trans sdeg
  have fixed : same (subst s varShift) s=true := by
    apply (same_iff ..).mpr
    rw [poly_subst,poly_varShift,repr]
    exact common_invariant N
  have cov := List.all_eq_true.mp cover_verified u.val (List.mem_range.mpr u.isLt)
  change (if smallDimension ((degreeCode s).getD 0) && same (subst s varShift) s then _ else true)=true at cov
  rw [top,small,fixed] at cov
  obtain ⟨e,em,match_e⟩ := List.any_eq_true.mp cov
  obtain ⟨ed,eu⟩ : e.dimension=d ∧ e.mask=u.val := by simpa using match_e
  have val := of_decide_eq_true (List.all_eq_true.mp all_verified e em)
  obtain ⟨period,more⟩ := val
  have pdeg : (poly (decode 11 e.mask)).natDegree=e.dimension := by rw [eu,ed]; exact sdeg
  have div : e.period ∣ N := (period_sound pdeg period N).mp (by
    rw [eu]; change poly s ∣ _; rw [repr]; exact gcd_dvd_left _ _)
  rw [ed] at more
  by_cases skip : e.reject=0
  · rw [if_pos skip] at more
    exact ⟨e.period,more.1,div,obstruction_sound nonzero deg more.2⟩
  · rw [if_neg skip] at more
    exact (obstruction_sound nonzero deg more div).elim

theorem no_intersection (N : ℕ) (h : (common N).natDegree=8) : ¬170 ∣ N := by
  apply obstruction_sound _ h interaction_verified
  intro z; simp [z] at h

theorem size_factor {N m : ℕ} (hd : m ∣ N) (even : ¬(2*m) ∣ N) :
    ∃ k, Odd k ∧ N=m*k := by
  obtain ⟨k,hk⟩ := hd
  refine ⟨k,?_,hk⟩
  rcases Nat.even_or_odd k with ⟨t,ht⟩ | h
  · exact (even ⟨t,by rw [hk,ht]; ring⟩).elim
  · exact h

theorem five_cases (N : ℕ) :
  ((common N).natDegree=2 → ∃ k, Odd k ∧ N=6*k) ∧
  ((common N).natDegree=4 → ∃ k, Odd k ∧ N=5*k) ∧
  ((common N).natDegree=6 → ∃ k, Odd k ∧ N=12*k) ∧
  ((common N).natDegree=8 → (∃ k, Odd k ∧ N=10*k ∧ ¬17 ∣ N) ∨
    (∃ k, Odd k ∧ N=17*k ∧ ¬10 ∣ N)) ∧
  ((common N).natDegree=10 → ∃ k, Odd k ∧ N=30*k) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro h
    obtain ⟨m,fit,hd,ne⟩ := classify N 2 h (by decide)
    have eq : m=6 := by simpa [allowed] using fit
    subst m; exact size_factor hd ne
  · intro h
    obtain ⟨m,fit,hd,ne⟩ := classify N 4 h (by decide)
    have eq : m=5 := by simpa [allowed] using fit
    subst m; exact size_factor hd ne
  · intro h
    obtain ⟨m,fit,hd,ne⟩ := classify N 6 h (by decide)
    have eq : m=12 := by simpa [allowed] using fit
    subst m; exact size_factor hd ne
  · intro h
    obtain ⟨m,fit,hd,ne⟩ := classify N 8 h (by decide)
    have eq : m=10 ∨ m=17 := by simpa [allowed] using fit
    have no_both (a : 10 ∣ N) (b : 17 ∣ N) : False :=
      no_intersection N h (by simpa only [show Nat.lcm 10 17 = 170 by decide] using Nat.lcm_dvd a b)
    obtain ⟨k,hk,hN⟩ := size_factor hd ne
    rcases eq with rfl | rfl
    · exact Or.inl ⟨k,hk,hN,no_both hd⟩
    · exact Or.inr ⟨k,hk,hN,fun a => no_both a hd⟩
  · intro h
    obtain ⟨m,fit,hd,ne⟩ := classify N 10 h (by decide)
    have eq : m=30 := by simpa [allowed] using fit
    subst m; exact size_factor hd ne

end LightsTable

namespace LightsSizes
open LightsCyclic LightsRank LightsOut Polynomial
open scoped Polynomial

theorem path_eq_fib : ∀ n, pathPoly n=fibP (n+1) :=
  Nat.twoStepInduction (by simp [pathPoly,fibP]) (by simp [pathPoly,fibP,fibEval])
    (fun n a b => by
      rw [pathPoly,b,a]
      rfl)

theorem small_nullities (n : ℕ) :
  (Module.finrank (ZMod 2) (LightsGrid.toggleMatrix n).toLin'.ker = 2 → ∃ k, Odd k ∧ n+1=6*k) ∧
  (Module.finrank (ZMod 2) (LightsGrid.toggleMatrix n).toLin'.ker = 4 → ∃ k, Odd k ∧ n+1=5*k) ∧
  (Module.finrank (ZMod 2) (LightsGrid.toggleMatrix n).toLin'.ker = 6 → ∃ k, Odd k ∧ n+1=12*k) ∧
  (Module.finrank (ZMod 2) (LightsGrid.toggleMatrix n).toLin'.ker = 8 → (∃ k, Odd k ∧ n+1=10*k ∧ ¬17 ∣ n+1) ∨
    (∃ k, Odd k ∧ n+1=17*k ∧ ¬10 ∣ n+1)) ∧
  (Module.finrank (ZMod 2) (LightsGrid.toggleMatrix n).toLin'.ker = 10 → ∃ k, Odd k ∧ n+1=30*k) := by
  have eq : Module.finrank (ZMod 2) (LightsGrid.toggleMatrix n).toLin'.ker =
      (common (n+1)).natDegree := by
    rw [LightsNullity.nullity_eq_gcd]
    simp only [LightsNullity.shifted,path_eq_fib,common,LightsRank.translate]
  rw [eq]
  exact LightsTable.five_cases (n+1)

end LightsSizes

theorem OMA.solution : OMA.R_oeis_a353071_R1.H1 := by
  intro n _
  exact LightsSizes.small_nullities n
