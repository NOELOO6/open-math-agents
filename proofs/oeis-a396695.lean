import OMAStatements.S_oeis_a396695
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Analysis.PSeries

/-! # Variational bounds for the largest eigenvalue of a real symmetric matrix -/
namespace Conjectures.PrimeLCM
open Finset Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def quad (A : Matrix ι ι ℝ) (v : ι → ℝ) : ℝ := ∑ i, v i * ∑ j,A i j*v j

def squares (v : ι → ℝ) : ℝ := ∑ i,v i^2

def top (A : Matrix ι ι ℝ) : ℝ := sSup (spectrum ℝ A)

theorem top_le_iff [Nonempty ι] (A : Matrix ι ι ℝ) (hs : A.IsHermitian) (b : ℝ) :
    top A ≤ b ↔ ∀ v, quad A v ≤ b*squares v := by
  have hb : BddAbove (spectrum ℝ A) := by rw [hs.spectrum_real_eq_range_eigenvalues];exact (Set.finite_range _).bddAbove
  have he : (spectrum ℝ A).Nonempty := by rw [hs.spectrum_real_eq_range_eigenvalues];exact Set.range_nonempty _
  rw [top,csSup_le_iff hb he,←le_algebraMap_iff_spectrum_le (show IsSelfAdjoint A from hs),Matrix.le_iff,posSemidef_iff_dotProduct_mulVec]
  have hh : (algebraMap ℝ (Matrix ι ι ℝ) b-A).IsHermitian := by
    rw [Matrix.algebraMap_eq_diagonal];exact (isHermitian_diagonal _).sub hs
  rw [and_iff_right hh]
  apply forall_congr';intro v
  have eqn : star v ⬝ᵥ ((algebraMap ℝ (Matrix ι ι ℝ) b - A) *ᵥ v)=b*squares v-quad A v := by
    rw [Matrix.sub_mulVec,dotProduct_sub,Algebra.algebraMap_eq_smul_one,Matrix.smul_mulVec,one_mulVec]
    simp only [star_trivial,
      dotProduct,Pi.smul_apply,smul_eq_mul,squares,quad,Finset.mul_sum,mulVec]
    congr 1
    apply sum_congr rfl;intro i _;ring
  rw [eqn,sub_nonneg]

theorem quad_le_top [Nonempty ι] (A : Matrix ι ι ℝ) (hs : A.IsHermitian) (v : ι → ℝ) :
    quad A v≤top A*squares v := (top_le_iff A hs _).mp le_rfl v

theorem weighted_bound (A : Matrix ι ι ℝ) (hs : ∀ i j,A i j=A j i) (hn : ∀ i j,0≤A i j)
    (u : ι → ℝ) (hu : ∀ i,0<u i) (b : ℝ) (rows : ∀ i,(∑ j,A i j*u j)≤b*u i)
    (v : ι → ℝ) : quad A v ≤ b*squares v := by
  let t (i j : ι) := A i j*u j*(v i^2/u i)
  have pair (i j : ι) : 2*(v i*(A i j*v j)) ≤ t i j+t j i := by
    dsimp [t];rw [←hs i j]
    have e : 0≤A i j*((u j*v i-u i*v j)^2/(u i*u j)) :=
      mul_nonneg (hn ..) (div_nonneg (sq_nonneg _) (mul_pos (hu _) (hu _)).le)
    have alg : A i j*(u j*v i-u i*v j)^2/(u i*u j) =
        A i j*u j*(v i^2/u i)+A i j*u i*(v j^2/u j)-2*(v i*(A i j*v j)) := by
      field_simp [(hu i).ne', (hu j).ne'];ring
    rw [←mul_div_assoc,alg] at e;linarith
  have all : 2*quad A v≤(∑ i,∑ j,t i j)+(∑ j,∑ i,t j i) := by
    conv_rhs => rhs;rw [sum_comm]
    simp only [quad,Finset.mul_sum,←sum_add_distrib]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => pair i j
  have one : (∑ i,∑ j,t i j)≤b*squares v := by
    rw [squares,Finset.mul_sum];apply sum_le_sum;intro i _
    simp only [t,←sum_mul]
    calc
      _ ≤ (b*u i)*(v i^2/u i) := mul_le_mul_of_nonneg_right (rows i) (div_nonneg (sq_nonneg _) (hu _).le)
      _ = _ := by field_simp [(hu i).ne']
  linarith
end
end Conjectures.PrimeLCM

/-! # The diagonal and rank-one pieces of the prime lcm kernel -/
namespace Conjectures.PrimeLCM
open Finset Matrix Filter
open scoped Topology
noncomputable section

export OMA.S_oeis_a396695 (p W lamMax)

def v (i : ℕ) : ℝ := 1/(p i:ℝ)
def d (i : ℕ) : ℝ := v i-(v i)^2
def u (x : ℝ) (i : ℕ) : ℝ := v i/(x-d i)
def mass (x : ℝ) (i : ℕ) : ℝ := v i*u x i
def kernel (i j : ℕ) : ℝ := 1/(Nat.lcm (p i) (p j):ℝ)
def weight (N i j : ℕ) : ℝ := (N / Nat.lcm (p i) (p j) : ℕ)
def massSum (x : ℝ) (k : ℕ) : ℝ := ∑ j∈range k,mass x j

theorem prime_p (i : ℕ) : (p i).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i

theorem p_pos (i : ℕ) : 0<(p i:ℝ) := by exact_mod_cast (prime_p i).pos

theorem v_pos (i : ℕ) : 0<v i := one_div_pos.mpr (p_pos i)

theorem d_nonneg (i : ℕ) : 0≤d i := by
  have le : v i≤1 := (div_le_one (p_pos i)).mpr (by exact_mod_cast (prime_p i).one_lt.le)
  unfold d;nlinarith [mul_nonneg (v_pos i).le (sub_nonneg.mpr le)]

theorem d_le (i : ℕ) : d i≤1/4 := by unfold d;nlinarith [sq_nonneg (v i-1/2)]

theorem u_pos {x : ℝ} (hx : 1/4<x) (i : ℕ) : 0<u x i := div_pos (v_pos _) (sub_pos.mpr ((d_le i).trans_lt hx))

theorem mass_pos {x : ℝ} (hx : 1/4<x) (i : ℕ) : 0 < mass x i := mul_pos (v_pos _) (u_pos hx _)

theorem mass_formula {x : ℝ} (hx : 1/4<x) (i : ℕ) :
    mass x i=1/(x*(p i:ℝ)^2-(p i:ℝ)+1) := by
  have den := (sub_pos.mpr ((d_le i).trans_lt hx)).ne'
  have pp := (p_pos i).ne'
  have eqn : (x-d i)*(p i:ℝ)^2=x*(p i:ℝ)^2-(p i:ℝ)+1 := by
    unfold d v;field_simp [pp];ring
  rw [←eqn,mass,u,v];field_simp [pp,den]

theorem lcm_pos (i j : ℕ) : 0<Nat.lcm (p i) (p j) := Nat.lcm_pos (prime_p _).pos (prime_p _).pos

theorem kernel_decomp (i j : ℕ) : kernel i j=v i*v j+if i=j then d i else 0 := by
  by_cases eqn : i=j
  · subst j;simp [kernel,v,d];ring
  · have ne : p i≠p j := fun e => eqn ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective e)
    rw [kernel,((Nat.coprime_primes (prime_p _) (prime_p _)).mpr ne).lcm_eq_mul,if_neg eqn]
    simp [v,mul_div_mul_comm,one_div,mul_comm]

theorem weight_nonneg (N i j : ℕ) : 0≤weight N i j := by unfold weight;positivity

theorem weight_symm (N i j : ℕ) : weight N i j=weight N j i := by simp [weight,Nat.lcm_comm]

theorem weight_le (N i j : ℕ) : weight N i j≤(N:ℝ)*kernel i j := by
  have hp : 0<(Nat.lcm (p i) (p j):ℝ) := by exact_mod_cast lcm_pos i j
  rw [kernel,mul_one_div,le_div_iff₀ hp,weight]
  exact_mod_cast Nat.div_mul_le_self N (Nat.lcm (p i) (p j))

theorem weight_ge (N i j : ℕ) : (N:ℝ)*kernel i j-1≤weight N i j := by
  let l := Nat.lcm (p i) (p j)
  have hp : 0<(l:ℝ) := by exact_mod_cast lcm_pos i j
  have hm : N % l<l := Nat.mod_lt N (lcm_pos i j)
  have he := Nat.div_add_mod' N l
  have upper : N ≤ (N/l+1)*l := by rw [Nat.add_mul,one_mul];omega
  have cast : (N:ℝ) ≤ (((N/l:ℕ):ℝ)+1)*l := by exact_mod_cast upper
  change (N:ℝ)*(1/(l:ℝ))-1≤((N/l:ℕ):ℝ)
  rw [mul_one_div,sub_le_iff_le_add,div_le_iff₀ hp];linarith

theorem kernel_row (x : ℝ) (k i : ℕ) (hi : i<k) :
    (∑ j∈range k,kernel i j*u x j)=v i*massSum x k+d i*u x i := by
  simp only [kernel_decomp,add_mul,ite_mul,zero_mul,mul_assoc,sum_add_distrib,←mul_sum]
  simp [massSum,mass,hi]

theorem balance {x : ℝ} (hx : 1/4<x) (i : ℕ) : v i+d i*u x i=x*u x i := by
  unfold u;field_simp [(sub_pos.mpr ((d_le i).trans_lt hx)).ne'];ring

theorem W_hermitian (N : ℕ) : (W N).IsHermitian := by
  ext i j;exact weight_symm N j i

end
end Conjectures.PrimeLCM

/-! # Upper and lower bounds that respect the moving prime cutoff -/
namespace Conjectures.PrimeLCM
open Finset Matrix Filter
open scoped Topology
noncomputable section

def sqPrefix (x : ℝ) (k : ℕ) : ℝ := ∑ i∈range k,(u x i)^2
def totalU (x : ℝ) (k : ℕ) : ℝ := ∑ i∈range k,u x i

theorem partial_le {x : ℝ} (hx : 1/4<x) (h : HasSum (mass x) 1) (k : ℕ) :
    massSum x k≤1 := by
  rw [←h.tsum_eq]
  exact h.summable.sum_le_tsum _ (fun i _ => (mass_pos hx i).le)

theorem upper {x : ℝ} (hx : 1/4<x) (h : HasSum (mass x) 1) (N : ℕ)
    (hn : 0<N.primeCounting) : lamMax N≤(N:ℝ)*x := by
  letI : Nonempty (Fin N.primeCounting) := ⟨⟨0,hn⟩⟩
  apply (top_le_iff _ (W_hermitian N) _).2
  apply weighted_bound (W N) (fun i j => weight_symm N i j) (fun i j => weight_nonneg N i j)
    (fun i => u x i.val) (fun i => u_pos hx i.val)
  intro i
  change (∑ j : Fin N.primeCounting,weight N i j*u x j)≤_
  rw [Fin.sum_univ_eq_sum_range (fun j => weight N i j*u x j)]
  calc
    _ ≤ ∑ j∈range N.primeCounting,((N:ℝ)*kernel i j)*u x j :=
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (weight_le N i j) (u_pos hx j).le
    _ = (N:ℝ)*(v i*massSum x N.primeCounting+d i*u x i) := by simp_rw [mul_assoc];rw [←mul_sum,kernel_row _ _ _ i.isLt]
    _ ≤ (N:ℝ)*(v i+d i*u x i) := by
      gcongr
      exact (mul_le_mul_of_nonneg_left (partial_le hx h _) (v_pos _).le).trans_eq (mul_one _)
    _ = _ := by rw [balance hx];ring

theorem pad_sum {n k : ℕ} (hk : k≤n) (f : ℕ → ℝ) :
    (∑ i : Fin n,if i.val<k then f i.val else 0)=∑ i∈range k,f i := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i<k then f i else 0),←sum_filter]
  congr 1;ext i;simp only [mem_filter,mem_range];omega

theorem pad_quad {n k : ℕ} (hk : k≤n) (F : ℕ → ℕ → ℝ) (f : ℕ → ℝ) :
    quad (Matrix.of (fun i j : Fin n => F i j)) (fun i => if i.val<k then f i else 0)=
      ∑ i∈range k,f i*∑ j∈range k,F i j*f j := by
  unfold quad;simp only [Matrix.of_apply,mul_ite,mul_zero,ite_mul,zero_mul]
  have e (i : Fin n) := pad_sum hk (fun j => F i j * f j)
  simp_rw [e];exact pad_sum hk (fun i => f i * ∑ j∈range k,F i j*f j)

theorem fixed_lower {x : ℝ} (hx : 1/4<x) (hs : HasSum (mass x) 1) (N k : ℕ)
    (hn : 0<N.primeCounting) (hk : k≤N.primeCounting) :
    (N:ℝ)*(x*massSum x k)*sqPrefix x k-(totalU x k)^2≤lamMax N*sqPrefix x k := by
  letI : Nonempty (Fin N.primeCounting) := ⟨⟨0,hn⟩⟩
  let z (i : Fin N.primeCounting) := if i.val<k then u x i.val else 0
  have hb := quad_le_top (W N) (W_hermitian N) z
  change quad (Matrix.of (fun i j : Fin N.primeCounting => weight N i j)) z≤lamMax N*squares z at hb
  have hz : squares z=sqPrefix x k := by
    unfold squares sqPrefix z;simp only [ite_pow,zero_pow (by decide : 2≠0)];exact pad_sum hk (fun i => (u x i)^2)
  rw [hz,pad_quad hk (weight N) (u x)] at hb
  apply le_trans _ hb
  have row (i : ℕ) (hi : i<k) :
      (N:ℝ)*(x*massSum x k)*u x i-totalU x k ≤ ∑ j∈range k,weight N i j*u x j := by
    have bound := sum_le_sum (s:=range k) fun j _ =>
      mul_le_mul_of_nonneg_right (weight_ge N i j) (u_pos hx j).le
    simp only [sub_mul,one_mul,mul_assoc,sum_sub_distrib,←mul_sum,kernel_row x k i hi] at bound
    have residual := mul_nonneg (mul_nonneg (d_nonneg i) (u_pos hx i).le) (sub_nonneg.mpr (partial_le hx hs k))
    have a : x*massSum x k*u x i≤v i*massSum x k+d i*u x i := by
      rw [mul_right_comm,←balance hx];nlinarith
    change _ ≤ _ at bound
    unfold totalU
    exact (sub_le_sub_right (by simpa [mul_assoc] using mul_le_mul_of_nonneg_left a (Nat.cast_nonneg N : (0:ℝ)≤N)) _).trans bound
  have zbound := sum_le_sum (s:=range k) fun i hi =>
    mul_le_mul_of_nonneg_left (row i (mem_range.mp hi)) (u_pos hx i).le
  apply le_trans (le_of_eq _) zbound
  simp only [mul_sub,sum_sub_distrib,←sum_mul,sqPrefix,pow_two]
  congr 1
  rw [mul_sum];apply sum_congr rfl;intro i _;ring

end
end Conjectures.PrimeLCM

/-! # Convergence of the largest eigenvalue of the rounded incidence matrix -/
namespace Conjectures.PrimeLCM
open Finset Matrix Filter
open scoped Topology
noncomputable section

theorem square_pos {x : ℝ} (hx : 1/4<x) (k : ℕ) (hk : 0<k) : 0<sqPrefix x k := by
  apply sum_pos' (fun i _ => sq_nonneg _)
  exact ⟨0,mem_range.mpr hk,sq_pos_of_pos (u_pos hx _)⟩

theorem lower_div {x : ℝ} (hx : 1/4<x) (hs : HasSum (mass x) 1) (N k : ℕ)
    (hN : 0<N) (hk : 0<k) (hkn : k≤N.primeCounting) :
    x*massSum x k-((totalU x k)^2/sqPrefix x k)/(N:ℝ)≤lamMax N/N := by
  have hh := fixed_lower hx hs N k (lt_of_lt_of_le hk hkn) hkn
  have pn : (0:ℝ)<N := by exact_mod_cast hN
  have pk := square_pos hx k hk
  rw [le_div_iff₀ pn]
  apply (le_of_mul_le_mul_right (a:=sqPrefix x k) ?_ pk)
  field_simp [pk.ne',pn.ne']
  linarith

theorem finite_limit {x : ℝ} (hx : 1/4<x) (hs : HasSum (mass x) 1) :
    Tendsto (fun N : ℕ => lamMax N/(N:ℝ)) atTop (𝓝 x) := by
  have xp : 0<x := by linarith
  have tail : Tendsto (fun k => x*massSum x k) atTop (𝓝 x) := by
    simpa only [mul_one,massSum] using hs.tendsto_sum_nat.const_mul x
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨k,hk,ak⟩ := (eventually_ge_atTop 1 |>.and ((tendsto_order.mp tail).1 _ ha)).exists
    have lim := tendsto_const_div_atTop_nhds_zero_nat ((totalU x k)^2/sqPrefix x k)
    have guess : Tendsto (fun N : ℕ => x*massSum x k-((totalU x k)^2/sqPrefix x k)/(N:ℝ)) atTop (𝓝 (x*massSum x k)) := by
      simpa using (tendsto_const_nhds (x:=x*massSum x k)).sub lim
    filter_upwards [(tendsto_order.mp guess).1 _ ak,Nat.tendsto_primeCounting.eventually_ge_atTop k,eventually_gt_atTop 0] with N hN hn pos
    exact hN.trans_le (lower_div hx hs N k pos hk hn)
  · intro b hb
    filter_upwards [Nat.tendsto_primeCounting.eventually_gt_atTop 0,eventually_gt_atTop 0] with N hn pos
    apply lt_of_le_of_lt _ hb
    rw [div_le_iff₀ (by exact_mod_cast pos : (0:ℝ)<N),mul_comm x]
    exact upper hx hs N hn

theorem submitted : ∀ x : ℝ, 1/4<x →
    HasSum (fun i : ℕ => 1/(x*(p i:ℝ)^2-(p i:ℝ)+1)) 1 →
    Filter.Tendsto (fun N : ℕ => lamMax N/(N:ℝ)) Filter.atTop (nhds x) := by
  intro x hx hs
  apply finite_limit hx
  convert hs using 1
  funext i;exact mass_formula hx i

end
end Conjectures.PrimeLCM

theorem OMA.solution : type_of% @OMA.S_oeis_a396695.main := Conjectures.PrimeLCM.submitted
