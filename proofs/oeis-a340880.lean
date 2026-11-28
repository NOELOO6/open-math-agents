import OMAStatements.S_oeis_a340880
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.Tactic.LinearCombination

/-! # The two polynomial arrays of Peter Bala

The spacing d of the powers gives A340880 for d=1 and A340882 for d=2.
All identities before the finite-state argument hold over every commutative ring.
-/

namespace Conjectures.Bala
open Finset
variable {K : Type*} [CommRing K]

def height (d n : ℕ) := ∑ i ∈ range n, (d*i+1)

theorem height_succ (d n : ℕ) : height d (n+1)=height d n+(d*n+1) := sum_range_succ ..

theorem height_one (n : ℕ) : height 1 n = n*(n+1)/2 := by
  have h (m : ℕ) : 2*height 1 m=m*(m+1) := by
    induction m with
    | zero => simp [height]
    | succ m ih => rw [height_succ,Nat.mul_add,ih];ring
  rw [← h n, Nat.mul_div_cancel_left _ (by decide : 0<2)]

theorem height_two (n : ℕ) : height 2 n=n^2 := by
  induction n with
  | zero => simp [height]
  | succ n ih => rw [height_succ,ih];ring

def row (d : ℕ) (x : K) : ℕ → K
  | 0 => 0
  | n+1 => x^(height d n)+(x^(d*n)-1)*row d x n

def finiteRow (d : ℕ) (x : K) (n : ℕ) : K :=
  ∑ k ∈ range n, x^(height d k)*∏ j ∈ Ico (k+1) n, (x^(d*j)-1)

theorem finite_eq_row (d : ℕ) (x : K) (n : ℕ) : finiteRow d x n = row d x n := by
  induction n with
  | zero => simp [finiteRow,row]
  | succ n ih =>
    rw [finiteRow,sum_range_succ,Finset.Ico_self,prod_empty,mul_one,row,← ih,finiteRow,mul_sum,add_comm]
    congr 1
    apply sum_congr rfl
    intro k hk
    rw [prod_Ico_succ_top (mem_range.mp hk)]
    ring

theorem cast_row (d n : ℕ) (x : ℤ) (N : ℕ) :
    ((row d x n : ℤ) : ZMod N)=row d (x:ZMod N) n := by
  induction n with
  | zero => simp [row]
  | succ n ih => simp [row,ih]

private def state (d : ℕ) (x : K) (n : ℕ) : K × K × K :=
  (x^(d*n),x^(height d n),row d x n)

private def step (d : ℕ) (x : K) (s : K × K × K) : K × K × K :=
  (s.1*x^d,s.2.1*(s.1*x),s.2.1+(s.1-1)*s.2.2)

private theorem state_succ (d : ℕ) (x : K) (n : ℕ) :
    state d x (n+1)=step d x (state d x n) := by
  simp [state,step,row,height_succ,Nat.mul_succ,pow_add,pow_succ]

/-- There are only finitely many triples in a finite residue ring. Equal
triples produce the same future row values. -/
theorem eventually_periodic (d : ℕ) (q : ℤ) (N : ℕ) (hN : 0<N) :
    ∃ B P : ℕ, 0<P ∧ ∀ n≥B, row d (1+q) (n+P) ≡ row d (1+q) n [ZMOD (N:ℤ)] := by
  let : NeZero N := ⟨hN.ne'⟩
  let x : ZMod N := ((1+q:ℤ):ZMod N)
  obtain ⟨i,j,hne,he⟩ := Finite.exists_ne_map_eq_of_infinite (state d x)
  have extend {i j : ℕ} (he : state d x i=state d x j) (a : ℕ) :
      state d x (i+a)=state d x (j+a) := by
    induction a with
    | zero => simpa using he
    | succ a ih => rw [← Nat.add_assoc,← Nat.add_assoc,state_succ,state_succ,ih]
  have from_pair {i j : ℕ} (hij : i<j) (he : state d x i=state d x j) :
      ∃ B P : ℕ, 0<P ∧ ∀ n≥B, row d (1+q) (n+P) ≡ row d (1+q) n [ZMOD (N:ℤ)] := by
    refine ⟨i,j-i,by omega,?_⟩
    intro n hn
    have ht := congrArg (fun s : ZMod N × ZMod N × ZMod N => s.2.2) (extend he (n-i))
    simp only [state] at ht
    rw [show i+(n-i)=n by omega,show j+(n-i)=n+(j-i) by omega] at ht
    apply (ZMod.intCast_eq_intCast_iff ..).mp
    simpa only [cast_row] using ht.symm
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact from_pair hij he
  · exact from_pair hji he.symm

end Conjectures.Bala

/-! # Formal series behind Bala's two polynomial tables

In the q-adic topology the kth term of the series vanishes to order at
least k. Shifting the sum once recovers the row recursion without division.
The first array uses spacing one, the second spacing two.
-/

namespace Conjectures.Bala
open Finset PowerSeries Filter
open scoped PowerSeries PowerSeries.WithPiTopology Topology
noncomputable section

def base : ℤ⟦X⟧ := 1+X

def factors (d k : ℕ) : ℤ⟦X⟧ := ∏ i ∈ range k, (1-base^(d*i+1))
def term (d m k : ℕ) := base^(m*k)*factors d k
def T (d m : ℕ) : ℤ⟦X⟧ := ∑' k : ℕ,term d m k

theorem order_factors (d k : ℕ) : (k:ℕ∞)≤(factors d k).order := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : (1:ℕ∞)≤(1-base^(d*k+1)).order :=
      one_le_order_iff_constCoeff_eq_zero.mpr (by simp [base])
    rw [show factors d (k+1)=factors d k*(1-base^(d*k+1)) from prod_range_succ ..]
    exact (add_le_add ih h).trans (le_order_mul ..)

theorem sum_terms (d m : ℕ) : Summable (term d m) := by
  apply WithPiTopology.summable_of_tendsto_order_atTop_nhds_top
  apply ENat.tendsto_nhds_top_iff_natCast_lt.mpr
  intro k
  filter_upwards [eventually_gt_atTop k] with l hl
  apply lt_of_lt_of_le (show (k:ℕ∞)<l by exact_mod_cast hl)
  exact ((order_factors d l).trans (le_add_self)).trans (le_order_mul ..)

private theorem term_step (d m k : ℕ) :
    term d m (k+1)=base^m*term d m k-base^(m+1)*term d (m+d) k := by
  simp only [term,show factors d (k+1)=factors d k*(1-base^(d*k+1)) from prod_range_succ ..,
    Nat.mul_succ,Nat.add_mul,pow_add,pow_one]
  ring

/-- A single shift of the summation index yields the identity for either spacing. -/
theorem series_step (d m : ℕ) :
    base^(m+1)*T d (m+d) = 1+(base^m-1)*T d m := by
  have ht := (sum_terms d m).tsum_eq_zero_add
  have hs : (∑' k,term d m (k+1))=base^m*T d m-base^(m+1)*T d (m+d) := by
    simp_rw [term_step d m]
    rw [((sum_terms d m).mul_left _).tsum_sub ((sum_terms d (m+d)).mul_left _),
      (sum_terms d m).tsum_mul_left,(sum_terms d (m+d)).tsum_mul_left]
    rfl
  have ht' : T d m = 1+(base^m*T d m-base^(m+1)*T d (m+d)) := by
    rw [hs] at ht
    simpa only [T,term,factors,mul_zero,pow_zero,range_zero,prod_empty,mul_one] using ht
  linear_combination ht'

/-- For n≥1 the normalized formal series is exactly the finite polynomial
specified by the coefficient table and the author's product formula. -/
theorem normalized (d : ℕ) {n : ℕ} (hn : 0<n) :
    base^(height d n)*T d (d*n) = finiteRow d base n := by
  rw [finite_eq_row]
  induction n with
  | zero => omega
  | succ n ih =>
    rcases n with _ | n
    · simpa [height,row] using series_step d 0
    · rw [row,height_succ,pow_add,mul_assoc,show d*(n+1+1)=d*(n+1)+d by ring,series_step]
      have ht := ih (by omega)
      linear_combination (base^(d*(n+1))-1)*ht

end
end Conjectures.Bala

/-! # Eventual periodicity of the A340880 row polynomials

We use the finite formula in Peter Bala's entry, also used by its Maple
program. The normalized series in the comments gives the same row.
The exponent in the title instead puts the triangular number on k.
-/

namespace A340880
open Finset
open Conjectures.Bala
noncomputable section
open scoped PowerSeries PowerSeries.WithPiTopology Topology

def R (q : ℤ) (n : ℕ) : ℤ :=
  ∑ k ∈ range n, (1+q)^(k*(k+1)/2)*∏ j ∈ Ico (k+1) n, ((1+q)^j-1)

theorem finite_formula (q : ℤ) (n : ℕ) : R q n=row 1 (1+q) n := by
  rw [← finite_eq_row]
  simp [R,finiteRow,height_one]

theorem conjecture (q N : ℤ) (hN : N≠0) :
    ∃ B P : ℕ, 0<B ∧ 0<P ∧ ∀ n≥B, R q (n+P) ≡ R q n [ZMOD N] := by
  obtain ⟨B,P,hP,h⟩ := eventually_periodic 1 q N.natAbs (Int.natAbs_pos.mpr hN)
  refine ⟨max 1 B,P,by omega,hP,?_⟩
  intro n hn
  rw [finite_formula,finite_formula,← Int.modEq_natAbs]
  exact h n (by omega)

/-- Coefficientwise identity with the formal power series from the comments. -/
theorem series_formula {n : ℕ} (hn : 0<n) :
    base^(n*(n+1)/2)*T 1 n =
      ∑ k ∈ range n, base^(k*(k+1)/2)*∏ j ∈ Ico (k+1) n,(base^j-1) := by
  simpa [finiteRow,height_one] using normalized 1 hn

/-- The series printed in the title has linear coefficient −1 already in
row one, whereas the listed first row is the constant polynomial 1. -/
theorem title_first_row :
    PowerSeries.coeff 1 (∑' k : ℕ, base^(k+k*(k+1)/2)*factors 1 k) = -1 := by
  let u (k : ℕ) := base^(k+k*(k+1)/2)*factors 1 k
  have ho (k : ℕ) : (k:ℕ∞) ≤ (u k).order :=
    ((order_factors 1 k).trans le_add_self).trans (PowerSeries.le_order_mul ..)
  have hu : Summable u := by
    apply PowerSeries.WithPiTopology.summable_of_tendsto_order_atTop_nhds_top
    apply ENat.tendsto_nhds_top_iff_natCast_lt.mpr
    intro k
    filter_upwards [Filter.eventually_gt_atTop k] with l hl
    exact lt_of_lt_of_le (show (k:ℕ∞)<l by exact_mod_cast hl) (ho l)
  change PowerSeries.coeff 1 (∑' k, u k) = -1
  rw [← (((PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff ℤ).mp hu.hasSum) 1).tsum_eq]
  rw [tsum_eq_single 1]
  · have h : u 1 = -(base^2*PowerSeries.X) := by
      simp [u,factors,base]
    rw [h,map_neg,PowerSeries.coeff_succ_mul_X]
    simp [base]
  · intro k hk
    rcases k with _ | k
    · simp [u,factors]
    · apply PowerSeries.coeff_of_lt_order
      exact lt_of_lt_of_le (by exact_mod_cast (show 1<k+1 by omega)) (ho (k+1))

end
end A340880

theorem OMA.solution : type_of% @OMA.S_oeis_a340880.main :=
  A340880.conjecture
