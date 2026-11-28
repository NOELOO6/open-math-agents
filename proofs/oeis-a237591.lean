import OMAStatements.S_oeis_a237591
import Mathlib.Data.Nat.Find
import Mathlib.Data.Finset.Image
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.Divisors

/-! # Consecutive partitions and staircase lengths

A partition into k consecutive positive parts is specified uniquely
by its smallest part. Its sum is k times that part plus 0+...+(k-1).
The length of the kth staircase segment is the difference between two
successive cumulative counts.
-/

namespace Conjectures.DivisorStaircase
open Finset

def tri (k : ℕ) := k*(k+1)/2
def base (k : ℕ) := k*(k-1)/2

theorem base_sum (k : ℕ) : base k=∑ i∈range k, i := (sum_range_id k).symm

theorem base_succ (k : ℕ) : base (k+1)=base k+k := by rw [base_sum,sum_range_succ,←base_sum]
theorem base_next (k : ℕ) : base (k+1)=tri k := by simp [base,tri,Nat.mul_comm]
theorem tri_succ (k : ℕ) : tri (k+1)=tri k+(k+1) := by rw [←base_next,base_succ,base_next]
theorem twice_tri (k : ℕ) : 2*tri k=k*(k+1) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [tri_succ,Nat.mul_add,ih]; ring
theorem tri_mono : Monotone tri := monotone_nat_of_le_succ fun k => by rw [tri_succ]; omega
theorem le_tri (k : ℕ) : k≤tri k := by cases k with | zero => decide | succ k => rw [tri_succ]; omega
theorem tri_add (k p : ℕ) : tri (k+p)=base k+k*(p+1)+tri p := by
  induction p with
  | zero => simp [tri,←base_succ,base_next]
  | succ p ih => rw [show k+(p+1)=k+p+1 by omega,tri_succ,ih,tri_succ p]; ring

def levels (n k : ℕ) := (n-base k)/k
def run (n k : ℕ) := levels n k-levels n (k+1)
def rank (n : ℕ) := Nat.findGreatest (fun k => tri k≤n) n

theorem rank_le (n : ℕ) : tri (rank n)≤n :=
  Nat.findGreatest_spec (P:=fun k => tri k≤n) (m:=0) (Nat.zero_le n) (Nat.zero_le n)

theorem le_rank {n k : ℕ} : k≤rank n ↔ tri k≤n :=
  ⟨fun h => (tri_mono h).trans (rank_le n),fun h => Nat.le_findGreatest ((le_tri k).trans h) h⟩

theorem rank_lt (n : ℕ) : n<tri (rank n+1) := by
  by_contra! h
  have := le_rank.mpr h
  omega

def starts (n k : ℕ) := (Icc 1 n).filter fun a => (List.range' a k).sum≤n

theorem part_sum (k a : ℕ) : (List.range' a k).sum=k*a+base k := by simp [List.sum_range',base]

theorem level_ge {n k a : ℕ} (hk : 0<k) (ha : 0<a) :
    a≤levels n k ↔ k*a+base k≤n := by
  rw [levels,Nat.le_div_iff_mul_le hk,Nat.mul_comm a k]
  have hp := Nat.mul_pos hk ha
  omega

theorem starts_eq (n k : ℕ) (hk : 0<k) : starts n k=Icc 1 (levels n k) := by
  ext a
  simp only [starts,mem_filter,mem_Icc,part_sum]
  by_cases ha : 1≤a
  · have h := level_ge (n:=n) hk ha
    have hh : a≤k*a := Nat.le_mul_of_pos_left _ hk
    omega
  · tauto

theorem count_starts (n k : ℕ) (hk : 0<k) : (starts n k).card=levels n k := by
  rw [starts_eq n k hk,Nat.card_Icc]
  omega

def consecutivePartitions (n k : ℕ) := (starts n k).image fun a => List.range' a k

theorem count_partitions (n k : ℕ) (hk : 0<k) : (consecutivePartitions n k).card=levels n k := by
  rw [consecutivePartitions,card_image_of_injective, count_starts n k hk]
  intro a b eq
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  simpa only [List.range'_succ,List.cons.injEq] using (show a=b from (List.cons.inj eq).1)

theorem levels_bounds {n k : ℕ} (hk : 0<k) (hb : base k≤n) :
    k*levels n k+base k≤n ∧ n<k*(levels n k+1)+base k := by
  have h := Nat.div_mul_le_self (n-base k) k
  unfold levels at *
  rw [Nat.mul_comm ((n-base k)/k) k] at h
  have hh := Nat.lt_mul_div_succ (n-base k) hk
  omega

theorem levels_eq {n k a : ℕ} (hk : 0<k) (lo : k*a+base k≤n)
    (hi : n<k*(a+1)+base k) : levels n k=a := by
  have ⟨h₁,h₂⟩ := levels_bounds hk (by omega : base k≤n)
  by_contra! hh
  obtain h|h := lt_or_gt_of_ne hh
  · have e := Nat.mul_le_mul_left k (show levels n k+1≤a by omega); omega
  · have e := Nat.mul_le_mul_left k (show a+1≤levels n k by omega); omega

theorem positive_run {n k : ℕ} (hk : 0<k) (hr : tri k≤n) : levels n (k+1)<levels n k := by
  have hb : base k≤n := by rw [←base_next,base_succ] at hr; omega
  have a := (levels_bounds hk hb).2
  have b := (levels_bounds (Nat.zero_lt_succ k) (base_next k ▸ hr)).1
  by_contra! h
  have e := Nat.mul_le_mul_left k h
  change (k+1)*levels n (k+1)+base (k+1)≤n at b
  rw [base_succ,Nat.add_mul,Nat.one_mul] at b
  rw [Nat.mul_add,Nat.mul_one] at a
  omega

theorem short_runs {n k : ℕ} (hk : 0<k) (hr : tri k≤n) (hn : n≤k*(k+1)) :
    run n k=1 ∨ run n k=2 := by
  have hp := positive_run hk hr
  have hb : base k≤n := by rw [←base_next,base_succ] at hr; omega
  have a := (levels_bounds hk hb).1
  have bs : base (k+1)≤n := (base_next k).le.trans hr
  have ⟨b,c⟩ := levels_bounds (Nat.zero_lt_succ k) bs
  change (k+1)*levels n (k+1)+base (k+1)≤n at b
  change n<(k+1)*(levels n (k+1)+1)+base (k+1) at c
  by_contra! h
  unfold run at h
  have cmp := Nat.mul_le_mul_left k (show levels n (k+1)+3≤levels n k by omega)
  have positive : 0<base (k+1) := by rw [base_succ]; omega
  simp only [base_succ,Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one] at c cmp
  have hk' : k≤levels n (k+1) := by omega
  have bad := Nat.mul_le_mul_left (k+1) hk'
  rw [Nat.mul_comm k (k+1)] at hn
  omega

end Conjectures.DivisorStaircase

/-! # The rightmost inversion in the consecutive-partition staircase

Index a row of length r backwards from r+1. At reverse offset q,
the triangular number T(q) determines which side of the next change
contains a given row. The first change gives the last inversion.
-/

namespace Conjectures.DivisorStaircase

theorem rank_sqrt (n : ℕ) : rank n=((8*n+1).sqrt-1)/2 := by
  have a := rank_le n
  have b := rank_lt n
  have c := twice_tri (rank n)
  have d := twice_tri (rank n+1)
  have l := Nat.sqrt_le (8*n+1)
  have u := Nat.lt_succ_sqrt (8*n+1)
  have h₁ : 2*rank n+1≤(8*n+1).sqrt := by
    by_contra! h
    have hh := Nat.mul_self_le_mul_self (show (8*n+1).sqrt+1≤2*rank n+1 by omega)
    nlinarith
  have h₂ : (8*n+1).sqrt<2*rank n+3 := by
    by_contra! h
    have hh := Nat.mul_self_le_mul_self h
    nlinarith
  omega

def gap (n : ℕ) := tri (rank n+1)-1-n
def rightmost (n : ℕ) := rank n-rank (gap n)

theorem gap_eq (n : ℕ) : n+gap n+1=tri (rank n+1) := by
  have := rank_lt n
  unfold gap
  omega

theorem gap_le (n : ℕ) : gap n≤rank n := by
  have h := gap_eq n
  rw [tri_succ] at h
  have := rank_le n
  omega

private theorem low_level {n i q : ℕ} (hi : 0 < i) (hr : i+q=rank n+1)
    (hq : tri q≤gap n) : levels n i=q := by
  have g := gap_eq n
  rw [←hr,tri_add] at g
  have h := gap_le n
  have hq' := le_tri q
  apply levels_eq hi <;> simp only [Nat.mul_add,Nat.mul_one] at * <;> omega

private theorem high_level {n i q : ℕ} (hi : 0 < i) (hr : i+q=rank n+1)
    (hq : gap n<tri q) (hq' : tri q≤gap n+i) : levels n i=q+1 := by
  have g := gap_eq n
  rw [←hr,tri_add] at g
  apply levels_eq hi <;> simp only [Nat.mul_add,Nat.mul_one] at * <;> omega

theorem room {n : ℕ} (hn : 231<n) : 3*(rank (gap n)+1)<rank n := by
  have r : 21≤rank n := le_rank.mpr (by change 231≤n; omega)
  have h := gap_le n
  have t := rank_le (gap n)
  have d := twice_tri (rank (gap n))
  by_cases a : rank n=21
  · have g := gap_eq n
    rw [a] at g
    change n+gap n+1=253 at g
    have b : rank (gap n)<6 := by
      by_contra! v
      have := le_rank.mp v
      change 21≤gap n at this
      omega
    omega
  · by_cases b : rank (gap n)≤6
    · omega
    · obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le (show 7≤rank (gap n) by omega)
      rw [hx] at d t ⊢
      nlinarith [Nat.zero_le (x*x)]

theorem cutoff {n : ℕ} (hn : 231<n) : n≤rightmost n*(rightmost n+1) := by
  let z := rank (gap n)
  have h := room hn
  change 3*(z+1)<rank n at h
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (show 3*(z+1)+1≤rank n by omega)
  have k : rightmost n=2*z+4+u := by unfold rightmost; change rank n-z=_; omega
  have g := gap_eq n
  have d := twice_tri (rank n+1)
  have e := twice_tri z
  have t : tri z≤gap n := rank_le _
  rw [hu] at d g
  rw [k]
  nlinarith [Nat.zero_le (z*u),Nat.zero_le (u*u)]

theorem last_step {n : ℕ} (hn : 231<n) :
    2≤rightmost n ∧ rightmost n≤rank n ∧
    run n (rightmost n-1)=1 ∧ run n (rightmost n)=2 ∧
    ∀ i, rightmost n < i → i≤rank n → run n i=1 := by
  let z := rank (gap n)
  let k := rightmost n
  have room' := room hn
  change 3*(z+1)<rank n at room'
  have eq : k+z=rank n := by change rank n-z+z=rank n; omega
  have hz : tri z≤gap n := rank_le _
  have hz' : gap n<tri (z+1) := rank_lt _
  have low := low_level (n:=n) (i:=k+1) (q:=z) (by omega) (by omega) hz
  have high := high_level (n:=n) (i:=k) (q:=z+1) (by omega) (by omega) hz'
    (by rw [tri_succ]; omega)
  have prev := high_level (n:=n) (i:=k-1) (q:=z+1+1) (by omega) (by omega)
    (by rw [tri_succ]; omega) (by rw [tri_succ,tri_succ]; omega)
  change 2≤k ∧ k≤rank n ∧ run n (k-1)=1 ∧ run n k=2 ∧ _
  refine ⟨by omega,by omega,?_,?_,?_⟩
  · unfold run
    rw [show k-1+1=k by omega,prev,high]
    omega
  · unfold run
    rw [high,low]
    omega
  · intro i hi hr
    let q := rank n-i
    have e : i+q=rank n := by dsimp [q]; omega
    have h₁ := low_level (n:=n) (i:=i) (q:=q+1) (by omega) (by omega)
      ((tri_mono (show q+1≤z by omega)).trans hz)
    have h₂ := low_level (n:=n) (i:=i+1) (q:=q) (by omega) (by omega)
      ((tri_mono (show q≤z by omega)).trans hz)
    unfold run
    omega

end Conjectures.DivisorStaircase

/-! # The 59 rows with nonincreasing staircase lengths

Hartmut Höft posed four conjectures on OEIS A285356 and illustrated
the rightmost-inversion formula. The triangular-level inequalities
apply above 231. Only the remaining 231 rows need a finite check.
-/

namespace Conjectures.DivisorStaircase

def listed : List ℕ :=
  [1,2,3,4,5,6,7,8,9,10,11,12,13,15,16,17,18,19,21,22,23,24,26,28,29,30,
   31,32,36,37,38,40,41,45,46,47,48,51,55,57,58,59,66,67,70,71,78,79,80,
   84,92,93,94,108,109,120,136,137,155]

def rowSize (n : ℕ) := ((8*n+1).sqrt-1)/2
def noninc (n : ℕ) := ∀ j, 2≤j → j≤rank n → run n j≤run n (j-1)
def good (n : ℕ) := (List.range (rowSize n-1)).all fun j => decide (run n (j+2)≤run n (j+1))

theorem good_iff (n : ℕ) : good n=true ↔ noninc n := by
  rw [good,List.all_eq_true]
  simp only [List.mem_range,decide_eq_true_eq]
  unfold noninc
  rw [rank_sqrt]
  change (∀ j, j<rowSize n-1 → _) ↔ ∀ j, 2≤j → j≤rowSize n → _
  constructor
  · intro h j hj hr
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hj
    simpa only [show 2+v=v+2 by omega,show v+2-1=v+1 by omega] using h v (by omega)
  · intro h j hj
    simpa only [show j+2-1=j+1 by omega] using h (j+2) (by omega) (by omega)

def position (n : ℕ) := rowSize n-rowSize (tri (rowSize n+1)-1-n)

theorem position_eq (n : ℕ) : position n=rightmost n := by
  simp only [position,rowSize,rightmost,gap,rank_sqrt]

def candidate (n : ℕ) := if n=174 then 12 else if n=231 then 14 else position n

def validStep (n k : ℕ) := 2≤k ∧ k≤rowSize n ∧ run n (k-1)=1 ∧ run n k=2
def allowed (n k : ℕ) := n≤k*(k+1) ∨ (n=174 ∧ k=12) ∨ (n=231 ∧ k=14)

instance (n k : ℕ) : Decidable (validStep n k) := by unfold validStep; infer_instance
instance (n k : ℕ) : Decidable (allowed n k) := by unfold allowed; infer_instance

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1200000 in
private theorem finite_good : ∀ n : Fin 232,
    (0<n.val ∧ good n.val=true) ↔ n.val∈listed := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1200000 in
private theorem finite_step : ∀ n : Fin 232, 155<n.val →
    validStep n.val (candidate n.val) ∧ allowed n.val (candidate n.val) := by decide +kernel

theorem count_list : listed.length=59 ∧ listed.Nodup := by decide +kernel

theorem classification (n : ℕ) : (0<n ∧ noninc n) ↔ n∈listed := by
  by_cases h : n≤231
  · simpa only [good_iff] using finite_good ⟨n,by omega⟩
  have ⟨lo,hi,h₁,h₂,_⟩ := last_step (show 231<n by omega)
  have outside : n∉listed := by
    intro hm
    have bound : ∀ a∈listed, a≤155 := by decide +kernel
    have := bound n hm
    omega
  constructor
  · rintro ⟨_,non⟩
    have := non _ lo hi
    omega
  · exact fun hn => (outside hn).elim

theorem inversion_above {n : ℕ} (h : 155<n) : ∃ k, validStep n k ∧ allowed n k := by
  by_cases hn : n≤231
  · exact ⟨_,finite_step ⟨n,by omega⟩ h⟩
  have ⟨a,b,c,d,_⟩ := last_step (show 231<n by omega)
  exact ⟨rightmost n,⟨a,(show rightmost n≤rowSize n from b.trans (rank_sqrt n).le),c,d⟩,Or.inl (cutoff (by omega))⟩

theorem exceptions :
    (∀ k : Fin 22, validStep 174 k → 174≤k.val*(k.val+1) → False) ∧
    (∀ k : Fin 22, validStep 231 k → 231≤k.val*(k.val+1) → False) := by decide +kernel

end Conjectures.DivisorStaircase

/-!
# Nonincreasing rows of the consecutive-partition triangle
Source: https://oeis.org/A285356 (Hartmut F. W. Höft, April 2017)
Credit: @NOELOO6

A length-k partition is the list a,...,a+k-1 with a positive and sum
at most n. The triangle entry is the difference of successive counts.
The lower square-root cutoff is written equivalently as n ≤ k(k+1).
The last clause identifies the rightmost inversion and every later entry.
-/
namespace Conjectures.StaircaseClassification
open Finset

def parts (n k : ℕ) : Finset (List ℕ) :=
  ((Icc 1 n).filter fun a => (List.range' a k).sum≤n).image fun a => List.range' a k
def f (n k : ℕ) := (parts n k).card-(parts n (k+1)).card
def r (n : ℕ) := ((8*n+1).sqrt-1)/2
def right (n : ℕ) := r n-r (((r n+1)*(r n+2)/2)-1-n)
def rows : List ℕ := [1,2,3,4,5,6,7,8,9,10,11,12,13,15,16,17,18,19,21,22,23,24,26,28,29,30,
   31,32,36,37,38,40,41,45,46,47,48,51,55,57,58,59,66,67,70,71,78,79,80,
   84,92,93,94,108,109,120,136,137,155]

open Conjectures.DivisorStaircase
private theorem run_agrees (n k : ℕ) (h : 0<k) : Conjectures.StaircaseClassification.f n k=run n k := by
  change (consecutivePartitions n k).card-(consecutivePartitions n (k+1)).card=_
  rw [count_partitions n k h,count_partitions n (k+1) (by omega)]
  rfl
private theorem rank_agrees (n : ℕ) : Conjectures.StaircaseClassification.r n=rank n := (rank_sqrt n).symm
private theorem position_agrees (n : ℕ) : Conjectures.StaircaseClassification.right n=rightmost n := position_eq n

theorem main :
    (rows.length=59 ∧ rows.Nodup) ∧
    (∀ n, (0<n ∧ ∀ k, 2≤k → k≤r n → f n k≤f n (k-1)) ↔ n∈rows) ∧
    (∀ n k, 0<k → k≤r n → n≤k*(k+1) → f n k=1 ∨ f n k=2) ∧
    (∀ n, 155<n → ∃ k, 2≤k ∧ k≤r n ∧ f n (k-1)=1 ∧ f n k=2 ∧
        (n≤k*(k+1) ∨ (n=174 ∧ k=12) ∨ (n=231 ∧ k=14))) ∧
    (∀ n, (n=174 ∨ n=231) → ∀ k, 2≤k → k≤r n → f n (k-1)=1 → f n k=2 → n>k*(k+1)) ∧
    ∀ n, 231<n → 2≤right n ∧ right n≤r n ∧ f n (right n-1)=1 ∧ f n (right n)=2 ∧
        ∀ k, right n<k → k≤r n → f n k=1 := by
  refine ⟨count_list,?_,?_,?_,?_,?_⟩
  · intro n
    change _ ↔ n∈listed
    rw [←classification]
    exact and_congr_right fun _ => by
      unfold noninc
      simp only [rank_agrees]
      constructor <;> intro h k hk hr <;> specialize h k hk hr <;>
        simpa only [run_agrees n k (by omega),run_agrees n (k-1) (by omega)] using h
  · intro n k h hr hc
    rw [rank_agrees] at hr
    rw [run_agrees n k h]
    exact short_runs h (le_rank.mp hr) hc
  · intro n h
    obtain ⟨k,⟨lo,hi,l,r⟩,ha⟩ := inversion_above h
    exact ⟨k,lo,hi,(run_agrees n (k-1) (by omega)).trans l,(run_agrees n k (by omega)).trans r,ha⟩
  · intro n hn k lo hi l r
    rw [run_agrees n (k-1) (by omega)] at l
    rw [run_agrees n k (by omega)] at r
    by_contra! hh
    rcases hn with rfl|rfl
    · have small : k<22 := hi.trans_lt (by decide +kernel)
      exact exceptions.1 ⟨k,by omega⟩ ⟨lo,hi,l,r⟩ hh
    · have small : k<22 := hi.trans_lt (by decide +kernel)
      exact exceptions.2 ⟨k,by omega⟩ ⟨lo,hi,l,r⟩ hh
  · intro n h
    rw [position_agrees,rank_agrees]
    obtain ⟨lo,hi,l,r,tail⟩ := last_step h
    refine ⟨lo,hi,(run_agrees _ _ (by omega)).trans l,(run_agrees _ _ (by omega)).trans r,?_⟩
    intro k hk hr
    exact (run_agrees _ _ (by omega)).trans (tail k hk hr)

end Conjectures.StaircaseClassification

/-! # Limits of consecutive column ratios -/

namespace Conjectures.DivisorStaircase
open Filter
open scoped Topology

theorem level_limit {k : ℕ} (hk : 0<k) :
    Tendsto (fun n : ℕ => (levels n k:ℝ)/n) atTop (𝓝 (1/(k:ℝ))) := by
  have lower : Tendsto (fun n : ℕ => (1-((base k:ℝ)+k)/n)/k) atTop (𝓝 (1/(k:ℝ))) := by
    simpa using ((tendsto_const_nhds (x:= (1:ℝ))).sub
      (tendsto_const_div_atTop_nhds_zero_nat ((base k:ℝ)+k))).div_const (k:ℝ)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop (base k),eventually_ge_atTop 1] with n hb hn
    have b := (levels_bounds hk hb).2
    have b' : (n:ℝ)<k*((levels n k:ℝ)+1)+base k := by exact_mod_cast b
    have nk : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    have kk : (0:ℝ)<k := by exact_mod_cast hk
    field_simp [nk.ne',kk.ne'] 
    nlinarith
  · filter_upwards [eventually_ge_atTop (base k),eventually_ge_atTop 1] with n hb hn
    have a := (levels_bounds hk hb).1
    have a' : (k:ℝ)*(levels n k:ℝ)+base k≤n := by exact_mod_cast a
    have nk : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    have kk : (0:ℝ)<k := by exact_mod_cast hk
    exact (div_le_div_iff₀ nk kk).2 (by nlinarith [show (0:ℝ)≤base k by positivity])

theorem run_limit {k : ℕ} (hk : 0<k) :
    Tendsto (fun n : ℕ => (run n k:ℝ)/n) atTop (𝓝 (1/((k:ℝ)*(k+1)))) := by
  have h := (level_limit hk).sub (level_limit (Nat.zero_lt_succ k))
  have kk : (0:ℝ)<k := by exact_mod_cast hk
  convert h.congr' ?_ using 1
  · push_cast; field_simp; ring
  · filter_upwards [eventually_ge_atTop (tri k)] with n hn
    simp only [Pi.sub_apply,run,Nat.cast_sub (positive_run hk hn).le,sub_div]

theorem column_ratio {k : ℕ} (hk : 0<k) :
    Tendsto (fun n : ℕ => (run n (k+1):ℝ)/(run n k:ℝ)) atTop (𝓝 ((k:ℝ)/(k+2))) := by
  have kk : (0:ℝ)<k := by exact_mod_cast hk
  have h := (run_limit (Nat.zero_lt_succ k)).div (run_limit hk) (by positivity)
  convert h.congr' ?_ using 1
  · push_cast; field_simp; ring
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have nz : (n:ℝ)≠0 := by exact_mod_cast (show n≠0 by omega)
    change (_ / (n:ℝ)) / (_ / (n:ℝ))=_
    rw [div_div_div_cancel_right₀ nz]

end Conjectures.DivisorStaircase

/-! # Shoelace area of the actual staircase polygon

Starting on the horizontal axis, follow the given lengths, alternately
up and left. The final vertex lies on the diagonal. The edges to the
origin at the beginning and end contribute zero to the shoelace sum.
-/

namespace Conjectures.DivisorStaircase
open Finset

def entries (n k : ℕ) : ℕ → List ℕ
  | 0 => []
  | m+1 => run n k :: entries n (k+1) m

theorem level_zero {n k : ℕ} (hk : 0<k) (h : n<tri k) : levels n k=0 := by
  have a := level_ge (n:=n) (a:=1) hk (by decide)
  rw [Nat.mul_one] at a
  rw [←base_next,base_succ] at h
  omega

theorem level_down (n k : ℕ) (hk : 0<k) : levels n (k+1)≤levels n k := by
  by_cases h : tri k≤n
  · exact (positive_run hk h).le
  · rw [level_zero (Nat.zero_lt_succ k) (by have := tri_mono (Nat.le_succ k); omega)]
    exact Nat.zero_le _

theorem entry_sum {n k m : ℕ} (hk : 0<k) :
    (entries n k m).sum+levels n (k+m)=levels n k := by
  induction m generalizing k with
  | zero => simp [entries]
  | succ m ih =>
    have t := ih (Nat.zero_lt_succ k)
    have h := level_down n k hk
    simp only [entries,List.sum_cons,run]
    rw [show k+(m+1)=k+1+m by omega]
    change (levels n k-levels n (k+1))+(entries n (k+1) m).sum+levels n (k+1+m)=_
    change (entries n (k+1) m).sum+levels n (k+1+m)=levels n (k+1) at t
    omega

abbrev Point := ℤ×ℤ
def moved (p : Point) (v : Bool) (d : ℕ) : Point :=
  if v then (p.1,p.2+d) else (p.1-d,p.2)
def vertices (p : Point) (v : Bool) : List ℕ → List Point
  | [] => []
  | d::ds => moved p v d :: vertices (moved p v d) (!v) ds
def det (p q : Point) := p.1*q.2-p.2*q.1
def edgeSum (p : Point) : List Point → ℤ
  | [] => 0
  | q::qs => det p q+edgeSum q qs
def squareAlt : List ℕ → ℤ
  | [] => 0
  | d::ds => ((d+ds.sum:ℕ):ℤ)^2-squareAlt ds

theorem shoelace_walk (ds : List ℕ) (v : Bool) (y : ℤ) :
    let c : ℤ := ds.sum
    let p : Point := (y+c,y)
    edgeSum p (vertices p v ds)=y*c+(if v then squareAlt ds else c^2-squareAlt ds) := by
  induction ds generalizing v y with
  | nil => cases v <;> simp [vertices,edgeSum,squareAlt]
  | cons d ds ih =>
    cases v
    · have h := ih true y
      simp only [vertices,edgeSum,moved,Bool.false_eq_true,if_false,Bool.not_false,
        List.sum_cons,Nat.cast_add,Bool.true_eq_false,if_true,squareAlt,det] at h ⊢
      rw [show y+(d+ds.sum)-d=y+ds.sum by ring,h]
      ring
    · have h := ih false (y+d)
      simp only [vertices,edgeSum,moved,if_true,Bool.not_true,List.sum_cons,Nat.cast_add,
        Bool.false_eq_true,if_false,squareAlt,det] at h ⊢
      rw [show y+(d+ds.sum)=y+d+ds.sum by ring,h]
      ring

def turnSign (k : ℕ) : ℤ := -(-1:ℤ)^k
theorem turn_next (k : ℕ) : turnSign (k+1)= -turnSign k := by simp [turnSign,pow_succ]
theorem signed_squares {n k m : ℕ} (hk : 0<k) (he : levels n (k+m)=0) :
    turnSign k*squareAlt (entries n k m)=
      ∑ j∈range m, turnSign (k+j)*(levels n (k+j):ℤ)^2 := by
  induction m generalizing k with
  | zero => simp [entries,squareAlt]
  | succ m ih =>
    have u : k+(m+1)=k+1+m := by omega
    have e := ih (k:=k+1) (by omega) (u ▸ he)
    have sum := entry_sum (n:=n) (k:=k) (m:=m+1) hk
    rw [he,Nat.add_zero] at sum
    change run n k+(entries n (k+1) m).sum=levels n k at sum
    rw [sum_range_succ']
    simp only [entries,squareAlt,sum,Nat.add_zero]
    rw [show (∑ j∈range m, turnSign (k+(j+1))*(levels n (k+(j+1)):ℤ)^2)=
      ∑ j∈range m, turnSign (k+1+j)*(levels n (k+1+j):ℤ)^2 by
        apply sum_congr rfl; intro j _; rw [show k+(j+1)=k+1+j by omega],←e,turn_next]
    ring

@[simp] theorem edge_close (p : Point) (qs : List Point) :
    edgeSum p (qs++[(0,0)])=edgeSum p qs := by
  induction qs generalizing p with
  | nil => simp [edgeSum,det]
  | cons q qs ih => simp [edgeSum,ih]

def polygon (n : ℕ) : List Point :=
  ((n:ℤ),0)::vertices (n,0) true (entries n 1 (rank n))++[(0,0)]
def twiceArea (n : ℕ) : ℤ := |edgeSum (0,0) (polygon n)|

theorem polygon_sum (n : ℕ) : edgeSum (0,0) (polygon n)=
    ∑ j∈range (rank n), turnSign (1+j)*(levels n (1+j):ℤ)^2 := by
  have terminal : levels n (1+rank n)=0 := level_zero (by omega) (by
    rw [Nat.add_comm]; exact rank_lt n)
  have start : levels n 1=n := by simp [levels,base]
  have sum := entry_sum (n:=n) (k:=1) (m:=rank n) (by decide)
  rw [terminal,start,Nat.add_zero] at sum
  have h := shoelace_walk (entries n 1 (rank n)) true 0
  simp only [sum,zero_add,zero_mul,if_true] at h
  have h' := signed_squares (k:=1) (by decide) terminal
  rw [show turnSign 1=1 by decide,one_mul] at h'
  simpa [polygon,edgeSum,det] using h.trans h'

end Conjectures.DivisorStaircase

/-! # Consecutive partitions and odd divisors

A partition with smallest part a and length k has twice its sum equal
to k(2a+k−1). Its two factors have opposite parities. The smaller one
is k, so the odd factor determines both k and a.
-/

namespace Conjectures.DivisorStaircase
open Finset

def total (p : ℕ×ℕ) := p.1*p.2+base p.1
def long (k a : ℕ) := 2*a+k-1
def encode (p : ℕ×ℕ) : ℕ×ℕ :=
  if Odd p.1 then (p.1,long p.1 p.2/2) else (long p.1 p.2,p.1/2)
def decode (q : ℕ×ℕ) : ℕ×ℕ :=
  if q.1<2*q.2 then (q.1,(2*q.2-q.1+1)/2) else (2*q.2,(q.1-2*q.2+1)/2)

theorem factor_sum {k a : ℕ} (hk : 0<k) (ha : 0<a) :
    2*total (k,a)=k*long k a := by
  have h := twice_tri k
  rw [←base_next,base_succ] at h
  have eq : long k a +1=2*a+k := by unfold long; omega
  have t := congrArg (k*·) eq
  change 2*(k*a+base k)=_
  nlinarith

theorem enc_props {k a : ℕ} (hk : 0<k) (ha : 0<a) :
    let q := encode (k,a)
    Odd q.1 ∧ 0<q.2 ∧ q.1*q.2=total (k,a) ∧ decode q=(k,a) ∧
      turnSign k*(2*(a:ℤ)-1)=2*(q.2:ℤ)-q.1 := by
  have fs := factor_sum hk ha
  have ll : k<long k a := by unfold long; omega
  have eq : long k a+1=2*a+k := by unfold long; omega
  by_cases h : Odd k
  · have ko := Nat.odd_iff.mp h
    have e : 2*(long k a/2)=long k a := by omega
    have t := congrArg (k*·) e
    simp only [encode,h,if_true,decode,Prod.fst,Prod.snd]
    rw [if_pos (show k<2*(long k a/2) by omega),turnSign,h.neg_one_pow]
    refine ⟨trivial,by omega,by nlinarith,by congr 1 <;> omega,?_⟩
    omega
  · have ko : k%2=0 := by rw [Nat.odd_iff] at h; omega
    have e : 2*(k/2)=k := by omega
    have t := congrArg (·*long k a) e
    have ho : Odd (long k a) := Nat.odd_iff.mpr (by omega)
    have he : Even k := Nat.even_iff.mpr ko
    simp only [encode,h,if_false,decode,Prod.fst,Prod.snd]
    rw [if_neg (show ¬long k a<2*(k/2) by omega),turnSign,he.neg_one_pow]
    refine ⟨ho,by omega,by nlinarith,by congr 1 <;> omega,?_⟩
    omega

theorem dec_props {d b : ℕ} (hd : Odd d) (hb : 0<b) :
    let p := decode (d,b)
    0<p.1 ∧ 0<p.2 ∧ encode p=(d,b) ∧ total p=d*b := by
  have odd := Nat.odd_iff.mp hd
  have nz : 0<d := by omega
  by_cases h : d<2*b
  · let a := (2*b-d+1)/2
    have ha : 0<a := by dsimp [a]; omega
    have l : long d a=2*b := by dsimp [long,a]; omega
    have e : encode (d,a)=(d,b) := by simp [encode,hd,l]
    have eq := (enc_props nz ha).2.2.1
    rw [e] at eq
    simpa only [decode,Prod.fst,Prod.snd,h,if_true] using
      (show 0<d ∧ 0<a ∧ encode (d,a)=(d,b) ∧ total (d,a)=d*b from ⟨nz,ha,e,eq.symm⟩)
  · let a := (d-2*b+1)/2
    have ha : 0<a := by dsimp [a]; omega
    have l : long (2*b) a=d := by dsimp [long,a]; omega
    have he : ¬Odd (2*b) := by rw [Nat.odd_iff]; omega
    have e : encode (2*b,a)=(d,b) := by simp [encode,he,l]
    have hz : 0<2*b := by omega
    have eq := (enc_props hz ha).2.2.1
    rw [e] at eq
    simpa only [decode,Prod.fst,Prod.snd,h,if_false] using
      (show 0<2*b ∧ 0<a ∧ encode (2*b,a)=(d,b) ∧ total (2*b,a)=d*b from ⟨hz,ha,e,eq.symm⟩)

def counted (n : ℕ) := ((Icc 1 n) ×ˢ (Icc 1 n)).filter fun p => total p≤n
def oddFactors (n : ℕ) := ((Icc 1 n) ×ˢ (Icc 1 n)).filter fun p : ℕ×ℕ => Odd p.1 ∧ p.1*p.2≤n

theorem mem_counted {n k a : ℕ} : (k,a)∈counted n ↔ 0<k ∧ 0<a ∧ total (k,a)≤n := by
  rw [counted,Finset.mem_filter,Finset.mem_product,Finset.mem_Icc,Finset.mem_Icc]
  change (((1≤k ∧ k≤n) ∧ 1≤a ∧ a≤n) ∧ k*a+base k≤n) ↔ 0<k ∧ 0<a ∧ k*a+base k≤n
  constructor
  · rintro ⟨⟨⟨hk,_⟩,ha,_⟩,h⟩; exact ⟨hk,ha,h⟩
  · rintro ⟨hk,ha,h⟩
    have := Nat.le_mul_of_pos_left a hk
    have := Nat.le_mul_of_pos_right k ha
    exact ⟨⟨⟨hk,by omega⟩,⟨ha,by omega⟩⟩,h⟩

theorem mem_factors {n d b : ℕ} : (d,b)∈oddFactors n ↔ Odd d ∧ 0<b ∧ d*b≤n := by
  simp only [oddFactors,mem_filter,mem_product,mem_Icc,Prod.fst,Prod.snd]
  constructor
  · tauto
  · rintro ⟨o,bp,h⟩
    have dp : 0<d := by have := Nat.odd_iff.mp o; omega
    have := Nat.le_mul_of_pos_left b dp
    have := Nat.le_mul_of_pos_right d bp
    exact ⟨⟨⟨dp,by omega⟩,⟨bp,by omega⟩⟩,o,h⟩

theorem sum_odd_factors {M : Type*} [AddCommMonoid M] (n : ℕ) (F G : ℕ×ℕ → M)
    (h : ∀ k a, 0<k → 0<a → F (k,a)=G (encode (k,a))) :
    ∑ p∈counted n, F p=∑ q∈oddFactors n, G q := by
  apply sum_bij' (fun p _ => encode p) (fun q _ => decode q)
  · rintro ⟨k,a⟩ m
    obtain ⟨hk,ha,hn⟩ := mem_counted.mp m
    obtain ⟨o,hp,eq,_,_⟩ := enc_props hk ha
    exact mem_factors.mpr ⟨o,hp,eq.le.trans hn⟩
  · rintro ⟨d,b⟩ m
    obtain ⟨ho,hb,hn⟩ := mem_factors.mp m
    obtain ⟨hk,ha,_,eq⟩ := dec_props ho hb
    exact mem_counted.mpr ⟨hk,ha,eq.le.trans hn⟩
  · rintro ⟨k,a⟩ m
    obtain ⟨hk,ha,_⟩ := mem_counted.mp m
    exact (enc_props hk ha).2.2.2.1
  · rintro ⟨d,b⟩ m
    obtain ⟨ho,hb,_⟩ := mem_factors.mp m
    exact (dec_props ho hb).2.2.1
  · rintro ⟨k,a⟩ m
    obtain ⟨hk,ha,_⟩ := mem_counted.mp m
    exact h k a hk ha

end Conjectures.DivisorStaircase

/-! # Signed odd divisor weights

Divisor complementation permutes all divisors of m. On the even
divisors, d ↦ 2(m/d) is another involution. Splitting the first sum
by parity and using the second involution evaluates the signed sum.
-/

namespace Conjectures.DivisorStaircase
open Finset

private theorem even_partner {m d : ℕ} (h : d∈m.divisors.filter (fun i => ¬Odd i)) :
    2*(m/d)∈m.divisors.filter (fun i => ¬Odd i) ∧ 2*(m/(2*(m/d)))=d := by
  obtain ⟨hm,ho⟩ := mem_filter.mp h
  obtain ⟨dv,nz⟩ := Nat.mem_divisors.mp hm
  obtain ⟨b,eq⟩ := dv
  have hd : 0<d := Nat.pos_of_dvd_of_pos ⟨b,eq⟩ (by omega)
  have hb : 0<b := by
    by_contra! hh
    have hz : b=0 := by omega
    rw [hz,Nat.mul_zero] at eq
    exact nz eq
  have even : Even d := Nat.even_iff.mpr (by rw [Nat.odd_iff] at ho; omega)
  obtain ⟨a,ha⟩ := even
  have m₁ : m=(2*b)*a := by rw [eq,ha]; ring
  have quot : m/d=b := by rw [eq,Nat.mul_div_cancel_left _ hd]
  rw [quot]
  refine ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨a,m₁⟩,nz⟩,?_⟩,?_⟩
  · rw [Nat.odd_iff]; omega
  · rw [m₁,Nat.mul_div_cancel_left _ (by omega)]; omega

theorem odd_weight (m : ℕ) :
    (∑ d∈m.divisors.filter Odd, (2*((m/d:ℕ):ℤ)-(d:ℤ)))=∑ d∈m.divisors, (d:ℤ) := by
  let E := m.divisors.filter (fun d => ¬Odd d)
  have ev : (∑ d∈E, 2*((m/d:ℕ):ℤ))=∑ d∈E, (d:ℤ) := by
    apply sum_bij' (fun d _ => 2*(m/d)) (fun d _ => 2*(m/d))
    · exact fun d h => (even_partner h).1
    · exact fun d h => (even_partner h).1
    · exact fun d h => (even_partner h).2
    · exact fun d h => (even_partner h).2
    · intro d _; push_cast; rfl
  have allq := Nat.sum_div_divisors m (fun d => (d:ℤ))
  have q := sum_filter_add_sum_filter_not m.divisors Odd (fun d => ((m/d:ℕ):ℤ))
  have a := sum_filter_add_sum_filter_not m.divisors Odd (fun d => (d:ℤ))
  change (∑ d∈E, 2*((m/d:ℕ):ℤ))=∑ d∈E, (d:ℤ) at ev
  rw [←mul_sum] at ev
  unfold E at ev
  rw [sum_sub_distrib,←mul_sum]
  linarith

theorem factors_by_total (n : ℕ) (F : ℕ×ℕ → ℤ) :
    (∑ p∈oddFactors n, F p)=∑ m∈Icc 1 n, ∑ d∈m.divisors.filter Odd, F (d,m/d) := by
  let prod := fun p : ℕ×ℕ => p.1*p.2
  have hm : ∀ p∈oddFactors n, prod p∈Icc 1 n := by
    rintro ⟨d,b⟩ h
    obtain ⟨o,hb,hn⟩ := mem_factors.mp h
    have hd : 0<d := by have := Nat.odd_iff.mp o; omega
    exact mem_Icc.mpr ⟨Nat.mul_pos hd hb,hn⟩
  rw [←sum_fiberwise_of_maps_to hm]
  apply sum_congr rfl
  intro m h
  obtain ⟨hp,hn⟩ := mem_Icc.mp h
  apply sum_bij' (fun p _ => p.1) (fun d _ => (d,m/d))
  · rintro ⟨d,b⟩ h
    obtain ⟨h,e⟩ := mem_filter.mp h
    obtain ⟨o,_,_⟩ := mem_factors.mp h
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨b,e.symm⟩,by omega⟩,o⟩
  · intro d h
    obtain ⟨hd,o⟩ := mem_filter.mp h
    have dv := (Nat.mem_divisors.mp hd).1
    have e := Nat.mul_div_cancel' dv
    have hb : 0<m/d := Nat.div_pos (Nat.le_of_dvd hp dv) (Nat.pos_of_dvd_of_pos dv hp)
    exact mem_filter.mpr ⟨mem_factors.mpr ⟨o,hb,e.le.trans hn⟩,e⟩
  · rintro ⟨d,b⟩ h
    obtain ⟨h,e⟩ := mem_filter.mp h
    have o := (mem_factors.mp h).1
    have hd : 0<d := by have := Nat.odd_iff.mp o; omega
    change d*b=m at e
    simp [←e,Nat.mul_div_cancel_left _ hd]
  · intro _ _; rfl
  · rintro ⟨d,b⟩ h
    obtain ⟨h,e⟩ := mem_filter.mp h
    have o := (mem_factors.mp h).1
    have hd : 0<d := by have := Nat.odd_iff.mp o; omega
    change d*b=m at e
    simp [←e,Nat.mul_div_cancel_left _ hd]

end Conjectures.DivisorStaircase

/-! # Area from cumulative divisor sums -/

namespace Conjectures.DivisorStaircase
open Finset

theorem shift_sum {M : Type*} [AddCommMonoid M] (r : ℕ) (f : ℕ → M) :
    (∑ j∈range r, f (1+j))=∑ k∈Icc 1 r, f k := by
  induction r with
  | zero => simp
  | succ r ih => rw [sum_range_succ,sum_Icc_succ_top (by omega),ih,Nat.add_comm 1 r]

theorem sum_counted {M : Type*} [AddCommMonoid M] (n : ℕ) (F : ℕ×ℕ → M) :
    (∑ p∈counted n, F p)=∑ k∈Icc 1 n, ∑ a∈Icc 1 (levels n k), F (k,a) := by
  rw [counted,sum_filter,sum_product]
  apply sum_congr rfl
  intro k hk
  have hpos := (mem_Icc.mp hk).1
  rw [←sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext a
  change a∈(Icc 1 n).filter (fun a => total (k,a)≤n) ↔ _
  rw [mem_filter,mem_Icc,mem_Icc]
  have hh := level_ge (n:=n) (a:=a) hpos
  change (1≤a ∧ a≤n) ∧ k*a+base k≤n ↔ 1≤a ∧ a≤levels n k
  have := Nat.le_mul_of_pos_left a hpos
  by_cases ha : 0<a
  · specialize hh ha; omega
  · omega

theorem odd_sum_square (c : ℕ) : (∑ a∈Icc 1 c, (2*(a:ℤ)-1))=(c:ℤ)^2 := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [sum_Icc_succ_top (by omega),ih]
    push_cast
    ring

theorem stair_weight (n : ℕ) :
    edgeSum (0,0) (polygon n) =
      ∑ p∈counted n, turnSign p.1*(2*(p.2:ℤ)-1) := by
  rw [polygon_sum,shift_sum (rank n) (fun k => turnSign k*(levels n k:ℤ)^2),sum_counted]
  simp_rw [←mul_sum,odd_sum_square]
  apply sum_subset
  · apply Icc_subset_Icc le_rfl
    exact (le_tri _).trans (rank_le n)
  · intro k hk hn
    have hp := (mem_Icc.mp hk).1
    have notr : ¬k≤rank n := fun h => hn (mem_Icc.mpr ⟨hp,h⟩)
    have hz := level_zero hp (show n<tri k by have := le_rank (n:=n) (k:=k); omega)
    simp [hz]

def sigmaSum (n : ℕ) : ℤ := ∑ m∈Icc 1 n, ∑ d∈m.divisors, (d:ℤ)

theorem signed_area (n : ℕ) : edgeSum (0,0) (polygon n)=sigmaSum n := by
  rw [stair_weight,sum_odd_factors n _ (fun p => 2*(p.2:ℤ)-p.1),factors_by_total]
  · exact sum_congr rfl fun m _ => odd_weight m
  · intro k a hk ha
    exact (enc_props hk ha).2.2.2.2

theorem area_formula (n : ℕ) : twiceArea n=sigmaSum n := by
  rw [twiceArea,signed_area,abs_of_nonneg]
  unfold sigmaSum
  positivity

end Conjectures.DivisorStaircase

open Conjectures.DivisorStaircase
private theorem same_run {n k : ℕ} (hk : 0<k) : OMA.S_oeis_a237591.f n k=run n k := by
  change (consecutivePartitions n k).card-(consecutivePartitions n (k+1)).card=_
  rw [count_partitions n k hk,count_partitions n (k+1) (by omega)]
  rfl
private theorem same_lengths (n k m : ℕ) (hk : 0<k) : OMA.S_oeis_a237591.lengths n k m=entries n k m := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih => simp only [OMA.S_oeis_a237591.lengths,entries,same_run hk,ih (k+1) (by omega)]
private theorem same_walk (p : Point) (v : Bool) (ds : List ℕ) : OMA.S_oeis_a237591.walk p v ds=vertices p v ds := by
  induction ds generalizing p v with
  | nil => rfl
  | cons d ds ih => simp only [OMA.S_oeis_a237591.walk,vertices,ih]; rfl
private theorem same_cross (p : Point) (qs : List Point) : OMA.S_oeis_a237591.crossSum p qs=edgeSum p qs := by
  induction qs generalizing p with
  | nil => rfl
  | cons q qs ih => simp only [OMA.S_oeis_a237591.crossSum,edgeSum,ih,det]

theorem OMA.solution : type_of% @OMA.S_oeis_a237591.main := by
  refine ⟨?_,?_,?_⟩
  · intro n
    rw [same_cross,OMA.S_oeis_a237591.polygon,same_lengths n 1 _ (by decide),same_walk,
      show OMA.S_oeis_a237591.r n=rank n from (rank_sqrt n).symm]
    exact area_formula n
  · intro n k hk hr hn
    rw [same_run hk]
    exact short_runs hk (le_rank.mp (hr.trans (rank_sqrt n).ge)) hn
  · intro k hk
    simpa only [same_run hk,same_run (show 0<k+1 by omega)] using column_ratio (k:=k) hk
