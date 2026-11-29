import OMAStatements.S_oeis_a233283
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.GCDMonoid.Finset

/-! # Positive entry ranks for Fibonacci divisibility

The Fibonacci step (u,v) ↦ (v,u+v) is a permutation modulo any
positive modulus. Some positive iterate therefore returns to (0,1).
The gcd identity for Fibonacci numbers then characterizes every
divisible term using the least positive such index.
-/

namespace Conjectures.FibonacciRecords
noncomputable section

def move (m : ℕ) : Equiv.Perm (ZMod m × ZMod m) where
  toFun p := (p.2,p.1+p.2)
  invFun p := (p.2-p.1,p.1)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

theorem move_fib (m n : ℕ) : ((move m)^n) (0,1)=((Nat.fib n:ZMod m),(Nat.fib (n+1):ZMod m)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,ih]
    change (_,_) = (_,_)
    rw [show n+1+1=n+2 by omega,Nat.fib_add_two,Nat.cast_add]

theorem entry_exists {m : ℕ} (hm : 0<m) : ∃ n,0<n ∧ m∣Nat.fib n := by
  letI : NeZero m:=⟨hm.ne'⟩
  let g:=move m
  have h:=move_fib m (orderOf g)
  change (g^orderOf g) (0,1)=_ at h
  rw [pow_orderOf_eq_one] at h
  exact ⟨orderOf g,orderOf_pos g,(ZMod.natCast_eq_zero_iff _ _).mp (congrArg Prod.fst h).symm⟩

def entry (m : ℕ) := if h : 0<m then Nat.find (entry_exists h) else 0
theorem entry_spec {m : ℕ} (h : 0<m) : 0<entry m ∧ m∣Nat.fib (entry m) := by
  simpa only [entry,dif_pos h] using Nat.find_spec (entry_exists h)

theorem entry_le {m n : ℕ} (hm : 0<m) (hn : 0<n) (h : m∣Nat.fib n) : entry m≤n := by
  rw [entry,dif_pos hm];exact Nat.find_min' (entry_exists hm) ⟨hn,h⟩

theorem entry_dvd_iff {m : ℕ} (hm : 0<m) (n : ℕ) : entry m∣n ↔ m∣Nat.fib n := by
  obtain ⟨er,em⟩:=entry_spec hm
  constructor
  · intro h;exact em.trans (Nat.fib_dvd _ _ h)
  · intro h
    have hg : m∣Nat.fib ((entry m).gcd n) := by rw [Nat.fib_gcd];exact Nat.dvd_gcd em h
    have lo:=entry_le hm (Nat.gcd_pos_of_pos_left _ er) hg
    have hi:=Nat.gcd_le_left n er
    exact (le_antisymm lo hi) ▸ Nat.gcd_dvd_right (entry m) n

end
end Conjectures.FibonacciRecords

/-! # Initial divisors of a Fibonacci number and rankLCM least common multiples -/

namespace Conjectures.FibonacciRecords
open Finset
noncomputable section
open Classical

def rankLCM : ℕ → ℕ
  | 0 => 1
  | m+1 => (rankLCM m).lcm (entry (m+1))

def dividesUpTo (n m : ℕ) := ∀ i,0 < i → i≤m → i∣Nat.fib n
def feasible (n : ℕ) := (range (Nat.fib n+1)).filter (dividesUpTo n)
theorem feasible_zero (n : ℕ) : 0∈feasible n := by
  simp only [feasible,mem_filter,mem_range];exact ⟨by omega,fun i hi h => by omega⟩
def capacity (n : ℕ) := (feasible n).max' ⟨0,feasible_zero n⟩

theorem prefix_pos (m : ℕ) : 0<rankLCM m := by
  induction m with
  | zero => decide
  | succ m ih => exact Nat.lcm_pos ih (entry_spec (Nat.succ_pos _)).1

theorem prefix_mono : Monotone rankLCM := monotone_nat_of_le_succ fun m =>
  Nat.le_of_dvd (prefix_pos (m+1)) (Nat.dvd_lcm_left _ _)

theorem prefix_iff (n m : ℕ) : rankLCM m∣n ↔ dividesUpTo n m := by
  induction m with
  | zero => simp [rankLCM,dividesUpTo];omega
  | succ m ih =>
    rw [rankLCM,Nat.lcm_dvd_iff,ih,entry_dvd_iff (Nat.succ_pos _)]
    constructor
    · rintro ⟨h,d⟩ i hi le
      rcases Nat.lt_or_eq_of_le le with lt|rfl
      · exact h i hi (by omega)
      · exact d
    · intro h;exact ⟨fun i hi le => h i hi (by omega),h _ (Nat.succ_pos _) (le_refl _)⟩

theorem capacity_spec (n : ℕ) : dividesUpTo n (capacity n) :=
  (mem_filter.mp (max'_mem _ _)).2

theorem le_capacity {n : ℕ} (hn : 0<n) (m : ℕ) :
    m≤capacity n ↔ dividesUpTo n m := by
  constructor
  · intro le i hi lim;exact capacity_spec n i hi (lim.trans le)
  · intro all
    have small : m≤Nat.fib n := by
      by_cases h : m=0
      · omega
      · exact Nat.le_of_dvd (Nat.fib_pos.mpr hn) (all m (by omega) (le_refl _))
    exact le_max' _ _ (mem_filter.mpr ⟨mem_range.mpr (by omega),all⟩)

theorem prefix_capacity {n : ℕ} (hn : 0<n) (m : ℕ) :
    rankLCM m∣n ↔ m≤capacity n := (prefix_iff n m).trans (le_capacity hn m).symm

theorem capacity_pos {n : ℕ} (hn : 0<n) : 0<capacity n := by
  apply (le_capacity hn 1).mpr
  intro i hi lim
  rw [show i=1 by omega];exact one_dvd _

end
end Conjectures.FibonacciRecords

/-! # Record values of partial least common multiples of Fibonacci entry ranks

For positive n let M(n) be the longest initial interval of integers
that all divide F(n). The partial least common multiple L(m) of the
entry ranks is the first index at which M can reach m. This identifies
the two record sequences in A233283 and A233284, including their
first term and all later records.
-/

namespace Conjectures.FibonacciRecords
open Finset
noncomputable section

def recordAt (f : ℕ → ℕ) (n : ℕ) := 0<n ∧ ∀ k,0<k → k<n → f k<f n

theorem range_record {m : ℕ} (hm : 0<m) : ∃ j,recordAt rankLCM j ∧ rankLCM j=rankLCM m := by
  have ex : ∃ j,0<j ∧ rankLCM j=rankLCM m := ⟨m,hm,rfl⟩
  let j:=Nat.find ex
  obtain ⟨pos,eq⟩:=Nat.find_spec ex
  refine ⟨j,⟨pos,?_⟩,eq⟩
  intro k hk lt
  have le:=prefix_mono lt.le
  have different : rankLCM k≠rankLCM j := fun h =>
    Nat.find_min ex lt ⟨hk,h.trans eq⟩
  exact lt_of_le_of_ne le different

theorem prefix_record_capacity {m : ℕ} (hm : 0<m) : recordAt capacity (rankLCM m) := by
  have pos:=prefix_pos m
  have bound:=(prefix_capacity pos m).mp (dvd_refl _)
  refine ⟨pos,?_⟩
  intro k hk lt
  by_contra! bad
  have h:=(prefix_capacity hk m).mpr (bound.trans bad)
  exact (Nat.not_le.mpr lt) (Nat.le_of_dvd hk h)

theorem record_fixed {n : ℕ} (h : recordAt capacity n) : rankLCM (capacity n)=n := by
  have d:=(prefix_capacity h.1 (capacity n)).mpr (le_refl _)
  have le:=Nat.le_of_dvd h.1 d
  apply le_antisymm le
  by_contra! lt
  have pos:=prefix_pos (capacity n)
  have b:=(prefix_capacity pos (capacity n)).mp (dvd_refl _)
  exact (Nat.not_le.mpr (h.2 _ pos lt)) b

theorem same_records (n : ℕ) :
    (∃ j,recordAt rankLCM j ∧ rankLCM j=n) ↔ recordAt capacity n := by
  constructor
  · rintro ⟨j,h,rfl⟩;exact prefix_record_capacity h.1
  · intro h
    obtain ⟨j,hj,e⟩:=range_record (capacity_pos h.1)
    exact ⟨j,hj,e.trans (record_fixed h)⟩

theorem unbounded_records (B : ℕ) : ∃ n,B<n ∧ recordAt capacity n := by
  let m:=1+(range (B+1)).sup capacity
  have hm : 0<m := by dsimp [m];omega
  refine ⟨rankLCM m,?_,prefix_record_capacity hm⟩
  by_contra! bad
  have b:=(prefix_capacity (prefix_pos m) m).mp (dvd_refl _)
  have le:=le_sup (f:=capacity) (mem_range.mpr (by omega : rankLCM m<B+1))
  exact (Nat.not_le.mpr (show (range (B+1)).sup capacity<m by dsimp [m];omega)) (b.trans le)

/-- A formulation using only the two source definitions. It also asserts
that the record positions are unbounded. -/
theorem karttunen : (∀ n,(∃ j,recordAt rankLCM j ∧ rankLCM j=n) ↔ recordAt capacity n) ∧
    ∀ B,∃ n,B<n ∧ recordAt capacity n := ⟨same_records,unbounded_records⟩

end
end Conjectures.FibonacciRecords

/-! # The OEIS definitions as finite least common multiples and maxima -/

namespace Conjectures.FibonacciRecords
open Finset
noncomputable section
open Classical

def sourceRank (m : ℕ) := sInf {n : ℕ | 0<n ∧ m∣Nat.fib n}
def sourceLCM (m : ℕ) := (range m).lcm (fun j => sourceRank (j+1))
def sourceDepth (n : ℕ) :=
  ((range (Nat.fib n+1)).filter (fun m => ∀ i : ℕ,0 < i → i≤m → i∣Nat.fib n)).sup id

theorem sourceRank_eq {m : ℕ} (hm : 0<m) : sourceRank m=entry m := by
  have s : {n : ℕ | 0<n ∧ m∣Nat.fib n}.Nonempty := entry_exists hm
  have h:=Nat.sInf_mem s
  exact le_antisymm (Nat.sInf_le (entry_spec hm)) (entry_le hm h.1 h.2)

theorem sourceLCM_eq (m : ℕ) : sourceLCM m=rankLCM m := by
  induction m with
  | zero => simp [sourceLCM,rankLCM]
  | succ m ih =>
    rw [sourceLCM,range_add_one,lcm_insert,sourceRank_eq (Nat.succ_pos _)]
    change Nat.lcm (entry (m+1)) (sourceLCM m)=_
    rw [ih,rankLCM,Nat.lcm_comm]

theorem sourceDepth_eq (n : ℕ) : sourceDepth n=capacity n := by
  change (feasible n).sup id=(feasible n).max' _
  apply le_antisymm
  · exact Finset.sup_le fun x hx => le_max' _ x hx
  · exact le_sup (f:=id) (max'_mem _ _)

theorem record_formulas : (∀ n,(∃ j,recordAt sourceLCM j ∧ sourceLCM j=n) ↔ recordAt sourceDepth n) ∧
    ∀ B,∃ n,B<n ∧ recordAt sourceDepth n := by
  simpa only [show sourceLCM=rankLCM from funext sourceLCM_eq,
    show sourceDepth=capacity from funext sourceDepth_eq] using karttunen

end
end Conjectures.FibonacciRecords

theorem OMA.solution : type_of% @OMA.S_oeis_a233283.main := by
  simpa only [OMA.S_oeis_a233283.sourceRank,OMA.S_oeis_a233283.sourceLCM,OMA.S_oeis_a233283.sourceDepth,OMA.S_oeis_a233283.recordAt,Conjectures.FibonacciRecords.sourceRank,Conjectures.FibonacciRecords.sourceLCM,Conjectures.FibonacciRecords.sourceDepth,Conjectures.FibonacciRecords.recordAt] using Conjectures.FibonacciRecords.record_formulas
