import OMAStatements.S_oeis_a366105
import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Multiset.Lattice
import Mathlib.Data.List.Lex
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Interval.Finset.Basic

/-! # Decreasing lexicographic ranks of integer partitions

The sorted list of parts is an injective key. Counting larger keys gives
each rank from zero to one less than the partition number exactly once.
Adding a first part larger than the remaining sum gives a full block
whose tails run through every partition of that sum.
-/

namespace Conjectures.KimberlingParts
open Finset
noncomputable section
open Classical
abbrev Part := Nat.Partition
export OMA.S_oeis_a366105 (key nthPart a f)

theorem parts_key {n : ℕ} (p : Part n) : (↑(key p):Multiset ℕ)=p.parts :=
  Multiset.sort_eq ..
theorem key_inj {n : ℕ} : Function.Injective (@key n) := by
  intro p q h
  apply Nat.Partition.ext
  rw [←parts_key p,←parts_key q,h]

def higher {n : ℕ} (p : Part n) := univ.filter fun q : Part n => key p < key q
def rank {n : ℕ} (p : Part n) := (higher p).card
def count (r : ℕ) := Fintype.card (Part r)
def before (r : ℕ) := ∑ i∈range r,count i

@[simp] theorem mem_higher {n : ℕ} (p q : Part n) : q∈higher p ↔ key p < key q := by
  simp [higher]

theorem rank_strict {n : ℕ} {p q : Part n} (h : key p < key q) : rank q < rank p := by
  apply card_lt_card
  refine ssubset_of_subset_of_ne (fun x hx => (mem_higher ..).mpr (h.trans ((mem_higher ..).mp hx))) ?_
  intro e
  have hq : q∈higher p := (mem_higher ..).mpr h
  rw [←e,mem_higher] at hq
  exact lt_irrefl _ hq

theorem rank_inj {n : ℕ} : Function.Injective (@rank n) := by
  intro p q h
  rcases lt_trichotomy (key p) (key q) with hp|he|hq
  · have := rank_strict hp;omega
  · exact key_inj he
  · have := rank_strict hq;omega

theorem rank_lt {n : ℕ} (p : Part n) : rank p < count n := by
  change (higher p).card < (univ : Finset (Part n)).card
  apply card_lt_card
  refine ssubset_of_subset_of_ne (subset_univ _) ?_
  intro e
  have h : p∈higher p := e.symm ▸ mem_univ _
  simpa using h

theorem exists_rank {r j : ℕ} (hj : j < count r) : ∃ p : Part r,rank p=j := by
  have e : (univ : Finset (Part r)).image rank=range (count r) := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨p,_,rfl⟩:=mem_image.mp hx
      exact mem_range.mpr (rank_lt p)
    · rw [card_range,card_image_of_injective _ rank_inj]
      exact le_rfl
  have h : j∈(univ : Finset (Part r)).image rank := e ▸ mem_range.mpr hj
  simpa using h

theorem values {n : ℕ} (p : Part n) (h : rank p=n-1) :
    a n=p.parts.card ∧ f n=p.parts.sup := by
  have e : nthPart n={p} := by
    ext q
    simp only [nthPart,mem_filter,mem_univ,true_and,mem_singleton]
    change rank q=n-1 ↔ q=p
    rw [←h]
    exact rank_inj.eq_iff
  simp [a,f,e]

def attach {n r : ℕ} (hr : 2*r < n) (p : Part r) : Part n where
  parts := (n-r)::ₘp.parts
  parts_pos := by intro x hx;rcases Multiset.mem_cons.mp hx with rfl|hx
                  · omega
                  · exact p.parts_pos hx
  parts_sum := by rw [Multiset.sum_cons,p.parts_sum];omega

theorem attach_key {n r : ℕ} (hr : 2*r < n) (p : Part r) :
    key (attach hr p)=(n-r)::key p := by
  apply Multiset.sort_cons
  intro b hb
  have := Nat.Partition.le_of_mem_parts hb
  omega

theorem attach_inj {n r : ℕ} (hr : 2*r < n) : Function.Injective (attach hr) := by
  intro p q h
  have e:=congrArg key h
  rw [attach_key,attach_key] at e
  exact key_inj (List.cons.inj e).2

theorem attach_sup {n r : ℕ} (hr : 2*r < n) (p : Part r) : (attach hr p).parts.sup=n-r := by
  change ((n-r)::ₘp.parts).sup=n-r
  rw [Multiset.sup_cons,sup_eq_left]
  exact Multiset.sup_le.mpr fun _ hb => (Nat.Partition.le_of_mem_parts hb).trans (by omega)

theorem key_head {n : ℕ} (hn : 0 < n) (p : Part n) : ∃ t,key p=p.parts.sup::t := by
  have hm:=parts_key p
  have hs : (key p).Pairwise (· ≥ ·) := Multiset.pairwise_sort ..
  cases e : key p with
  | nil => rw [e] at hm;have h:=p.parts_sum;rw [←hm] at h;simp at h;omega
  | cons x t =>
    refine ⟨t,?_⟩
    rw [e] at hm hs
    have le : (↑t:Multiset ℕ).sup ≤ x := Multiset.sup_le.mpr (fun y hy => (List.pairwise_cons.mp hs).1 y hy)
    change x::ₘ(↑t:Multiset ℕ)=p.parts at hm
    rw [←hm,Multiset.sup_cons,sup_eq_left.mpr le]

theorem represented {n r : ℕ} (hr : 2*r < n) (q : Part n) (h : q.parts.sup=n-r) :
    ∃ p : Part r,attach hr p=q := by
  obtain ⟨t,ht⟩:=key_head (by omega) q
  rw [h] at ht
  have hm:=parts_key q
  rw [ht] at hm
  change (n-r)::ₘ(↑t:Multiset ℕ)=q.parts at hm
  refine ⟨⟨t,?_,?_⟩,?_⟩
  · intro y hy
    apply q.parts_pos
    rw [←hm]
    exact Multiset.mem_cons_of_mem hy
  · have e:=q.parts_sum
    rw [←hm,Multiset.sum_cons] at e
    omega
  · exact Nat.Partition.ext hm

end
end Conjectures.KimberlingParts

/-! # Blocks of constant defect in the partition list

For n > 2r, partitions whose greatest part is n−r form a copy of the
partitions of r. Their starting rank is the sum of the partition counts
at smaller defects. Within a block, sorting compares just the tails.
-/

namespace Conjectures.KimberlingParts
open Finset
noncomputable section
open Classical

def greaterHead (n r : ℕ) := univ.filter fun q : Part n => n-r < q.parts.sup

theorem head_bound {n : ℕ} (q : Part n) : q.parts.sup ≤ n :=
  Multiset.sup_le.mpr fun _ h => Nat.Partition.le_of_mem_parts h

theorem disjoint_block {n r : ℕ} (hr : 2*r < n) (s : Finset (Part r)) :
    Disjoint (greaterHead n r) (s.image (attach hr)) := by
  apply Finset.disjoint_left.mpr
  intro q hq he
  obtain ⟨p,_,rfl⟩:=mem_image.mp he
  simpa [greaterHead,attach_sup] using hq

theorem step_block {n r : ℕ} (hr : 2*(r+1) < n) :
    greaterHead n (r+1)=greaterHead n r ∪ univ.image (attach (n:=n) (r:=r) (by omega)) := by
  ext q
  simp only [greaterHead,mem_filter,mem_univ,true_and,mem_union,mem_image]
  constructor
  · intro h
    by_cases b : n-r < q.parts.sup
    · exact Or.inl b
    · obtain ⟨p,hp⟩:=represented (n:=n) (r:=r) (by omega) q (by omega)
      exact Or.inr ⟨p,hp⟩
  · rintro (h|⟨p,rfl⟩)
    · omega
    · rw [attach_sup];omega

theorem greater_card {n r : ℕ} (hr : 2*r < n) : (greaterHead n r).card=before r := by
  induction r with
  | zero =>
    have h : greaterHead n 0=∅ := by
      ext q
      simp [greaterHead,not_lt_of_ge (head_bound q)]
    simp [h,before]
  | succ r ih =>
    rw [step_block hr,card_union_of_disjoint (disjoint_block ..),card_image_of_injective _ (attach_inj _),
      ih (by omega)]
    simp [before,count,sum_range_succ]

theorem higher_block {n r : ℕ} (hr : 2*r < n) (p : Part r) :
    higher (attach hr p)=greaterHead n r ∪ (higher p).image (attach hr) := by
  ext q
  rw [mem_higher,mem_union,mem_image]

  have head : q∈greaterHead n r ↔ n-r < q.parts.sup := by simp [greaterHead]
  rw [head]
  obtain ⟨t,ht⟩:=key_head (by omega) q
  constructor
  · intro h
    rw [attach_key,ht,List.cons_lt_cons_iff] at h
    rcases h with h|⟨h,hh⟩
    · exact Or.inl h
    · obtain ⟨v,hv⟩:=represented hr q h.symm
      refine Or.inr ⟨v,?_,hv⟩
      apply (mem_higher ..).mpr
      have he : key (attach hr p) < key q := by
        rw [attach_key,ht,List.cons_lt_cons_iff]
        exact Or.inr ⟨h,hh⟩
      rwa [←hv,attach_key,attach_key,List.cons_lt_cons_self] at he
  · rintro (h|⟨v,hv,rfl⟩)
    · rw [attach_key,ht,List.cons_lt_cons_iff]
      exact Or.inl h
    · rw [attach_key,attach_key,List.cons_lt_cons_self]
      exact (mem_higher ..).mp hv

theorem attach_rank {n r : ℕ} (hr : 2*r < n) (p : Part r) :
    rank (attach hr p)=before r+rank p := by
  change (higher (attach hr p)).card=_
  rw [higher_block,card_union_of_disjoint (disjoint_block ..),greater_card hr,
    card_image_of_injective _ (attach_inj _)]
  rfl

end
end Conjectures.KimberlingParts

/-! # Kimberling's conjectures on the n-th partition of n (A366105)

A sufficiently long first part leaves the tail unrestricted. In the
block with tail sum r, the n-th partition of n has first part n−r
and its tail takes each possible rank. Hook tails give infinitely many
occurrences of every permitted length. Entire blocks give arbitrarily
long runs of increasing consecutive first parts.
-/

namespace Conjectures.KimberlingParts
open Finset
noncomputable section
open Classical

/-- The partition (r−k,1,…,1) has exactly k+1 parts. -/
def hook (r : ℕ) (k : Fin r) : Part r where
  parts := (r-k.val)::ₘMultiset.replicate k.val 1
  parts_pos := by
    intro x hx
    rcases Multiset.mem_cons.mp hx with rfl|h
    · have := k.isLt;omega
    · have h' := Multiset.eq_of_mem_replicate h
      omega
  parts_sum := by simp

theorem hook_length (r : ℕ) (k : Fin r) : (hook r k).parts.card=k.val+1 := by
  simp [hook]

theorem count_lower (r : ℕ) : r ≤ count r := by
  have h : Function.Injective (hook r) := by
    intro a b e
    have t:=congrArg (fun p : Part r => p.parts.card) e
    simp only [hook_length] at t
    exact Fin.ext (by omega)
  simpa [count] using Fintype.card_le_of_injective _ h

theorem before_bound {r : ℕ} (hr : 5 ≤ r) : 2*r ≤ before r := by
  induction r,hr using Nat.le_induction with
  | base =>
    have h : (∑ i∈range 5,i) ≤ before 5 := Finset.sum_le_sum (fun i _ => count_lower i)
    simpa [sum_range_succ] using h
  | succ r hr ih =>
    have h:=count_lower r
    rw [before,sum_range_succ]
    change 2*(r+1) ≤ before r+count r
    omega

theorem position {r : ℕ} (hr : 5 ≤ r) (p : Part r) :
    let n := before r+rank p+1
    a n=p.parts.card+1 ∧ f n=n-r := by
  dsimp only
  let n:=before r+rank p+1
  have h := before_bound hr
  have hn : 2*r < n := by dsimp [n];omega
  have er : rank (attach hn p)=n-1 := by simp [attach_rank,n]
  have eq:=values (attach hn p) er
  simpa [attach,Multiset.sup_cons,show p.parts.sup ≤ n-r from (head_bound p).trans (by omega),
    sup_eq_left] using eq

theorem each_length (m : ℕ) (hm : 1 < m) : Set.Infinite {n : ℕ | 1 ≤ n ∧ a n=m} := by
  apply Set.infinite_of_forall_exists_gt
  intro N
  let r:=N+m+5
  have hr : 5 ≤ r := by dsimp [r];omega
  let k : Fin r := ⟨m-2,by dsimp [r];omega⟩
  let p := hook r k
  let n:=before r+rank p+1
  have b:=before_bound hr
  have h := (position hr p).1
  have len : p.parts.card=m-1 := by rw [show p=hook r k from rfl,hook_length];dsimp [k];omega
  refine ⟨n,⟨by dsimp [n];omega,?_⟩,?_⟩
  · change a (before r+rank p+1)=m
    rw [h,len];omega
  · dsimp [n];dsimp [r] at b ⊢;omega

theorem consecutive_parts (m : ℕ) (hm : 1 ≤ m) :
    ∃ i : ℕ,∀ j : ℕ,1 ≤ j → j ≤ m → f (i+j)=f (i+1)+(j-1) := by
  let r:=m+5
  have hr : 5 ≤ r := by dsimp [r];omega
  have b:=before_bound hr
  have c:=count_lower r
  have rm : m ≤ r := by dsimp [r];omega
  have h (j : ℕ) (hj : 1 ≤ j) (hjm : j ≤ m) : f (before r+j)=before r+j-r := by
    obtain ⟨p,hp⟩:=exists_rank (r:=r) (j:=j-1) (by omega)
    have t:=(position hr p).2
    rwa [hp,show before r+(j-1)+1=before r+j by omega] at t
  refine ⟨before r,fun j hj hjm => ?_⟩
  rw [h j hj hjm,h 1 (by decide) hm]
  omega

theorem kimberling_partition_conjectures :
    (∀ m : ℕ,1 < m → Set.Infinite {n : ℕ | 1 ≤ n ∧ a n=m}) ∧
    (∀ m : ℕ,1 ≤ m → ∃ i : ℕ,∀ j : ℕ,1 ≤ j → j ≤ m → f (i+j)=f (i+1)+(j-1)) :=
  ⟨each_length,consecutive_parts⟩

end
end Conjectures.KimberlingParts

theorem OMA.solution : type_of% @OMA.S_oeis_a366105.main :=
  Conjectures.KimberlingParts.kimberling_partition_conjectures
