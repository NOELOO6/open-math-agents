import OMAStatements.S_mo_474166
import Mathlib

/-!
# Kurkov’s binomial-free vector algorithm computes A329369

Source: https://mathoverflow.net/questions/474166
LeftToSolve translation by Sudharsan Rajendiran. Proof by @NOELOO6.

A sliding truncated binomial transform is invariant under the inner vector update.
The valuation loop supplies exactly the powers of two needed to reassemble the original
integer. A separate well-founded construction realizes the defining recurrence.
-/

namespace OMA.S_mo_474166
open Finset

/-- A truncated binomial transform of the input window beginning at h. -/
def kernel (x : ℕ → ℕ) (m h : ℕ) : ℕ :=
  ∑ i ∈ range (m+1), (m+1).choose i * x (h+i)

@[simp] lemma kernel_zero (x : ℕ → ℕ) (h : ℕ) : kernel x 0 h = x h := by simp [kernel]

/-- Pascal's identity for the transform, with the omitted top coefficient restored. -/
lemma kernel_succ (x : ℕ → ℕ) (m h : ℕ) :
    kernel x (m+1) h = kernel x m h + kernel x m (h+1) + x (h+m+1) := by
  let F := fun i => (m+1).choose i*x (h+i)
  have hh : (∑ i ∈ range (m+1), F (i+1)) + F 0 = kernel x m h + x (h+m+1) := by
    rw [←sum_range_succ',sum_range_succ]
    simp [F,kernel,Nat.add_assoc]
  simp only [F,Nat.choose_zero_right,Nat.add_zero,one_mul] at hh
  unfold kernel
  rw [sum_range_succ' (n:=m+1)]
  have hpas (i : ℕ) : (m+1+1).choose (i+1) = (m+1).choose i + (m+1).choose (i+1) := Nat.choose_succ_succ ..
  simp only [hpas, Nat.choose_zero_right, Nat.add_zero,one_mul,add_mul,Finset.sum_add_distrib]
  unfold kernel at hh
  simp only [show ∀ i, h+1+i=h+(i+1) by omega]
  omega

@[simp] lemma kernel_one (x : ℕ → ℕ) (h : ℕ) :
    kernel x 1 h = x h+2*x (h+1) := by rw [kernel_succ];simp;omega

/-- The quantity stored in the updated row at a given column. -/
def aggregate (v : ℕ → ℕ) (k : ℕ) : ℕ :=
  v 1 + k*v 2 + ∑ s ∈ Icc 3 k, v s

lemma aggregate_two (v : ℕ → ℕ) : aggregate v 2 = v 1+2*v 2 := by simp [aggregate]

lemma aggregate_succ (v : ℕ → ℕ) (k : ℕ) (hk : 2 ≤ k) :
    aggregate v (k+1) = aggregate v k + v 2 + v (k+1) := by
  simp only [aggregate]
  rw [sum_Icc_succ_top (by omega : 3≤k+1)]
  ring

lemma interval_eq (a b : ℕ) : Ico a (b+1)=Icc a b := by
  ext i
  simp only [mem_Ico,mem_Icc]
  omega

lemma inner_update (v3 : ℕ → ℕ) (st : (ℕ → ℕ) × (ℕ → ℕ) × (ℕ → ℕ)) (j k : ℕ)
    (hk : 2≤k) (hj : k+1≤j) :
    (jStep v3 st j).1 (k+1) = aggregate st.2.2 k := by
  simp [jStep,aggregate,show k+1≠1 by omega,show k+1≠2 by omega,show 3≤k+1 by omega,hj,
    interval_eq,show k≠0 by omega]

/-- At inner iteration j the first k slots encode the transform of a sliding input window. -/
theorem inner_invariant (v3 : ℕ → ℕ) (st : (ℕ → ℕ) × (ℕ → ℕ) × (ℕ → ℕ)) (j : ℕ)
    (hj : 2 ≤ j) (hprev : ∀ k, 2≤k → k<j →
      aggregate st.2.2 k = kernel (fun i => v3 (i+1)) (k-1) (j-1-k)) :
    ∀ k, 2 ≤ k → k ≤ j →
      aggregate (jStep v3 st j).1 k = kernel (fun i => v3 (i+1)) (k-1) (j-k) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro _
    rw [aggregate_two]
    simp only [jStep, if_true, show (2:ℕ)≠1 by decide, if_false, Nat.reduceSub, kernel_one]
    rw [show j-2+1+1=j by omega,show j-2+1=j-1 by omega]
  | succ k hk ih =>
    intro hjk
    rw [aggregate_succ _ k hk, ih (by omega), inner_update _ _ _ _ hk hjk,
      hprev k hk (by omega)]
    have ha : k+1-1=(k-1)+1 := by omega
    rw [ha,kernel_succ]
    have hb : j-1-k = j-(k+1) := by omega
    have hc : j-k = j-(k+1)+1 := by omega
    have hd : j-(k+1)+(k-1)+1+1=j := by omega
    rw [hb,hc,hd]
    change _ + v3 j + _ = _
    omega

end OMA.S_mo_474166

namespace OMA.S_mo_474166
open Finset

abbrev VecState := (ℕ → ℕ) × (ℕ → ℕ) × (ℕ → ℕ)

def rows (v3 old : ℕ → ℕ) (A : ℕ) : VecState :=
  (List.range A).foldl (fun s t => jStep v3 s (t+2)) ((fun _ => 0), v3, old)

lemma rows_succ (v3 old : ℕ → ℕ) (A : ℕ) :
    rows v3 old (A+1) = jStep v3 (rows v3 old A) (A+2) := by
  simp [rows,List.range_succ]

lemma rows_valid (v3 old : ℕ → ℕ) (A : ℕ) :
    (∀ k, 2 ≤ k → k ≤ A+1 → aggregate (rows v3 old A).2.2 k =
      kernel (fun i => v3 (i+1)) (k-1) (A+1-k)) ∧
    (∀ k, 1 ≤ k → k ≤ A+1 → (rows v3 old A).2.1 k =
      kernel (fun i => v3 (i+1)) (k-1) 0) := by
  induction A with
  | zero =>
    constructor
    · intro k hk hk'; omega
    · intro k hk hk'
      obtain rfl : k=1 := by omega
      simp [rows]
  | succ A ih =>
    rw [rows_succ]
    have hi := inner_invariant v3 (rows v3 old A) (A+2) (by omega)
      (fun k hk hk' => by simpa [show A+2-1=A+1 by omega] using ih.1 k hk (by omega))
    refine ⟨hi,?_⟩
    intro k hl hu
    by_cases h : k=A+2
    · subst k
      have hh := hi (A+2) (by omega) le_rfl
      change Function.update (rows v3 old A).2.1 (A+2) (aggregate (jStep v3 (rows v3 old A) (A+2)).1 (A+2)) (A+2) = _
      simpa using hh
    · change Function.update (rows v3 old A).2.1 (A+2) _ k = _
      rw [Function.update_of_ne h]
      exact ih.2 k hl (by omega)

lemma kernel_congr {x y : ℕ → ℕ} {m : ℕ} (h : ∀ (i : ℕ), (i ≤ m) → x i = y i) :
    kernel x m 0 = kernel y m 0 := by
  simp only [kernel,Nat.zero_add]
  exact sum_congr rfl fun i hi => by rw [h i (by have := mem_range.mp hi;omega)]

lemma rows_correct (a : ℕ → ℕ) (ha : ∀ m k, a (2^m*(2*k+1)) =
      ∑ i ∈ range (m+1),(m+1).choose i*a (2^i*k))
    (v3 old : ℕ → ℕ) (A b : ℕ) (hv : ∀ i,i≤A → v3 (i+1)=a (2^i*b))
    (j : ℕ) (hj : j≤A) : (rows v3 old A).2.1 (j+1) = a (2^j*(2*b+1)) := by
  rw [(rows_valid v3 old A).2 _ (by omega) (by omega),Nat.add_sub_cancel,ha]
  simpa only [kernel,Nat.zero_add] using (kernel_congr (m:=j) (x:=fun i => v3 (i+1))
    (y:=fun i => a (2^i*b)) (fun i hi => hv i (by omega)))

lemma rows_output (v3 old : ℕ → ℕ) (A : ℕ) (hA : 0<A) :
    (∑ s ∈ Icc 1 (A+1), (rows v3 old A).1 s) + A*(rows v3 old A).1 2 =
      (rows v3 old A).2.1 (A+1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hA.ne'
  rw [rows_succ]
  let v := (jStep v3 (rows v3 old k) (k+2)).1
  change (∑ s ∈ Icc 1 (k+2),v s)+(k+1)*v 2 = Function.update (rows v3 old k).2.1 (k+2) (aggregate v (k+2)) (k+2)
  rw [Function.update_self]
  unfold aggregate
  simp only [←interval_eq]
  rw [sum_eq_sum_Ico_succ_bot (by omega : 1<k+2+1),sum_eq_sum_Ico_succ_bot (by omega : 2<k+2+1)]
  ring

end OMA.S_mo_474166

namespace OMA.S_mo_474166

/-- Reinsert a recorded binary one, undoing a pass of the valuation loop. -/
def grow (N e : ℕ) := 2*N+2^e

lemma odd_node (n : ℕ) (hn : n ≠ 0) : ∃ e b : ℕ, n=2^e*(2*b+1) := by
  obtain ⟨e,m,⟨b,hb⟩,h⟩ := Nat.exists_eq_two_pow_mul_odd hn
  exact ⟨e,b,by simpa [hb,two_mul] using h⟩

lemma node_val (e b : ℕ) : padicValNat 2 (2^e*(2*b+1)) = e := by
  rw [padicValNat.mul (by positivity) (by positivity),padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd (by omega : ¬2 ∣ 2*b+1),Nat.add_zero]

lemma node_next (e b : ℕ) : 2^e*(2*b+1)/2^(e+1)*2^e = 2^e*b := by
  rw [pow_succ,Nat.mul_div_mul_left _ _ (Nat.two_pow_pos _)]
  rw [show (2*b+1)/2=b by omega,Nat.mul_comm]

lemma vals_zero (f : ℕ) : vals f 0 = [] := by cases f <;> simp [vals]

theorem vals_spec (f n : ℕ) (hn : n ≤ f) :
    (vals f n).reverse.foldl grow 0 = n ∧
    (vals f n).Pairwise (· ≤ ·) ∧
    (∀ e ∈ vals f n, padicValNat 2 n ≤ e) := by
  induction f generalizing n with
  | zero =>
    have : n=0 := by omega
    subst n
    simp [vals]
  | succ f ih =>
    by_cases hz : n=0
    · subst n;simp [vals_zero]
    obtain ⟨e,b,rfl⟩ := odd_node n hz
    have hlt : 2^e*b < 2^e*(2*b+1) := Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos _)
    obtain ⟨heval,hsort,hmin⟩ := ih (2^e*b) (by omega)
    have hbound : ∀ k ∈ vals f (2^e*b), e ≤ k := by
      intro k hk
      by_cases hb : b=0
      · simp [hb,vals_zero] at hk
      · have hh := hmin k hk
        rw [padicValNat.mul (by positivity) hb,padicValNat.prime_pow] at hh
        omega
    rw [vals,if_neg hz,node_val,node_next]
    refine ⟨?_,List.pairwise_cons.mpr ⟨hbound,hsort⟩,?_⟩
    · simp [List.reverse_cons,heval,grow];ring
    · intro k hk
      rcases List.mem_cons.mp hk with rfl|ht
      · rfl
      · exact hbound k ht

lemma drop_odd (a : ℕ → ℕ) (ho : ∀ n, a (2*n+1)=a n) (e b : ℕ) :
    a (2^e*(2*b+1)-1) = a (2*b) := by
  induction e with
  | zero => simp
  | succ e ih =>
    have hn : 0<2^e*(2*b+1) := by positivity
    have hh : 2^(e+1)*(2*b+1)-1=2*(2^e*(2*b+1)-1)+1 := by
      rw [show 2^(e+1)*(2*b+1)=2*(2^e*(2*b+1)) by ring];omega
    rw [hh,ho,ih]

end OMA.S_mo_474166

namespace OMA.S_mo_474166
open Finset

def result (e : ℕ) (st : VecState) : ℕ :=
  (∑ s ∈ Icc 1 (e+1),st.1 s)+e*st.1 2

def input (i : ℕ) (st : VecState) : ℕ → ℕ := if i=0 then fun _ => 1 else st.2.1

lemma head_slot (v : List ℕ) (i e : ℕ) (l : List ℕ) (h : v.drop i=e::l) :
    v.getD i 0 = e := by
  have hh := congrArg (fun s : List ℕ => s[0]?) h
  simp only [List.getElem?_drop,Nat.add_zero,List.getElem?_cons_zero] at hh
  simp [List.getD_eq_getElem?_getD,hh]

lemma step_rows (v : List ℕ) (i e : ℕ) (st : VecState) (hg : v.getD i 0=e) :
    iStep v st i =
      let x := input i st
      let r := rows x st.2.2 e
      (r.1,if i+1<v.length then fun j => r.2.1 (j+e-v.getD (i+1) 0) else x,r.2.2) := by
  simp only [iStep,input,rows,hg]

/-- A suffix of the outer loop rebuilds the original integer one binary digit at a time. -/
theorem loop_correct (a : ℕ → ℕ) (ha : ∀ m k, a (2^m*(2*k+1)) =
    ∑ i ∈ range (m+1),(m+1).choose i*a (2^i*k))
    (v : List ℕ) (t : List ℕ) (i e b : ℕ) (st : VecState)
    (hd : v.drop i=e::t) (hs : (e::t).Pairwise (· ≥ ·))
    (hp : ∀ k∈e::t,0<k) (hx : ∀ j,j≤e → input i st (j+1)=a (2^j*b)) :
    result ((e::t).getLastD 0) ((List.range' i (t.length+1)).foldl (iStep v) st) =
      a ((e::t).foldl grow (2^e*b)) := by
  induction t generalizing i e b st with
  | nil =>
    simp only [List.length_nil,List.range'_succ,List.range'_zero,List.foldl_cons,List.foldl_nil,
      List.getLastD_eq_getLast?,List.getLast?_singleton,Option.getD_some]
    rw [step_rows v i e st (head_slot _ _ _ _ hd)]
    dsimp only [result]
    rw [rows_output _ _ e (hp e (by simp)),rows_correct a ha _ _ e b hx _ le_rfl]
    congr 1
    simp [grow];ring
  | cons f t ih =>
    have htail : v.drop (i+1)=f::t := by rw [List.drop_add_one_eq_tail_drop,hd];rfl
    have hlen := congrArg List.length hd
    simp only [List.length_drop,List.length_cons] at hlen
    have hnext : i+1<v.length := by omega
    have hfe : f≤e := (List.pairwise_cons.mp hs).1 f (by simp)
    have hsort := (List.pairwise_cons.mp hs).2
    have hpow : 2^(e-f)*2^f=2^e := by rw [←pow_add, Nat.sub_add_cancel hfe]
    let c := 2^(e-f)*(2*b+1)
    have hc : 2^f*c=grow (2^e*b) e := by
      unfold c grow
      rw [←mul_assoc,Nat.mul_comm (2^f),hpow];ring
    have hv : ∀ j,j≤f → input (i+1) (iStep v st i) (j+1)=a (2^j*c) := by
      intro j hj
      rw [step_rows v i e st (head_slot _ _ _ _ hd)]
      simp only [input, Nat.succ_ne_zero,if_false,hnext,if_true,head_slot _ _ _ _ htail]
      rw [show j+1+e-f=(j+(e-f))+1 by omega]
      change (rows (input i st) st.2.2 e).2.1 ((j+(e-f))+1) = _
      rw [rows_correct a ha (input i st) st.2.2 e b hx (j+(e-f)) (by omega)]
      simp only [c,pow_add,Nat.mul_assoc]
    have hh := ih (i+1) f c (iStep v st i) htail hsort (fun z hz => hp z (by simp [hz])) hv
    rw [hc] at hh
    simpa only [List.length_cons,List.range'_succ,List.foldl_cons,List.getLastD_eq_getLast?,
      List.getLast?_cons_cons] using hh

end OMA.S_mo_474166

namespace OMA.S_mo_474166
open Finset

/-- Kurkov's vector algorithm computes the original binomial recurrence on every input. -/
theorem correct (a : ℕ → ℕ) (h0 : a 0=1) (ha : ∀ m k, a (2^m*(2*k+1)) =
    ∑ i ∈ range (m+1),(m+1).choose i*a (2^i*k)) (n : ℕ) : a n = a1 n := by
  have ho (k : ℕ) : a (2*k+1) = a k := by simpa using ha 0 k
  obtain ⟨d,b,hb⟩ := odd_node (n+1) (by omega)
  have hstrip : a n=a (2*b) := by
    have ht := drop_odd a ho d b
    rwa [←hb,Nat.add_sub_cancel] at ht
  change a n = if (n+1)/2^padicValNat 2 (n+1)-1=0 then 1 else _
  have hn : (n+1)/2^padicValNat 2 (n+1)-1=2*b := by
    rw [hb,node_val,Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
    omega
  simp only [hn]
  by_cases hz : b=0
  · simp [hz,h0] at hstrip ⊢; exact hstrip
  rw [if_neg (by omega),hstrip]
  let N := 2*b
  let v := (vals N N).reverse
  obtain ⟨hrecon,hs,hmin⟩ := vals_spec N N le_rfl
  change a N = result (v.getD (v.length-1) 0)
    ((List.range v.length).foldl (iStep v) ((fun _ => 0),(fun _ => 0),(fun _ => 0)))
  change v.foldl grow 0=N at hrecon
  have hsort : v.Pairwise (· ≥ ·) := List.pairwise_reverse.mpr hs
  have hpos : ∀ z∈v,0<z := by
    intro z hz'
    have hh := hmin z (List.mem_reverse.mp hz')
    change padicValNat 2 (2*b)≤z at hh
    rw [padicValNat.mul (by decide) hz,padicValNat_self] at hh
    omega
  obtain ⟨e,t,hv⟩ : ∃ e t,v=e::t := by
    cases h : v with
    | nil => simp [h,N] at hrecon; omega
    | cons e t => exact ⟨e,t,rfl⟩
  have hfinal : v.getD (v.length-1) 0 = (e::t).getLastD 0 := by
    rw [hv,List.getD_eq_getElem?_getD,List.getLastD_eq_getLast?,List.getLast?_eq_getElem?]
  have hh := loop_correct a ha v t 0 e 0 ((fun _ => 0),(fun _ => 0),(fun _ => 0))
    (by simpa using hv) (by simpa [←hv] using hsort)
    (by simpa [←hv] using hpos) (by intro j _; simp [input,h0])
  rw [hfinal,List.range_eq_range']
  have hlen : v.length=t.length+1 := by simp [hv]
  rw [hlen]
  simpa only [Nat.mul_zero,←hv,hrecon] using hh.symm

/-- A total implementation of the defining binomial recurrence, independent of the vector program. -/
def original (n : ℕ) : ℕ :=
  if n=0 then 1 else
    let m := padicValNat 2 n
    let b := n/2^(m+1)
    ∑ i ∈ range (m+1), (m+1).choose i*(if h : 2^i*b<n then original (2^i*b) else 0)
termination_by n

lemma original_zero : original 0=1 := by rw [original];simp

lemma original_binomial (m k : ℕ) : original (2^m*(2*k+1)) =
    ∑ i ∈ range (m+1),(m+1).choose i*original (2^i*k) := by
  have hp := Nat.two_pow_pos m
  have hb : 2^m*(2*k+1)/2^(m+1)=k := by
    rw [pow_succ,Nat.mul_div_mul_left _ _ hp];omega
  rw [original,if_neg (by positivity),node_val]
  dsimp only
  rw [hb]
  apply sum_congr rfl
  intro i hi
  have he : i≤ m := by have := mem_range.mp hi;omega
  have hlt : 2^i*k < 2^m*(2*k+1) := lt_of_le_of_lt
    (Nat.mul_le_mul_right k (Nat.pow_le_pow_right (by decide) he))
    (Nat.mul_lt_mul_of_pos_left (by omega) hp)
  rw [dif_pos hlt]

theorem original_correct (n : ℕ) : original n = a1 n := correct original original_zero original_binomial n

end OMA.S_mo_474166

theorem OMA.solution : type_of% @OMA.S_mo_474166.main := OMA.S_mo_474166.correct
