import OMAReductions.R_oeis_a130012_R1
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-! Finite certificates for Yang's conjecture on sums of distinct positive cubes. -/
namespace CubeFinite
open Finset

def minimum : ℕ → ℕ
  | 0 => 0
  | n+1 => minimum n+(n+1)^3

def mass4 (n : ℕ) := n^2*(n+1)^2

theorem mass4_spec (n : ℕ) : mass4 n=4*minimum n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold mass4 at *
    rw [minimum,Nat.mul_add,←ih]
    ring

theorem card_bound (S : Finset ℕ) (pos : 0 ∉ S) (cap : ℕ) (bound : ∀ x ∈ S,x≤cap) :
    S.card≤cap := by
  have sub : S⊆Icc 1 cap := fun x hx => mem_Icc.mpr ⟨by
    by_contra! h
    have e : x=0 := by omega
    exact pos (e ▸ hx),bound x hx⟩
  simpa using card_le_card sub

theorem min_bound : ∀ n (S : Finset ℕ), S.card=n → 0∉S → minimum n≤∑ x ∈ S,x^3 := by
  intro n
  induction n with
  | zero => intro S _ _;simp [minimum]
  | succ n ih =>
    intro S hs pos
    have ne : S.Nonempty := card_pos.mp (by omega)
    let x:=S.max' ne
    have hx : x∈S := max'_mem _ _
    have nx : n+1≤x := hs ▸ card_bound S pos x (fun y hy => le_max' _ _ hy)
    have hmin:=ih (S.erase x) (by rw [card_erase_of_mem hx,hs];rfl)
      (fun hz => pos (mem_of_mem_erase hz))
    rw [minimum,←Finset.sum_erase_add _ _ hx]
    exact Nat.add_le_add hmin (Nat.pow_le_pow_left nx 3)

def first (r : ℕ) : Finset ℕ := (range r).map ⟨Nat.succ,Nat.succ_injective⟩

theorem first_spec {r x : ℕ} : x ∈ first r ↔ 0<x ∧ x≤r := by
  simp only [first,mem_map,mem_range,Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨y,hy,rfl⟩;omega
  · rintro ⟨h,k⟩;exact ⟨x-1,by omega,by omega⟩

theorem first_sum (r : ℕ) : (∑ x ∈ first r,x^3)=minimum r := by
  have sums (k : ℕ) : (∑ i ∈ range k,(i+1)^3)=minimum k := by
    induction k with
    | zero => simp [minimum]
    | succ k ih => rw [sum_range_succ,ih,minimum]
  simpa [first] using sums r

theorem cap_bound {n cap : ℕ} {S : Finset ℕ} (sc : S.card=n) (pos : 0∉S)
    (bound : ∀ x ∈ S,x≤cap) :
    (∑ x ∈ S,x^3)+minimum (cap-n) ≤ minimum cap := by
  have sub : S ⊆ first cap := by
    intro x hx
    exact first_spec.mpr ⟨Nat.pos_of_ne_zero (fun e => pos (e ▸ hx)),bound x hx⟩
  have rcard : (first cap).card=cap := by simp [first]
  have cnt : (first cap \ S).card=cap-n := by
    have e:=card_sdiff_add_card_eq_card sub
    omega
  have nz : 0∉first cap \ S := fun h => (Nat.lt_irrefl 0) (first_spec.mp (mem_sdiff.mp h).1).1
  have low:=min_bound _ _ cnt nz
  have e:=Finset.sum_sdiff (f:=fun x:ℕ => x^3) sub
  rw [first_sum] at e
  omega

/-- Test consecutive largest elements, stopping when the minimum residual no longer fits. -/
def scan (n t : ℕ) (child : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | len+1, x => if mass4 n+4*x^3≤4*t then child x || scan n t child len (x+1) else false

theorem scan_hit {n t : ℕ} {child : ℕ → Bool} (len x y : ℕ)
    (lo : x≤y) (hi : y<x+len) (fits : mass4 n+4*y^3≤4*t) (ok : child y=true) :
    scan n t child len x=true := by
  induction len generalizing x with
  | zero => omega
  | succ len ih =>
    have here : mass4 n+4*x^3≤4*t := by have := Nat.pow_le_pow_left lo 3;omega
    simp only [scan,if_pos here,Bool.or_eq_true]
    by_cases e : x=y
    · exact Or.inl (e ▸ ok)
    · exact Or.inr (ih (x+1) (by omega) (by omega))

def possible : ℕ → ℕ → ℕ → Bool
  | 0,_,t => decide (t=0)
  | n+1,cap,t =>
    if cap<n+1 ∨ 4*t < mass4 (n+1) ∨ mass4 cap<4*t+mass4 (cap-(n+1)) then false
    else if 4*t=mass4 (n+1) then true
    else scan n t (fun x => possible n (x-1) (t-x^3)) (cap-n) (n+1)

theorem complete : ∀ n (S : Finset ℕ), S.card=n → 0∉S → ∀ cap, (∀ x ∈ S,x≤cap) →
    possible n cap (∑ x ∈ S,x^3)=true := by
  intro n
  induction n with
  | zero =>
    intro S hs _ _ _
    simp [Finset.card_eq_zero.mp hs,possible]
  | succ n ih =>
    intro S hs pos cap hcap
    have nc : n+1≤cap := hs ▸ card_bound S pos cap hcap
    have low := min_bound _ _ hs pos
    have upper := cap_bound hs pos hcap
    have drop : ¬(cap<n+1 ∨ 4*(∑ x ∈ S,x^3) < mass4 (n+1) ∨
        mass4 cap<4*(∑ x ∈ S,x^3)+mass4 (cap-(n+1))) := by simp only [mass4_spec];omega
    rw [possible,if_neg drop]
    split
    · rfl
    · have ne : S.Nonempty := card_pos.mp (by omega)
      let x:=S.max' ne
      have hx : x∈S := max'_mem _ _
      have high : ∀ y ∈ S,y≤x := fun y hy => le_max' _ _ hy
      have nx : n+1≤x := hs ▸ card_bound S pos x high
      let T:=S.erase x
      have tc : T.card=n := by rw [show T=S.erase x from rfl,card_erase_of_mem hx,hs];rfl
      have tp : 0∉T := fun hz => pos (mem_of_mem_erase hz)
      have bT : ∀ y ∈ T,y≤x-1 := by
        intro y hy
        obtain ⟨neq,mem⟩:=mem_erase.mp hy
        have:=high y mem
        omega
      have lower:=min_bound _ _ tc tp
      have sum : (∑ y ∈ S,y^3)=(∑ y ∈ T,y^3)+x^3 := (Finset.sum_erase_add _ _ hx).symm
      apply scan_hit _ _ x nx (by have:=hcap x hx;omega)
      · rw [mass4_spec];omega
      · change possible n (x-1) ((∑ y ∈ S,y^3)-x^3)=true
        rw [sum,Nat.add_sub_cancel]
        exact ih T tc tp _ bT

def Rep (n k : ℕ) := 0<k ∧ ∃ S : Finset ℕ, S.card=n ∧ 0∉S ∧ ∑ x ∈ S,x^3=k^3

noncomputable def least (n : ℕ) := sInf {k | Rep n k}

theorem test_of_rep {n k : ℕ} (rep : Rep n k) : possible n k (k^3)=true := by
  obtain ⟨_,S,hs,h0,sm⟩:=rep
  rw [←sm]
  apply complete n S hs h0
  intro x hx
  have le : x^3≤k^3 := by rw [←sm];exact single_le_sum (fun i _ => Nat.zero_le (i^3)) hx
  exact (Nat.pow_le_pow_iff_left (by decide : 3≠0)).mp le

structure Witness where
  value : ℕ
  initialLength : ℕ
  tail : List ℕ
  deriving Inhabited

def numbers (w : Witness) : Finset ℕ := ((List.range' 1 w.initialLength)++w.tail).toFinset
def verified (n : ℕ) (w : Witness) : Bool := decide
  (0<w.value ∧ (numbers w).card=n ∧ 0∉numbers w ∧ (∑ x ∈ numbers w,x^3)=w.value^3)

theorem verified_rep {n w} (h : verified n w=true) : Rep n w.value := by
  obtain ⟨p,c,z,v⟩:=of_decide_eq_true h
  exact ⟨p,numbers w,c,z,v⟩

def excludes (n k low : ℕ) : Bool :=
  decide (4*(low-1)^3 < mass4 n) && (List.range' low (k-low)).all fun t => !(possible n t (t^3))

theorem comparison {n low : ℕ} {w v : Witness} (a : verified n w=true)
    (b : verified (n+1) v=true) (e : excludes (n+1) w.value low=true) :
    least n≤least (n+1) := by
  have ua : least n≤w.value := Nat.sInf_le (verified_rep a)
  let k:=least (n+1)
  have rb : Rep (n+1) k := Nat.sInf_mem (show {k | Rep (n+1) k}.Nonempty from ⟨_,verified_rep b⟩)
  simp only [excludes,Bool.and_eq_true,decide_eq_true_eq] at e
  obtain ⟨lb,checks⟩:=e
  have lower : low≤k := by
    obtain ⟨_,S,sc,sz,sm⟩:=rb
    have le:=min_bound _ _ sc sz
    rw [sm] at le
    rw [mass4_spec] at lb
    by_contra! h
    have:=Nat.pow_le_pow_left (show k≤low-1 by omega) 3
    omega
  apply ua.trans
  change w.value≤k
  by_contra! h
  have mem : k∈List.range' low (w.value-low) := List.mem_range'_1.mpr ⟨lower,by omega⟩
  have chk:=List.all_eq_true.mp checks k mem
  change (!(possible (n+1) k (k^3)))=true at chk
  simp [test_of_rep rb] at chk

def witnesses : List Witness := [
  ⟨9,1,[3,4,5,8]⟩,
  ⟨13,1,[5,6,7,8,10]⟩,
  ⟨14,0,[2,3,5,7,8,9,10]⟩,
  ⟨16,0,[2,3,4,6,7,8,9,13]⟩,
  ⟨18,2,[4,5,6,7,10,11,14]⟩,
  ⟨19,2,[5,6,7,8,9,10,12,13]⟩,
  ⟨21,3,[5,6,7,8,9,12,13,15]⟩,
  ⟨22,1,[3,4,5,6,7,8,9,11,12,13,15]⟩,
  ⟨24,3,[5,6,7,9,10,11,12,13,14,15]⟩,
  ⟨27,1,[3,4,5,6,8,9,10,11,12,13,14,16,17]⟩,
  ⟨28,12,[16,17,19]⟩,
  ⟨31,10,[12,13,16,17,18,20]⟩,
  ⟨33,9,[12,13,14,15,16,17,19,20]⟩,
  ⟨36,3,[5,6,7,8,9,10,11,13,14,15,16,18,19,20,21]⟩,
  ⟨38,3,[5,6,7,8,9,10,12,13,14,15,16,17,18,19,20,23]⟩,
  ⟨40,0,[3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22]⟩,
  ⟨42,6,[8,9,10,11,12,13,14,15,16,17,18,19,20,22,27]⟩,
  ⟨44,2,[4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,23,27]⟩,
  ⟨45,20,[24,25,26]⟩,
  ⟨49,15,[17,19,20,21,22,23,24,25,28]⟩,
  ⟨52,21,[23,24,28,34]⟩,
  ⟨56,12,[14,16,17,18,19,20,21,23,24,25,26,27,28,30]⟩,
  ⟨58,4,[6,7,8,9,10,11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,28,29,31]⟩,
  ⟨59,3,[5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,31,32]⟩,
  ⟨62,9,[11,12,13,14,15,16,17,18,19,20,21,22,23,24,26,27,28,29,31,33]⟩,
  ⟨63,24,[26,27,28,29,31,36]⟩,
  ⟨67,20,[22,23,24,25,26,27,29,30,31,34,36]⟩,
  ⟨69,17,[19,20,21,22,23,24,25,26,27,28,29,30,33,34,35]⟩,
  ⟨71,27,[30,31,32,33,35,36]⟩,
  ⟨75,26,[28,29,30,32,33,36,37,39]⟩,
  ⟨79,4,[6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,22,23,24,25,26,27,28,29,30,31,32,33,34,35,37,38]⟩,
  ⟨79,31,[34,35,37,38,39]⟩,
  ⟨83,8,[10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,38,42]⟩,
  ⟨87,14,[16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,37,38,39,41,42]⟩,
  ⟨89,27,[29,30,31,32,33,34,35,36,39,40,41,45]⟩,
  ⟨92,31,[33,34,35,36,37,39,41,44,47]⟩,
  ⟨95,6,[8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,36,37,38,39,40,41,42,44]⟩,
  ⟨99,0,[2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,46]⟩,
  ⟨102,22,[24,25,26,27,28,29,30,31,32,33,34,35,36,38,39,41,42,43,44,46,48]⟩,
  ⟨105,23,[25,26,27,28,29,30,31,32,33,34,35,36,37,40,41,42,43,44,45,47,48]⟩,
  ⟨107,33,[35,36,37,38,39,40,41,42,43,47,50,52]⟩,
  ⟨109,21,[23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,46,48,49]⟩,
  ⟨114,30,[32,33,34,35,36,37,38,39,40,41,43,44,47,48,49,51,52]⟩,
  ⟨116,8,[10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,41,42,43,44,45,46,47,48,49,50]⟩,
  ⟨117,44,[46,49,50,51,53]⟩,
  ⟨120,39,[41,42,43,44,45,46,47,48,49,50,55]⟩,
  ⟨126,8,[10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53]⟩,
  ⟨129,33,[35,36,37,38,39,40,41,42,43,44,45,47,48,49,50,51,52,54,61]⟩,
  ⟨131,41,[43,44,45,47,48,49,50,51,52,53,55,59]⟩,
  ⟨135,33,[35,36,37,38,39,40,41,42,43,44,45,46,47,48,51,52,53,54,55,56,58]⟩,
  ⟨138,14,[16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,55,56,57,59]⟩,
  ⟨140,50,[52,53,54,59,60,63]⟩,
  ⟨145,34,[36,37,38,39,40,41,42,43,44,45,46,47,48,49,51,52,53,54,55,57,59,60,62]⟩,
  ⟨147,42,[44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,69]⟩,
  ⟨150,48,[50,51,52,53,54,55,57,59,60,61,66]⟩,
  ⟨153,50,[52,53,54,55,56,57,58,59,62,70]⟩,
  ⟨158,46,[48,50,51,52,53,54,55,56,57,58,59,60,62,63,69]⟩,
  ⟨161,39,[41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,58,59,61,62,64,65,66]⟩,
  ⟨165,54,[56,57,58,59,60,61,66,72,75]⟩,
  ⟨168,45,[47,48,49,50,51,52,53,54,55,56,57,58,60,62,63,64,66,68,70]⟩,
  ⟨170,60,[62,65,67,69,75]⟩,
  ⟨172,64,[66,78]⟩,
  ⟨178,62,[64,68,69,73,81]⟩,
  ⟨180,57,[59,60,61,62,63,64,65,67,68,73,75]⟩,
  ⟨184,51,[53,54,55,56,57,58,59,60,61,62,63,64,65,67,68,70,73,75]⟩,
  ⟨188,63,[65,66,70,71,75,76,77]⟩,
  ⟨191,60,[62,63,64,65,67,68,69,70,72,75,80]⟩,
  ⟨194,60,[62,63,64,65,66,67,68,69,72,73,75,80]⟩,
  ⟨198,12,[14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,72,73,74,75]⟩,
  ⟨201,43,[45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,73,74,75,77]⟩,
  ⟨204,59,[61,62,63,64,65,66,67,68,69,70,71,72,73,74,79,80]⟩,
  ⟨208,70,[72,75,76,77,78,87]⟩,
  ⟨213,21,[23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,75,76,78,80,81]⟩,
  ⟨215,63,[65,66,67,68,69,70,71,72,73,74,75,76,78,83,84]⟩,
  ⟨219,67,[69,70,71,72,73,75,77,78,79,80,83,84]⟩,
  ⟨224,48,[50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,73,74,76,77,78,79,80,81,82,83]⟩,
  ⟨227,62,[64,65,66,67,68,69,70,71,72,74,75,76,77,79,80,81,82,83,87]⟩,
  ⟨231,66,[68,69,70,71,72,73,74,75,76,77,79,80,81,85,89,91]⟩,
  ⟨232,77,[79,80,81,84,87,88]⟩,
  ⟨237,76,[79,80,81,82,84,86,89,90]⟩,
  ⟨242,74,[76,77,79,80,81,82,83,84,86,94,95]⟩,
  ⟨245,75,[77,78,79,81,82,83,84,86,87,89,97]⟩,
  ⟨249,65,[67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,84,87,88,89,90,92]⟩,
  ⟨252,82,[84,86,87,88,90,104]⟩,
  ⟨257,77,[79,80,81,82,83,84,85,86,90,91,98,101]⟩,
  ⟨260,75,[77,78,79,80,81,82,83,84,86,88,89,91,92,94,96]⟩,
  ⟨265,43,[45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,95,96,97]⟩,
  ⟨268,76,[78,79,80,81,83,84,85,86,87,88,89,91,92,94,97,98]⟩,
  ⟨272,80,[82,83,84,85,87,89,91,92,93,95,96,97,98]⟩,
  ⟨275,82,[84,85,86,89,90,91,92,93,94,95,96,101]⟩,
  ⟨278,85,[87,88,89,90,92,94,95,96,99,101]⟩,
  ⟨283,85,[87,88,89,93,94,95,96,97,98,100,101]⟩,
  ⟨288,75,[77,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,97,98,102,103]⟩,
  ⟨291,64,[66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,95,96,97,99,102,104]⟩,
  ⟨295,77,[79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,97,98,99,101,102,109]⟩,
  ⟨299,76,[78,79,80,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,101,102,104]⟩,
  ⟨303,90,[92,93,94,95,96,100,103,104,106,107,108]⟩,
  ⟨306,94,[96,98,99,101,102,103,110,112]⟩,
  ⟨310,88,[90,91,92,93,94,95,96,98,99,100,102,103,104,108,111]⟩,
  ⟨314,90,[92,94,95,96,97,98,100,101,102,103,104,106,107,108]⟩,
  ⟨319,55,[57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,105,108,109,110]⟩,
  ⟨323,85,[87,88,89,91,92,93,94,95,96,98,99,100,101,102,103,104,105,106,107,108,110]⟩,
  ⟨326,96,[98,99,101,104,105,106,107,108,109,111,112]⟩]

def lows : List ℕ := [8,10,11,13,15,17,19,21,23,25,27,29,31,34,36,38,41,43,45,48,50,53,55,58,61,63,66,69,71,74,77,80,82,85,88,91,94,97,100,103,106,109,112,115,118,121,124,127,131,134,137,140,144,147,150,153,157,160,163,167,170,174,177,181,184,187,191,194,198,202,205,209,212,216,219,223,227,230,234,238,241,245,249,253,256,260,264,268,272,275,279,283,287,291,295,299,303,307,311,315,319,322]

def witness (n : ℕ) := witnesses[n-5]?.getD default

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem finite_checks : (List.range 102).all (fun i =>
  let n:=i+5
  verified n (witness n) && verified (n+1) (witness (n+1)) && excludes (n+1) (witness n).value (lows[i]?.getD 0))=true := by
  decide +kernel

theorem monotone_to_107 (n : ℕ) (lo : 5≤n) (hi : n<107) : least n≤least (n+1) := by
  have c:=List.all_eq_true.mp finite_checks (n-5) (List.mem_range.mpr (by omega))
  simp only [show n-5+5=n by omega,Bool.and_eq_true] at c
  exact comparison c.1.1 c.1.2 c.2


end CubeFinite

theorem OMA.solution : OMA.R_oeis_a130012_R1.H1 := CubeFinite.monotone_to_107
