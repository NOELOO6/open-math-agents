import OMAStatements.S_oeis_a395160
import Mathlib.Data.Nat.Find
import Mathlib.Data.Finset.Image
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Push
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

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

/-! # Nonnegative changes in clipped staircase widths

Write a positive integer as v times its odd part u, with v a power of
two. Pair the odd divisor d with c = u/d. If one marks an even-length
partition, its partner marks a shorter odd-length partition with at
least the same smallest part. Cancellation works at every height t.
-/

namespace Conjectures.DivisorStaircase
open Finset

def partWidth (t : ℕ) (p : ℕ×ℕ) : ℤ := if t<p.2 then turnSign p.1 else 0
def factorWidth (t d b : ℕ) := partWidth t (decode (d,b))
def width (n t : ℕ) := ∑ p∈counted n, partWidth t p
def changeWidth (m t : ℕ) := ∑ d∈m.divisors.filter Odd, factorWidth t d (m/d)

theorem width_sum (n t : ℕ) : width n t=∑ m∈Icc 1 n, changeWidth m t := by
  unfold width changeWidth
  rw [sum_odd_factors n _ (fun q => partWidth t (decode q)),factors_by_total]
  · rfl
  · intro k a hk ha
    rw [(enc_props hk ha).2.2.2.1]

theorem width_term {t d b : ℕ} (o : Odd d) :
    factorWidth t d b =
      if d<2*b then (if t<(2*b-d+1)/2 then 1 else 0)
      else (if t<(d-2*b+1)/2 then -1 else 0) := by
  have he : Even (2*b) := ⟨b,by omega⟩
  by_cases h : d<2*b <;> simp [factorWidth,partWidth,decode,h,turnSign,o.neg_one_pow,he.neg_one_pow]

theorem width_pair {t v d c : ℕ} (hv : 0<v) (hd : Odd d) (hc : Odd c) :
    0≤factorWidth t d (v*c)+factorWidth t c (v*d) := by
  wlog hdc : d≤c generalizing d c
  · rw [add_comm]; exact this hc hd (by omega)
  have dp : 0<d := by have := Nat.odd_iff.mp hd; omega
  have cp : 0<c := by omega
  have d' := Nat.le_mul_of_pos_left d hv
  have c' := Nat.le_mul_of_pos_left c hv
  rw [width_term hd,width_term hc,if_pos (show d<2*(v*c) by omega)]
  by_cases h : c<2*(v*d)
  · rw [if_pos h]; split <;> split <;> omega
  · rw [if_neg h]; split <;> split <;> omega

theorem width_change_nonneg (m t : ℕ) : 0≤changeWidth m t := by
  by_cases hz : m=0
  · simp [changeWidth,hz]
  obtain ⟨s,u,uo,hm⟩ := Nat.exists_eq_two_pow_mul_odd hz
  let v := 2^s
  have hv : 0<v := by dsimp [v]; positivity
  change m=v*u at hm
  have up : 0<u := by have := Nat.odd_iff.mp uo; omega
  have divs : m.divisors.filter Odd=u.divisors := by
    ext d
    rw [mem_filter,Nat.mem_divisors,Nat.mem_divisors]
    constructor
    · rintro ⟨⟨h,_⟩,o⟩
      rw [hm] at h
      exact ⟨(o.coprime_two_right.pow_right s).dvd_of_dvd_mul_left h,up.ne'⟩
    · rintro ⟨h,_⟩
      exact ⟨⟨hm ▸ dvd_mul_of_dvd_right h v,hz⟩,uo.of_dvd_nat h⟩
  have mdiv {d : ℕ} (hd : d∈u.divisors) : m/d=v*(u/d) := by
    have h := (Nat.mem_divisors.mp hd).1
    obtain ⟨c,e⟩ := h
    have dp : 0<d := Nat.pos_of_dvd_of_pos ⟨c,e⟩ up
    rw [hm,e,Nat.mul_div_cancel_left _ dp,show v*(d*c)=d*(v*c) by ring,
      Nat.mul_div_cancel_left _ dp]
  let W := fun d => factorWidth t d (v*(u/d))
  have w : changeWidth m t=∑ d∈u.divisors,W d := by
    rw [changeWidth,divs]
    exact sum_congr rfl fun d hd => congrArg (factorWidth t d) (mdiv hd)
  rw [w]
  have hsum : 0≤∑ d∈u.divisors, (W d+W (u/d)) := by
    apply sum_nonneg
    intro d hd
    have dv := (Nat.mem_divisors.mp hd).1
    have ho := uo.of_dvd_nat dv
    have qo := uo.of_dvd_nat (Nat.div_dvd_of_dvd dv)
    have eq : u/(u/d)=d := Nat.div_div_self dv up.ne'
    unfold W
    rw [eq]
    exact width_pair hv ho qo
  rw [sum_add_distrib,Nat.sum_div_divisors] at hsum
  change 0≤(∑ d∈u.divisors,W d)+(∑ d∈u.divisors,W d) at hsum
  omega

theorem width_mono (n t : ℕ) : width n t≤width (n+1) t := by
  rw [width_sum,width_sum,sum_Icc_succ_top (by omega)]
  have := width_change_nonneg (n+1) t
  omega

end Conjectures.DivisorStaircase

/-! # Diagonal coordinates of the symmetric path

Each up or left unit step decreases x−y by one. At a fixed distance
t from the diagonal, the y-coordinate counts the up steps already
taken. Clipping the cumulative counts at t computes this coordinate.
-/

namespace Conjectures.DivisorStaircase
open Finset

def climb (v : Bool) : List ℕ → ℕ → ℕ
  | [],_ => 0
  | d::ds,s => (if v then min d s else 0)+climb (!v) ds (s-d)

def clipped (t : ℕ) : List ℕ → ℤ
  | [] => 0
  | d::ds => ((d+ds.sum-t:ℕ):ℤ)-clipped t ds

theorem climb_clip (ds : List ℕ) (t : ℕ) (v : Bool) :
    (climb v ds (ds.sum-t):ℤ)=if v then clipped t ds else (ds.sum-t:ℕ)-clipped t ds := by
  induction ds generalizing v with
  | nil => cases v <;> simp [climb,clipped]
  | cons d ds ih =>
    have e : d+ds.sum-t-d=ds.sum-t := by omega
    have h : min d (d+ds.sum-t)+(ds.sum-t)=d+ds.sum-t := by omega
    cases v <;> simp only [List.sum_cons,climb,clipped,Bool.false_eq_true,if_false,if_true,
      Bool.not_true,Bool.not_false,e,Nat.cast_add,ih] <;> omega

theorem signed_clip {n k m : ℕ} (hk : 0<k) (he : levels n (k+m)=0) (t : ℕ) :
    turnSign k*clipped t (entries n k m)=
      ∑ j∈range m, turnSign (k+j)*((levels n (k+j)-t:ℕ):ℤ) := by
  induction m generalizing k with
  | zero => simp [entries,clipped]
  | succ m ih =>
    have u : k+(m+1)=k+1+m := by omega
    have e := ih (k:=k+1) (by omega) (u ▸ he)
    have sum := entry_sum (n:=n) (k:=k) (m:=m+1) hk
    rw [he,Nat.add_zero] at sum
    change run n k+(entries n (k+1) m).sum=levels n k at sum
    rw [sum_range_succ']
    simp only [entries,clipped,sum,Nat.add_zero]
    rw [show (∑ j∈range m, turnSign (k+(j+1))*((levels n (k+(j+1))-t:ℕ):ℤ))=
      ∑ j∈range m, turnSign (k+1+j)*((levels n (k+1+j)-t:ℕ):ℤ) by
        apply sum_congr rfl; intro j _; rw [show k+(j+1)=k+1+j by omega],←e,turn_next]
    ring

theorem width_columns (n t : ℕ) :
    width n t=∑ k∈Icc 1 n,turnSign k*((levels n k-t:ℕ):ℤ) := by
  rw [width,sum_counted]
  apply sum_congr rfl
  intro k _
  simp only [partWidth,Prod.fst,Prod.snd]
  rw [←sum_filter]
  have eq : (Icc 1 (levels n k)).filter (fun a => t<a)=Icc (t+1) (levels n k) := by
    ext a; simp only [mem_filter,mem_Icc]; omega
  rw [eq,sum_const,Nat.card_Icc]
  rw [show levels n k+1-(t+1)=levels n k-t by omega]
  simp [nsmul_eq_mul,mul_comm]

def halfRuns (n : ℕ) := entries n 1 (rank n)
def yVertex (n t : ℕ) := climb true (halfRuns n) (n-t)

theorem half_sum (n : ℕ) : (halfRuns n).sum=n := by
  have he : levels n (1+rank n)=0 := level_zero (by omega) (by rw [Nat.add_comm]; exact rank_lt n)
  have s := entry_sum (n:=n) (k:=1) (m:=rank n) (by decide)
  rw [he,Nat.add_zero] at s
  simpa [levels,base,halfRuns] using s

theorem ordinate (n t : ℕ) : (yVertex n t:ℤ)=width n t := by
  have he : levels n (1+rank n)=0 := level_zero (by omega) (by rw [Nat.add_comm]; exact rank_lt n)
  have h := signed_clip (k:=1) (by decide) he t
  rw [show turnSign 1=1 by decide,one_mul,shift_sum (rank n)
    (fun k => turnSign k*((levels n k-t:ℕ):ℤ))] at h
  have a := climb_clip (halfRuns n) t true
  rw [half_sum n,if_pos rfl] at a
  rw [yVertex,a,width_columns]
  change clipped t (entries n 1 (rank n))=_
  rw [h]
  apply sum_subset
  · exact Icc_subset_Icc le_rfl ((le_tri _).trans (rank_le n))
  · intro k hk hn
    have hp := (mem_Icc.mp hk).1
    have notr : ¬k≤rank n := fun h => hn (mem_Icc.mpr ⟨hp,h⟩)
    have hz := level_zero hp (show n<tri k by have := le_rank (n:=n) (k:=k); omega)
    simp [hz]

theorem vertex_nesting (n t : ℕ) : yVertex n t≤yVertex (n+1) t := by
  exact_mod_cast (show (yVertex n t:ℤ)≤(yVertex (n+1) t:ℤ) by
    rw [ordinate,ordinate]; exact width_mono n t)

end Conjectures.DivisorStaircase

/-! # Dyadic fibers lie wholly in a single two-dense divisor block -/
namespace Conjectures.DenseDivisors
open Finset

/- A gap is an adjacent pair of divisors with ratio strictly greater than two. -/
export OMA.S_oeis_a395160 (cuts)

export OMA.S_oeis_a395160 (rank)

export OMA.S_oeis_a395160 (oddDiv)

export OMA.S_oeis_a395160 (scale)

theorem rank_double (n d : ℕ) (hd : d∈n.divisors) : rank n (2*d)=rank n d := by
  unfold rank;congr 2;ext p
  simp only [mem_filter]
  constructor
  · rintro ⟨hp,h⟩
    have hc := (mem_filter.mp hp).2
    rcases hc.2 d hd with hle|hge
    · exact ⟨hp,by omega⟩
    · exact ⟨hp,hge⟩
  · rintro ⟨hp,h⟩;exact ⟨hp,by omega⟩

theorem scaled_mem (n d j : ℕ) (hd : d∈oddDiv n) (hj : j≤n.factorization 2) :
    2^j*d∈n.divisors := by
  have h := mem_filter.mp hd
  have hm := Nat.mem_divisors.mp h.1
  exact Nat.mem_divisors.mpr ⟨(Nat.ordProj_mul_ordCompl_eq_self n 2) ▸
    Nat.mul_dvd_mul (pow_dvd_pow 2 hj) (Nat.dvd_ordCompl_of_dvd_not_dvd hm.1 h.2),hm.2⟩

theorem rank_pow (n d j : ℕ) (hd : d∈oddDiv n) (hj : j≤n.factorization 2) :
    rank n (2^j*d)=rank n d := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',Nat.mul_assoc,rank_double n _ (scaled_mem n d j hd (by omega)),ih (by omega)]

theorem split_divisors (n : ℕ) (hn : n≠0) (f : ℕ → ℕ) :
    (∑ x∈n.divisors,f x)=∑ d∈oddDiv n,∑ j∈range (n.factorization 2+1),f (2^j*d) := by
  rw [←sum_product']
  refine sum_bij' (fun x _ => (x/2^(x.factorization 2),x.factorization 2))
    (fun p _ => 2^p.2*p.1) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    have hd := (Nat.mem_divisors.mp hx).1
    have hp := Nat.pos_of_mem_divisors hx
    change (x/2^(x.factorization 2),x.factorization 2)∈oddDiv n ×ˢ range (n.factorization 2+1)
    unfold oddDiv
    refine mem_product.mpr ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨(Nat.ordCompl_dvd x 2).trans hd,hn⟩,
      Nat.not_dvd_ordCompl Nat.prime_two hp.ne'⟩,mem_range.mpr ?_⟩
    exact Nat.lt_succ_of_le ((Nat.factorization_le_iff_dvd hp.ne' hn).mpr hd 2)
  · rintro ⟨d,j⟩ h;exact scaled_mem n d j (mem_product.mp h).1
      (Nat.le_of_lt_succ (mem_range.mp (mem_product.mp h).2))
  · intro x _;exact Nat.ordProj_mul_ordCompl_eq_self x 2
  · rintro ⟨d,j⟩ h
    have hd := mem_filter.mp (mem_product.mp h).1
    have hp := Nat.pos_of_mem_divisors hd.1
    have ex : (2^j*d).factorization 2=j := by
      rw [Nat.factorization_mul (by positivity) hp.ne',Finsupp.add_apply,Nat.prime_two.factorization_pow,
        Finsupp.single_eq_same,Nat.factorization_eq_zero_of_not_dvd hd.2,Nat.add_zero]
    exact Prod.ext (Nat.ordCompl_pow_mul_of_not_dvd j Nat.prime_two hd.2) ex
  · intro x _;exact congrArg f (Nat.ordProj_mul_ordCompl_eq_self x 2).symm

theorem sum_powers (a : ℕ) : (∑ j∈range (a+1),2^j)=2^(a+1)-1 := by
  induction a with
  | zero => decide
  | succ a ih =>
    rw [sum_range_succ,ih,pow_succ (n:=a+1)]
    have hp : 0<2^(a+1) := by positivity
    omega

theorem block_weight (n : ℕ) (hn : n≠0) (P : ℕ → Prop) [DecidablePred P] :
    (∑ d∈n.divisors,if P (rank n d) then d else 0)=
    scale n*∑ d∈oddDiv n,if P (rank n d) then d else 0 := by
  rw [split_divisors n hn,mul_sum]
  apply sum_congr rfl;intro d hd
  have eqn (j : ℕ) (hj : j∈range (n.factorization 2+1)) : (if P (rank n (2^j*d)) then 2^j*d else 0)=(if P (rank n d) then 2^j*d else 0) := by
    rw [rank_pow n d j hd (Nat.le_of_lt_succ (mem_range.mp hj))]
  rw [sum_congr rfl eqn]
  by_cases h : P (rank n d) <;> simp [h,←sum_mul,sum_powers,scale]

end Conjectures.DenseDivisors

/-! # Complementary divisors reverse the order of two-dense blocks -/
namespace Conjectures.DenseDivisors
open Finset

theorem partner_mem {n d : ℕ} (hd : d∈n.divisors) : n/d∈n.divisors :=
  Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hd).1,(Nat.mem_divisors.mp hd).2⟩

theorem partner_partner {n d : ℕ} (hd : d∈n.divisors) : n/(n/d)=d :=
  Nat.div_div_self (Nat.mem_divisors.mp hd).1 (Nat.mem_divisors.mp hd).2

theorem partner_le {n a b : ℕ} (ha : a∈n.divisors) (hb : b∈n.divisors) :
    n/a≤n/b ↔ b≤a := by
  constructor
  · intro h;simpa [partner_partner ha,partner_partner hb] using
      (Nat.div_le_div_left (a:=n) h (Nat.pos_of_mem_divisors (partner_mem ha)))
  · exact fun h => Nat.div_le_div_left h (Nat.pos_of_mem_divisors hb)

def flipGap (n : ℕ) (p : ℕ×ℕ) := (n/p.2,n/p.1)

theorem flip_mem {n : ℕ} {p : ℕ×ℕ} (hp : p∈cuts n) : flipGap n p∈cuts n := by
  obtain ⟨hm,hg,hadj⟩ := mem_filter.mp hp
  obtain ⟨ha,hb⟩ := mem_product.mp hm
  have a := Nat.mul_div_cancel' (Nat.mem_divisors.mp ha).1
  have b := Nat.mul_div_cancel' (Nat.mem_divisors.mp hb).1
  have hp := Nat.pos_of_mem_divisors (partner_mem hb)
  refine mem_filter.mpr ⟨mem_product.mpr ⟨partner_mem hb,partner_mem ha⟩,?_,?_⟩
  · change 2*(n/p.2)<n/p.1
    have h := Nat.mul_lt_mul_of_pos_right hg hp
    rw [b] at h
    by_contra! hle
    have h' := Nat.mul_le_mul_left p.1 hle
    rw [a] at h';nlinarith only [h,h']
  · intro e he
    rcases hadj (n/e) (partner_mem he) with h|h
    · right
      exact (partner_le ha (partner_mem he)).mpr h |> (fun h => by simpa [flipGap,partner_partner he] using h)
    · left
      exact (partner_le (partner_mem he) hb).mpr h |> (fun h => by simpa [flipGap,partner_partner he] using h)

theorem flip_twice {n : ℕ} {p : ℕ×ℕ} (hp : p∈cuts n) : flipGap n (flipGap n p)=p := by
  obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp hp).1
  exact Prod.ext (partner_partner ha) (partner_partner hb)

export OMA.S_oeis_a395160 (blocks)

theorem rank_partner {n d : ℕ} (hd : d∈n.divisors) : rank n (n/d)+rank n d=blocks n+1 := by
  have h (p : ℕ×ℕ) (hp : p∈cuts n) : (flipGap n p).2≤n/d ↔ ¬p.2≤d := by
    obtain ⟨hm,hg,adj⟩ := mem_filter.mp hp
    rw [flipGap,partner_le (mem_product.mp hm).1 hd]
    have := adj d hd;omega
  have eqn : ((cuts n).filter (fun p => p.2≤n/d)).card=((cuts n).filter (fun p => ¬p.2≤d)).card := by
    symm
    apply card_bij' (fun p _ => flipGap n p) (fun p _ => flipGap n p)
    · intro p hp;have hh := mem_filter.mp hp
      exact mem_filter.mpr ⟨flip_mem hh.1,(h p hh.1).mpr hh.2⟩
    · intro p hp;have hh := mem_filter.mp hp
      refine mem_filter.mpr ⟨flip_mem hh.1,(h _ (flip_mem hh.1)).mp ?_⟩
      rw [flip_twice hh.1];exact hh.2
    · intro p hp;exact flip_twice (mem_filter.mp hp).1
    · intro p hp;exact flip_twice (mem_filter.mp hp).1
  have parts := card_filter_add_card_filter_not (s:=cuts n) (fun p => p.2≤d)
  unfold rank blocks;rw [eqn];omega

end Conjectures.DenseDivisors

/-! # Odd block weights and integral symmetric averages -/
namespace Conjectures.DenseDivisors
open Finset

export OMA.S_oeis_a395160 (oddWeight)

export OMA.S_oeis_a395160 (allWeight)

export OMA.S_oeis_a395160 (other)

export OMA.S_oeis_a395160 (row)

/- Höft's Theorem 3(b) gives this arithmetic characterization of each
area in the symmetric representation of sigma. -/
export OMA.S_oeis_a395160 (symmetricPart)

theorem weight_eq (n k : ℕ) (hn : n≠0) : allWeight n k=scale n*oddWeight n k :=
  block_weight n hn (·=k)

theorem sigma_eq (n : ℕ) (hn : n≠0) : (∑ d∈n.divisors,d)=scale n*∑ d∈oddDiv n,d := by
  simpa using block_weight n hn (fun _ => True)

export OMA.S_oeis_a395160 (oddPart)

theorem odd_partner_mem {n d : ℕ} (hd : d∈oddDiv n) : oddPart n/d∈oddDiv n := by
  have h := mem_filter.mp hd
  have hm := Nat.mem_divisors.mp h.1
  have div := Nat.dvd_ordCompl_of_dvd_not_dvd hm.1 h.2
  have qd := Nat.div_dvd_of_dvd div
  have odd := Nat.not_dvd_ordCompl Nat.prime_two hm.2
  exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨qd.trans (Nat.ordCompl_dvd n 2),hm.2⟩,
    fun he => odd (he.trans qd)⟩

theorem odd_invol {n d : ℕ} (hd : d∈oddDiv n) : oddPart n/(oddPart n/d)=d := by
  obtain ⟨h,ho⟩ := mem_filter.mp hd
  have hm := Nat.mem_divisors.mp h
  exact Nat.div_div_self (Nat.dvd_ordCompl_of_dvd_not_dvd hm.1 ho) (Nat.ordCompl_pos 2 hm.2).ne'

theorem odd_rank {n d : ℕ} (hd : d∈oddDiv n) : rank n (oddPart n/d)+rank n d=blocks n+1 := by
  obtain ⟨hm,ho⟩ := mem_filter.mp hd
  have h := rank_partner hm
  have div := Nat.dvd_ordCompl_of_dvd_not_dvd (Nat.mem_divisors.mp hm).1 ho
  have eqn : n/d=2^(n.factorization 2)*(oddPart n/d) := by
    unfold oddPart;rw [←Nat.mul_div_assoc _ div];exact congrArg (·/d) (Nat.ordProj_mul_ordCompl_eq_self n 2).symm
  rwa [eqn,rank_pow n _ _ (odd_partner_mem hd) le_rfl] at h

theorem odd_block_transfer (n k : ℕ) (hk : k≤blocks n) (f : ℕ → ℕ) :
    (∑ d∈oddDiv n,if rank n d=other n k then f d else 0)=
    ∑ d∈oddDiv n,if rank n d=k then f (oddPart n/d) else 0 := by
  apply sum_bij' (fun d _ => oddPart n/d) (fun d _ => oddPart n/d)
  · exact fun _ h => odd_partner_mem h
  · exact fun _ h => odd_partner_mem h
  · exact fun _ h => odd_invol h
  · exact fun _ h => odd_invol h
  · intro d hd
    have ha := odd_rank hd
    have he : rank n d=other n k ↔ rank n (oddPart n/d)=k := by unfold other;omega
    simp [he,odd_invol hd]

theorem row_integral (n k : ℕ) (hk : k≤blocks n) : ∃ z : ℕ,row n k=(z:ℚ) := by
  let f := fun d => if rank n d=k then (d+oddPart n/d)/2 else 0
  refine ⟨∑ d∈oddDiv n,f d,?_⟩
  have ev : 2*(∑ d∈oddDiv n,f d)=oddWeight n k+oddWeight n (other n k) := by
    rw [oddWeight,oddWeight,odd_block_transfer n k hk (fun d => d),←sum_add_distrib,mul_sum]
    apply sum_congr rfl;intro d hd
    have oh := (mem_filter.mp hd).2
    have ch := (mem_filter.mp (odd_partner_mem hd)).2
    dsimp [f];split <;> omega
  unfold row;exact_mod_cast (show ((oddWeight n k:ℚ)+oddWeight n (other n k))/2=(∑ d∈oddDiv n,f d:ℕ) by
    have hq := congrArg (fun z : ℕ => (z:ℚ)) ev
    push_cast at hq ⊢;linarith)

end Conjectures.DenseDivisors

/-! # Integer diagonal sections of the original consecutive-partition paths -/
namespace Conjectures.DenseDivisors
open Finset

export OMA.S_oeis_a395160 (leftEnd)

export OMA.S_oeis_a395160 (rightEnd)

def band (n d : ℕ) (t : ℤ) : ℤ := if leftEnd n d<2*t ∧ 2*t<rightEnd n d then 1 else 0

theorem quot_pair {n d : ℕ} (hd : d∈oddDiv n) : n/d=2^(n.factorization 2)*(oddPart n/d) := by
  have h := mem_filter.mp hd
  have div := Nat.dvd_ordCompl_of_dvd_not_dvd (Nat.mem_divisors.mp h.1).1 h.2
  unfold oddPart
  rw [←Nat.mul_div_assoc _ div];exact congrArg (·/d) (Nat.ordProj_mul_ordCompl_eq_self n 2).symm

theorem band_ends {n d : ℕ} (hd : d∈oddDiv n) :
    rightEnd n d-leftEnd n d=(scale n:ℤ)*((d:ℤ)+(oddPart n/d:ℕ)) := by
  have h := quot_pair hd
  have c := quot_pair (odd_partner_mem hd)
  rw [odd_invol hd] at c
  have pos : 0<2^(n.factorization 2+1) := by positivity
  unfold scale
  rw [Nat.cast_sub pos]
  simp only [rightEnd,leftEnd,h,c,
    Nat.cast_mul,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,pow_succ]
  ring

theorem band_pos {n d : ℕ} (hd : d∈oddDiv n) : leftEnd n d<rightEnd n d := by
  have dp := Nat.pos_of_mem_divisors (mem_filter.mp hd).1
  have e := band_ends hd
  have sc : 0<scale n := by
    unfold scale;rw [pow_succ]
    have hh : 0<2^(n.factorization 2) := Nat.two_pow_pos _
    omega
  have h : (0:ℤ)<(scale n:ℤ)*((d:ℤ)+(oddPart n/d:ℕ)) := by positivity
  omega

theorem reflect_sum {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    (∑ d∈oddDiv n,f (oddPart n/d))=∑ d∈oddDiv n,f d := by
  apply sum_bij' (fun d _ => oddPart n/d) (fun d _ => oddPart n/d)
  · exact fun _ h => odd_partner_mem h
  · exact fun _ h => odd_partner_mem h
  · exact fun _ h => odd_invol h
  · exact fun _ h => odd_invol h
  · intro _ _;rfl

theorem layer_width (n t : ℕ) :
    (Conjectures.DivisorStaircase.yVertex (n+1) t:ℤ)-Conjectures.DivisorStaircase.yVertex n t=
    ∑ d∈oddDiv (n+1),band (n+1) d t := by
  rw [Conjectures.DivisorStaircase.ordinate,Conjectures.DivisorStaircase.ordinate,
    Conjectures.DivisorStaircase.width_sum,Conjectures.DivisorStaircase.width_sum,
    sum_Icc_succ_top (by omega),add_sub_cancel_left]
  let N := n+1
  have doeq : (N.divisors.filter Odd)=oddDiv N := by ext d;simp only [oddDiv,mem_filter,Nat.odd_iff];constructor <;> rintro ⟨h,a⟩ <;> exact ⟨h,by omega⟩
  change (∑ d∈N.divisors.filter Odd,Conjectures.DivisorStaircase.factorWidth t d (N/d))=_
  rw [doeq]
  let lo := fun d => if leftEnd N d< -2*(t:ℤ) then (1:ℤ) else 0
  let hi := fun d => if 2*(t:ℤ)<leftEnd N d then (1:ℤ) else 0
  have single (d : ℕ) (hd : d∈oddDiv N) : Conjectures.DivisorStaircase.factorWidth t d (N/d)=lo d-hi d := by
    have oh := (mem_filter.mp hd).2
    rw [Conjectures.DivisorStaircase.width_term (Nat.odd_iff.mpr (by omega))]
    dsimp [lo,hi,leftEnd]
    split_ifs <;> omega
  have joint (d : ℕ) (hd : d∈oddDiv N) : band N d t=lo (oddPart N/d)-hi d := by
    have le := band_pos hd
    have odd := (mem_filter.mp hd).2
    have ne : leftEnd N d≠2*(t:ℤ) := by unfold leftEnd;omega
    unfold band lo hi rightEnd at *
    split_ifs <;> omega
  change _=∑ d∈oddDiv N,band N d t
  rw [sum_congr rfl single,sum_congr rfl joint,sum_sub_distrib,sum_sub_distrib,reflect_sum N lo]

theorem band_reflect {n d : ℕ} (hd : d∈oddDiv n) (t : ℤ) :
    band n d (-t)=band n (oddPart n/d) t := by
  unfold band rightEnd;rw [odd_invol hd];split_ifs <;> omega

export OMA.S_oeis_a395160 (cells)

theorem mem_cells (n d : ℕ) (t : ℤ) (hd : d∈oddDiv n) :
    t∈cells n d ↔ leftEnd n d<2*t ∧ 2*t<rightEnd n d := by
  have a := (mem_filter.mp hd).2
  have b := (mem_filter.mp (odd_partner_mem hd)).2
  simp only [cells,mem_Icc,leftEnd,rightEnd];omega

theorem cells_size {n d : ℕ} (hd : d∈oddDiv n) :
    2*((cells n d).card:ℤ)=(scale n:ℤ)*((d:ℤ)+(oddPart n/d:ℕ)) := by
  have h := band_pos hd
  have a := (mem_filter.mp hd).2
  have b := (mem_filter.mp (odd_partner_mem hd)).2
  rw [←band_ends hd,cells,Int.card_Icc]
  simp only [rightEnd,leftEnd] at *;omega

end Conjectures.DenseDivisors

/-! # The breaks between consecutive bands are exactly the divisor gaps -/
namespace Conjectures.DenseDivisors
open Finset

theorem rank_mono (n : ℕ) : Monotone (rank n) := by
  intro a b h
  exact Nat.add_le_add_left (card_le_card (fun _ hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.trans h⟩)) 1

theorem left_mono {n d e : ℕ} (hd : d∈oddDiv n) (h : d<e) : leftEnd n d<leftEnd n e := by
  have hq := Nat.div_le_div_left (a:=n) h.le (Nat.pos_of_mem_divisors (mem_filter.mp hd).1)
  unfold leftEnd;omega

theorem end_comparison {n d e : ℕ} (hd : d∈oddDiv n) (he : e∈oddDiv n) :
    leftEnd n e<rightEnd n d ↔ e<2*(2^(n.factorization 2)*d) := by
  let v := 2^(n.factorization 2)
  let u := oddPart n
  have div {a : ℕ} (ha : a∈oddDiv n) : a∣u :=
    Nat.dvd_ordCompl_of_dvd_not_dvd (Nat.mem_divisors.mp (mem_filter.mp ha).1).1 (mem_filter.mp ha).2
  have dc := Nat.mul_div_cancel' (div hd)
  have ec := Nat.mul_div_cancel' (div he)
  have dp := Nat.pos_of_mem_divisors (mem_filter.mp hd).1
  have fp := Nat.pos_of_mem_divisors (mem_filter.mp (odd_partner_mem he)).1
  have cross : d*(u/d)=e*(u/e) := dc.trans ec.symm
  have fracle : u/d≤2*(v*(u/e)) ↔ e≤2*(v*d) := by
    rw [←mul_le_mul_iff_right₀ dp,cross,show d*(2*(v*(u/e)))=2*(v*d)*(u/e) by ring]
    exact mul_le_mul_iff_left₀ fp
  have rev := quot_pair (odd_partner_mem hd)
  rw [odd_invol hd] at rev
  unfold rightEnd leftEnd
  rw [quot_pair he,rev]
  change (e:ℤ)-2*((v*(u/e):ℕ):ℤ)< -(((u/d:ℕ):ℤ)-2*((v*d:ℕ):ℤ)) ↔ _
  constructor
  · intro h
    by_contra! hn
    have odd := (mem_filter.mp he).2
    have lt : 2*(v*d)<e := by dsimp [v];omega
    have f := mt fracle.mp (not_le.mpr lt)
    change ¬u/d≤2*(v*(u/e)) at f;omega
  · intro h
    have le := fracle.mpr h.le
    change e<2*(v*d) at h
    omega

theorem consecutive_bands {n d e : ℕ} (hd : d∈oddDiv n) (he : e∈oddDiv n)
    (hde : d<e) (adj : ∀ q∈oddDiv n,q≤d ∨ e≤q) :
    rank n d=rank n e ↔ leftEnd n e<rightEnd n d := by
  let v := 2^(n.factorization 2)
  rw [end_comparison hd he]
  have vm := scaled_mem n d (n.factorization 2) hd le_rfl
  have vr := rank_pow n d (n.factorization 2) hd le_rfl
  change rank n (v*d)=rank n d at vr
  have odd := (mem_filter.mp he).2
  constructor
  · intro same
    by_contra! nl
    have gt : 2*(v*d)<e := by dsimp [v];omega
    have cut : (v*d,e)∈cuts n := by
      refine mem_filter.mpr ⟨mem_product.mpr ⟨vm,(mem_filter.mp he).1⟩,gt,?_⟩
      intro x hx
      have pos := Nat.pos_of_mem_divisors hx
      have hm := Nat.mem_divisors.mp hx
      let q := x/2^(x.factorization 2)
      have hq : q∈oddDiv n := mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨(Nat.ordCompl_dvd x 2).trans hm.1,hm.2⟩,
        Nat.not_dvd_ordCompl Nat.prime_two pos.ne'⟩
      have ex : 2^(x.factorization 2)*q=x := Nat.ordProj_mul_ordCompl_eq_self x 2
      rcases adj q hq with le|le
      · left;rw [←ex];exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide)
          ((Nat.factorization_le_iff_dvd pos.ne' hm.2).mpr hm.1 2)) le
      · right;exact le.trans (Nat.le_of_dvd pos (Nat.ordCompl_dvd x 2))
    have incl : (cuts n).filter (fun p => p.2≤d) ⊂ (cuts n).filter (fun p => p.2≤e) := by
      apply ssubset_iff_subset_ne.mpr
      refine ⟨fun _ hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.trans hde.le⟩,?_⟩
      intro eqn
      have mem : (v*d,e)∈(cuts n).filter (fun p => p.2≤e) := mem_filter.mpr ⟨cut,le_rfl⟩
      rw [←eqn] at mem
      exact hde.not_ge (mem_filter.mp mem).2
    have lt := card_lt_card incl;unfold rank at same;omega
  · intro h
    have up := rank_mono n (show e≤2*(v*d) from h.le)
    rw [rank_double n _ vm,vr] at up
    exact le_antisymm (rank_mono n hde.le) up

end Conjectures.DenseDivisors

/-! # The odd-divisor symmetric averages in OEIS A395160 -/
namespace Conjectures.DenseDivisors
open Finset

/- A237271's independent adjacent-divisor algorithm counts odd right
endpoints whose ratio to the preceding divisor is at least two. -/
export OMA.S_oeis_a395160 (regionCount)

theorem count_regions (n : ℕ) : blocks n=regionCount n := by
  unfold blocks regionCount cuts;congr 2;ext p
  simp only [mem_filter]
  constructor
  · rintro ⟨hm,hg,adj⟩
    have hb := (Nat.mem_divisors.mp (mem_product.mp hm).2)
    refine ⟨hm,by omega,by omega,?_,adj⟩
    rintro ⟨t,ht⟩
    have hd : t∣n := (show t∣p.2 from ⟨2,by omega⟩).trans hb.1
    have := adj t (Nat.mem_divisors.mpr ⟨hd,hb.2⟩);omega
  · rintro ⟨hm,_,hg,odd,adj⟩;exact ⟨hm,by omega,adj⟩

theorem part_cells (n k : ℕ) (hk : k≤blocks n) :
    ∑ d∈(oddDiv n).filter (fun d => rank n d=k),((cells n d).card:ℚ)=symmetricPart n k := by
  by_cases hz : n=0
  · subst n;simp [symmetricPart,allWeight,oddDiv]
  have tr := odd_block_transfer n k hk (fun d => d)
  unfold symmetricPart
  rw [weight_eq n k hz,weight_eq n _ hz,oddWeight,oddWeight,tr]
  rw [sum_filter]
  have iden (d : ℕ) (hd : d∈oddDiv n) : (if rank n d=k then ((cells n d).card:ℚ) else 0)=
      (scale n:ℚ)/2*((if rank n d=k then (d:ℚ) else 0)+(if rank n d=k then ((oddPart n/d:ℕ):ℚ) else 0)) := by
    by_cases h : rank n d=k
    · simp only [h,if_true]
      have he : 2*((cells n d).card:ℚ)=(scale n:ℚ)*((d:ℚ)+(oddPart n/d:ℕ)) := by exact_mod_cast cells_size hd
      linarith
    · simp [h]
  rw [sum_congr rfl iden,←mul_sum,sum_add_distrib]
  push_cast;ring

theorem main : ∀ n : ℕ, 0<n →
    blocks n=regionCount n ∧ ∀ k : ℕ, 1≤k → k≤blocks n →
    (∃ z : ℕ,row n k=(z:ℚ)) ∧
    row n k=((oddWeight n k:ℚ)+oddWeight n (regionCount n+1-k))/2 ∧
    row n k=symmetricPart n k/(scale n:ℚ) ∧
    row n k=symmetricPart n k*(∑ d∈oddDiv n,(d:ℚ))/(∑ d∈n.divisors,(d:ℚ)) ∧
    symmetricPart n k=∑ d∈(oddDiv n).filter (fun d => rank n d=k),((cells n d).card:ℚ) := by
  intro n hn
  refine ⟨count_regions n,fun k _ hk => ⟨row_integral n k hk,by rw [←count_regions];rfl,?_,?_,(part_cells n k hk).symm⟩⟩
  · have pos : 0<scale n := by
      unfold scale;rw [pow_succ];have hp := Nat.two_pow_pos (n.factorization 2);omega
    have h : (scale n:ℚ)≠0 := by exact_mod_cast pos.ne'
    rw [row,symmetricPart,weight_eq n k hn.ne',weight_eq n _ hn.ne']
    push_cast;field_simp <;> ring
  · have sigma : 0<∑ d∈n.divisors,d := sum_pos' (fun _ _ => Nat.zero_le _) ⟨1,Nat.one_mem_divisors.mpr hn.ne',by decide⟩
    have sig' : (0:ℚ)<∑ d∈n.divisors,(d:ℚ) := by rw [←Nat.cast_sum];exact_mod_cast sigma
    have e : (∑ d∈n.divisors,(d:ℚ))=scale n*∑ d∈oddDiv n,(d:ℚ) := by
      simpa only [Nat.cast_sum,Nat.cast_mul] using congrArg (fun z : ℕ => (z:ℚ)) (sigma_eq n hn.ne')
    rw [eq_div_iff sig'.ne',e,row,symmetricPart,weight_eq n k hn.ne',weight_eq n _ hn.ne']
    push_cast;ring

end Conjectures.DenseDivisors

theorem OMA.solution : type_of% @OMA.S_oeis_a395160.main := Conjectures.DenseDivisors.main
