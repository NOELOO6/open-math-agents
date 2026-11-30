import OMAReductions.R_oeis_a117351_R1_H1_R1
import Mathlib
/-!
A counterexample to A117351 would yield a strictly convex sequence of primes
asymptotic to n squared, hence a counterexample to Erdős–Graham problem 455.
The proof constructs that sequence; whether any such sequence exists is open.
The underlying existence argument credits i-kacba's LeftToSolve note 649034.
-/
namespace PrimeArray
open OMA.S_oeis_a117351
def base (n : ℕ) := n*(n+1)/2
theorem base_succ (n : ℕ) : base (n+1) = base n+(n+1) := by
  unfold base
  rw [show (n+1)*(n+1+1)=n*(n+1)+(n+1)*2 by ring,Nat.add_mul_div_right _ _ (by decide : 0 < 2)]
theorem base_mono : Monotone base := monotone_nat_of_le_succ fun n => by rw [base_succ];omega
theorem base_ge (n : ℕ) : n ≤ base n := by
  induction n with
  | zero => decide
  | succ n ih => rw [base_succ];omega
theorem position_bounds (r c : ℕ) : base (r+c) ≤ position r c ∧ position r c < base (r+c+1) := by
  rw [base_succ]
  change base (r+c) ≤ base (r+c)+_ ∧ base (r+c)+_ < _
  split <;> omega
theorem before {i j r c : ℕ} (lt : i+j < r+c) : position i j < position r c :=
  (position_bounds i j).2.trans_le ((base_mono lt).trans (position_bounds r c).1)
theorem position_injective {r c i j : ℕ} (he : position r c=position i j) : r=i ∧ c=j := by
  have hs : r+c=i+j := by
    rcases lt_trichotomy (r+c) (i+j) with h|h|h
    · exact False.elim ((before h).ne he)
    · exact h
    · exact False.elim ((before h).ne he.symm)
  unfold position at he
  simp only [hs] at he
  split at he <;> omega

abbrev ArrayFn := ℕ → ℕ → ℕ
noncomputable def pick (t : ℕ) : ArrayFn :=
  Nat.strongRecOn t (fun t rec r c =>
    sInf {m | Eligible (fun i j => if h : position i j < t then rec _ h i j else 0) r c m})

noncomputable def arr (r c : ℕ) := pick (position r c) r c

theorem eligible_congr {A B : ArrayFn} {r c : ℕ}
    (he : ∀ i j, position i j < position r c → A i j=B i j) (m : ℕ) :
    Eligible A r c m ↔ Eligible B r c m := by
  have er : (Finset.range c).sum (A r)=(Finset.range c).sum (B r) :=
    Finset.sum_congr rfl (fun j h => he r j (before (by have := Finset.mem_range.mp h;omega)))
  have ec : (Finset.range r).sum (fun i => A i c)=(Finset.range r).sum (fun i => B i c) :=
    Finset.sum_congr rfl (fun i h => he i c (before (by have := Finset.mem_range.mp h;omega)))
  simp only [Eligible,er,ec]
  constructor <;> rintro ⟨hm,hf,hr,hc⟩
  · exact ⟨hm,fun i j hl => (he i j hl) ▸ hf i j hl,hr,hc⟩
  · exact ⟨hm,fun i j hl => (he i j hl).symm ▸ hf i j hl,hr,hc⟩

theorem greedy_eq (r c : ℕ) : arr r c=sInf {m | Eligible arr r c m} := by
  unfold arr pick
  rw [Nat.strongRecOn_eq]
  congr 1
  ext m
  apply eligible_congr
  intro i j hl
  simp [hl]

theorem greedy_at {r c : ℕ} (h : ∃ m, Eligible arr r c m) :
    IsLeast {m | Eligible arr r c m} (arr r c) := by
  rw [greedy_eq]
  exact ⟨Nat.sInf_mem h,fun _ h => Nat.sInf_le h⟩

end PrimeArray

namespace PrimeArray
open OMA.S_oeis_a117351 Finset

/-- A prime gap of prescribed length arbitrarily far out, by the factorial construction. -/
theorem prime_gap (N d : ℕ) : ∃ a b : ℕ, N < a ∧ a.Prime ∧ a+d < b ∧ b.Prime ∧
    ∀ u, a < u → u < b → ¬u.Prime := by
  classical
  obtain ⟨p,hp,hp'⟩ := Nat.exists_infinite_primes (N+1)
  let L := (p+d+3).factorial
  have hL : p+d+3 ≤ L := Nat.self_le_factorial _
  have nop (w : ℕ) (h1 : L+2 ≤ w) (h2 : w ≤ L+d+2) : ¬w.Prime := by
    let t := w-L
    have ht : 2 ≤ t := by dsimp [t];omega
    have hle : t ≤ p+d+3 := by dsimp [t];omega
    have dvd : t ∣ L := Nat.dvd_factorial (by omega) hle
    have eq : w=L+t := by dsimp [t];omega
    have divw : t∣w := eq ▸ dvd_add dvd (dvd_refl t)
    intro pw
    rcases (Nat.dvd_prime pw).mp divw with e|e <;> omega
  let ps := (range (L+2)).filter Nat.Prime
  have pm : p∈ps := mem_filter.mpr ⟨mem_range.mpr (by omega),hp'⟩
  let a := ps.max' ⟨p,pm⟩
  have ha : a∈ps := max'_mem _ _
  have pa : p ≤ a := le_max' _ _ pm
  obtain ⟨la,ap⟩ := mem_filter.mp ha
  have al : a < L+2 := mem_range.mp la
  have ex : ∃ x : ℕ, L+d+2 < x ∧ x.Prime := by
    obtain ⟨x,hx,hp⟩ := Nat.exists_infinite_primes (L+d+3)
    exact ⟨x,by omega,hp⟩
  let b := Nat.find ex
  obtain ⟨bl,bp⟩ := Nat.find_spec ex
  change L+d+2 < b at bl
  refine ⟨a,b,by omega,ap,by omega,bp,?_⟩
  intro u hu hub hup
  by_cases hsmall : u < L+2
  · have hm : u∈ps := mem_filter.mpr ⟨mem_range.mpr hsmall,hup⟩
    exact (Nat.not_le_of_lt hu) (le_max' _ _ hm)
  by_cases hmid : u ≤ L+d+2
  · exact nop u (by omega) hmid hup
  · exact (Nat.not_le_of_lt hub) (Nat.find_min' ex ⟨by omega,hup⟩)

/-- Distinct prefix sums admit arbitrarily large prime-row, composite-column choices. -/
theorem shifted_candidate (R C N : ℕ) (h : R ≠ C) : ∃ m : ℕ,
    N < m ∧ (R+m).Prime ∧ 2 ≤ C+m ∧ ¬(C+m).Prime := by
  obtain ⟨a,b,lo,pa,gap,pb,hole⟩ := prime_gap (N+R+C+3) (R+C+1)
  by_cases e : R < C
  · refine ⟨a-R,by omega,?_,by omega,hole _ (by omega) (by omega)⟩
    rwa [show R+(a-R)=a by omega]
  · refine ⟨b-R,by omega,?_,by omega,hole _ (by omega) (by omega)⟩
    rwa [show R+(b-R)=b by omega]

def row (A : ArrayFn) (r c : ℕ) := (range c).sum (A r)
def col (A : ArrayFn) (r c : ℕ) := (range r).sum (fun i => A i c)

/-- At any cell, values from preceding positions are bounded. -/
theorem bound_past (A : ArrayFn) (r c : ℕ) : ∃ N, ∀ i j,
    position i j < position r c → A i j ≤ N := by
  let f := range (position r c+1)
  refine ⟨(f ×ˢ f).sup (fun z => A z.1 z.2),?_⟩
  intro i j lt
  have h := (base_ge (i+j)).trans (position_bounds i j).1
  exact le_sup (f:=fun z : ℕ × ℕ => A z.1 z.2)
    (mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩ : (i,j)∈f ×ˢ f)

theorem extend_at (A : ArrayFn) (r c : ℕ) :
    (∃ m, Eligible A r c m) ↔ (r=0 ∨ c=0 ∨ row A r c ≠ col A r c) := by
  classical
  obtain ⟨N,hN⟩ := bound_past A r c
  constructor
  · rintro ⟨m,_,_,hrow,hcol⟩
    by_cases hr : r=0
    · exact Or.inl hr
    by_cases hc : c=0
    · exact Or.inr (Or.inl hc)
    refine Or.inr (Or.inr ?_)
    intro eq
    have hp : (row A r c+m).Prime := hrow (by omega)
    rw [eq] at hp
    exact (hcol (by omega)).2 hp
  · rintro (rfl|rfl|neq)
    · obtain ⟨p,hp,pp⟩ := Nat.exists_infinite_primes (N+row A 0 c+1)
      refine ⟨p-row A 0 c,by omega,fun i j lt => ?_,fun _ => ?_,by omega⟩
      · have := hN i j lt;omega
      · change (row A 0 c+(p-row A 0 c)).Prime
        rwa [show row A 0 c+(p-row A 0 c)=p by omega]
    · let C := col A r 0
      let m := C+2*(N+2)
      refine ⟨m,by dsimp [m];omega,fun i j lt => ?_,by omega,fun _ => ?_⟩
      · have := hN i j lt;dsimp [m];omega
      · change 2 ≤ C+m ∧ ¬(C+m).Prime
        have h : C+m=2*(C+N+2) := by dsimp [m];ring
        rw [h]
        exact ⟨by omega,by simp [Nat.prime_mul_iff]⟩
    · obtain ⟨m,hm,hp,big,hc⟩ := shifted_candidate _ _ N neq
      exact ⟨m,by omega,fun i j h => by have := hN i j h;omega,fun _ => hp,fun _ => ⟨big,hc⟩⟩

end PrimeArray

namespace PrimeArray
open OMA.S_oeis_a117351 Finset
def GoodAt (A : ArrayFn) (r c : ℕ) := Eligible A r c (A r c)
def Past (A : ArrayFn) (t : ℕ) := ∀ r c, position r c < t → GoodAt A r c

theorem distinct {A : ArrayFn} {t : ℕ} (all : Past A t) {i j r c : ℕ}
    (hij : position i j < t) (hrc : position r c < t) (he : A i j=A r c) :
    i=r ∧ j=c := by
  rcases lt_trichotomy (position i j) (position r c) with e|e|e
  · exact False.elim ((all _ _ hrc).2.1 i j e he)
  · exact position_injective e
  · exact False.elim ((all _ _ hij).2.1 r c e he.symm)

theorem row_succ (A : ArrayFn) (i j : ℕ) : row A i (j+1)=row A i j + A i j := Finset.sum_range_succ ..
theorem col_succ (A : ArrayFn) (i j : ℕ) : col A (i+1) j=col A i j+A i j := Finset.sum_range_succ ..

theorem row_prime {A : ArrayFn} {t r c : ℕ} (all : Past A t)
    (past : position r (c+1) < t) : (row A r (c+2)).Prime ∧ row A r (c+2)%2=1 := by
  have hp : (row A r (c+1)+A r (c+1)).Prime := (all _ _ past).2.2.1 (by omega)
  rw [←row_succ] at hp
  refine ⟨hp,(hp.eq_two_or_odd).resolve_left ?_⟩
  have cur := (all _ _ past).1
  have hp0 : position r 0 < t := (before (show r+0 < r+(c+1) by omega)).trans past
  have first := (all _ _ hp0).1
  have low : A r 0 ≤ row A r (c+1) :=
    single_le_sum (f:=A r) (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega : 0 < c+1))
  have diff : A r 0 ≠ A r (c+1) := by
    intro e
    obtain ⟨_,h⟩ := distinct all hp0 past e;omega
  rw [row_succ];omega

theorem odd_column {A : ArrayFn} {t r c : ℕ} (all : Past A t)
    (past : position r c < t) (odd : A r c%2=1) : c ≤ 1 := by
  by_contra! h
  obtain ⟨j,rfl⟩ : ∃ j,c=j+2 := ⟨c-2,by omega⟩
  have prev : position r (j+1) < t := (before (show r+(j+1) < r+(j+2) by omega)).trans past
  have h1 := (row_prime all prev).2
  have h2 := (row_prime (c:=j+1) all past).2
  rw [show j+1+2=(j+2)+1 by omega,row_succ] at h2
  omega

theorem unique_odd {A : ArrayFn} {t r j k : ℕ} (all : Past A t)
    (hj : position r j < t) (hk : position r k < t)
    (oj : A r j%2=1) (ok : A r k%2=1) : j=k := by
  have bj := odd_column all hj oj
  have bk := odd_column all hk ok
  by_contra neq
  have both : A r 0%2=1 ∧ A r 1%2=1 ∧ position r 1 < t := by
    interval_cases j <;> interval_cases k <;> simp_all
  have sum := (row_prime (c:=0) all both.2.2).2
  simp [row,Finset.sum_range_succ] at sum
  omega

theorem lower_sum (xs : Finset ℕ) (pos : ∀ x∈xs, 0 < x) :
    xs.card*(xs.card+1) ≤ 2*∑ x ∈ xs,x := by
  induction xs using Finset.strongInductionOn
  rename_i s ih
  by_cases emp : s.Nonempty
  · let m := s.max' emp
    have hm : m∈s := max'_mem _ _
    have sub : s ⊆ Icc 1 m := fun x hx => mem_Icc.mpr ⟨pos x hx,le_max' _ _ hx⟩
    have le : s.card ≤ m := by simpa using card_le_card sub
    have old := ih (s.erase m) (erase_ssubset hm) (fun x hx => pos x (mem_of_mem_erase hx))
    have cards : (s.erase m).card+1=s.card := card_erase_add_one hm
    have sums := sum_erase_add (s:=s) (fun x : ℕ => x) hm
    rw [←cards] at le ⊢
    nlinarith
  · rw [not_nonempty_iff_eq_empty.mp emp];simp

theorem col_lower {A : ArrayFn} {r c t : ℕ} (all : Past A t)
    (prior : ∀ i < r, position i c < t) : r*(r+1) ≤ 2*col A r c := by
  let f := fun i => A i c
  have inj : Set.InjOn f (range r) := by
    intro i hi j hj he
    exact (distinct all (prior i (mem_range.mp hi)) (prior j (mem_range.mp hj)) he).1
  have he := lower_sum ((range r).image f) (by
    intro x hx;obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact (all _ _ (prior i (mem_range.mp hi))).1)
  rwa [card_image_of_injOn inj,card_range,sum_image (fun i hi j hj e => inj hi hj e)] at he

end PrimeArray

namespace PrimeArray
open OMA.S_oeis_a117351 Finset

def oddRep (A : ArrayFn) (i : ℕ) := if A i 0%2=1 then A i 0 else A i 1

theorem odd_eq_rep {A : ArrayFn} {t i j : ℕ} (all : Past A t) (past : position i j < t)
    (odd : A i j%2=1) : A i j=oddRep A i := by
  have hc := odd_column all past odd
  interval_cases j
  · simp [oddRep,odd]
  · have z : position i 0 < t := (before (show i + 0  <  i + 1 by omega)).trans past
    have ne : A i 0%2 ≠ 1 := fun eq => by have := unique_odd all z past eq odd;omega
    simp [oddRep,ne]

private def start (C : ℕ) := if C%3=0 then 3 else if C%3=1 then 5 else 1

theorem cheap {r t : ℕ} (big : 2 ≤ r) (all : Past arr t) (incl : position r 0 ≤ t) :
    arr r 0 ≤ 6*r+5 := by
  classical
  let C := col arr r 0
  let val := fun j => start C+6*j
  have sd : 1 ≤ start C ∧ start C ≤ 5 ∧ start C%2=1 ∧ (C+start C)%3=0 := by
    unfold start
    split
    · omega
    · split <;> omega
  let S := (range r).image (oddRep arr)
  let B := (range (r+1)).image val
  have bs : B.card=r+1 := by
    change ((range (r+1)).image val).card=_
    rw [card_image_of_injective _ (by intro i j h;dsimp [val] at h;omega),card_range]
  have ss : S.card ≤ r := by simpa [S] using (card_image_le (s:=range r) (f:=oddRep arr))
  obtain ⟨m,hm,hn⟩ := exists_mem_notMem_of_card_lt_card (s:=S) (t:=B) (by omega)
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
  have jlt := mem_range.mp hj
  have odd : val j%2=1 := by dsimp [val];omega
  have fm : ∀ i k, position i k < position r 0 → arr i k ≠ val j := by
    intro i k hl e
    have ilt : i < r := by
      by_contra! inge
      by_cases eq : i+k=r
      · have ir : i=r := by omega
        have kz : k=0 := by omega
        subst i;subst k;omega
      · have := before (r:=i) (c:=k) (i:=r) (j:=0) (by omega)
        omega
    have got := odd_eq_rep all (lt_of_lt_of_le hl incl) (e ▸ odd)
    exact hn (mem_image.mpr ⟨i,mem_range.mpr ilt,got.symm.trans e⟩)
  have p0 (i : ℕ) (hi : i < r) : position i 0 < t := (before (by omega : i+0 < r+0)).trans_le incl
  have low := col_lower all p0
  change r*(r+1) ≤ 2*C at low
  have C3 : 3 ≤ C := by nlinarith
  have dvd : 3 ∣ C+val j := Nat.dvd_of_mod_eq_zero (by dsimp [val];omega)
  have composite : ¬(C+val j).Prime := by
    intro hp
    rcases (Nat.dvd_prime hp).mp dvd with e|e <;> dsimp [val] at * <;> omega
  have cand : Eligible arr r 0 (val j) :=
    ⟨by dsimp [val];omega,fm,by omega,fun _ => ⟨by change 2 ≤ C+val j; dsimp [val];omega,composite⟩⟩
  rw [greedy_eq]
  exact (Nat.sInf_le cand).trans (by dsimp [val];omega)

end PrimeArray

namespace PrimeArray.Prefix
open OMA.S_oeis_a117351
def coords : Array (ℕ × ℕ) := #[(0,0),(0,1),(1,0),(2,0),(1,1),(0,2),(0,3),(1,2),(2,1),(3,0),(4,0),(3,1),(2,2),(1,3),(0,4),(0,5),(1,4),(2,3),(3,2),(4,1),(5,0)]
def vals : Array ℕ := #[1,2,3,4,8,10,6,12,15,7,5,24,18,14,22,20,16,30,28,26,13]
def coord (i : ℕ) := coords.getD i (0,0)
def raw (i : ℕ) := vals.getD i 0
def tab (r c : ℕ) := raw (position r c)
theorem rank (i : Fin 21) : position (coord i).1 (coord i).2 = i := by
  revert i; decide +kernel

abbrev cand (i : ℕ) (x : ℕ) : Prop :=
  0 < x ∧ (∀ j : Fin i, raw j ≠ x) ∧
  (0 < (coord i).2 → (row tab (coord i).1 (coord i).2+x).Prime) ∧
  (0 < (coord i).1 → 2 ≤ col tab (coord i).1 (coord i).2+x ∧ ¬(col tab (coord i).1 (coord i).2+x).Prime)

theorem eligible (i : Fin 21) (x : ℕ) :
    Eligible tab (coord i).1 (coord i).2 x ↔ cand i x := by
  constructor
  · rintro ⟨pos,fresh,hr,hc⟩
    refine ⟨pos,fun j => ?_,hr,hc⟩
    let k : Fin 21 := ⟨j,lt_trans j.isLt i.isLt⟩
    have pr := rank k
    have hi := rank i
    have e := fresh (coord k).1 (coord k).2 (by rw [pr,hi]; exact j.isLt)
    simpa only [tab,pr] using e
  · rintro ⟨pos,fresh,hr,hc⟩
    refine ⟨pos,fun r c h => ?_,hr,hc⟩
    rw [rank i] at h
    exact fresh ⟨position r c,h⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verify : ∀ i : Fin 21, cand i (raw i) ∧ ∀ x : Fin (raw i), ¬cand i x := by
  decide +kernel

theorem agrees (r c : ℕ) (h : position r c < 21) : arr r c=tab r c := by
  suffices H : ∀ n, ∀ r c, position r c=n → n < 21 → arr r c=tab r c from H _ r c rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro r c he hl
    let i : Fin 21 := ⟨n,hl⟩
    have eqc := position_injective (he.trans (rank i).symm)
    have eqset : ∀ x, Eligible arr r c x ↔ Eligible tab r c x := eligible_congr (fun a b e =>
      ih (position a b) (e.trans_eq he) a b rfl (e.trans (he ▸ hl)))
    have ec (x : ℕ) : Eligible arr r c x ↔ cand i x := by
      rw [eqset,eqc.1,eqc.2];exact eligible i x
    have hx := (ec _).mpr (verify i).1
    have least := greedy_at ⟨_,hx⟩
    have ub := least.2 hx
    have lb : raw i ≤ arr r c := by
      by_contra! lt
      exact (verify i).2 ⟨_,lt⟩ ((ec _).mp least.1)
    change arr r c=raw (position r c)
    rw [he]
    exact le_antisymm ub lb

theorem small_separate : ∀ r : Fin 5, 0 < r.val → tab r 0 ≠ col tab r 1 := by
  decide +kernel

theorem small_col {r : ℕ} (pos : 0 < r) (h : r < 5) : arr r 0 ≠ col arr r 1 := by
  have sz (i j : ℕ) (lt : i+j < 6) : position i j < 21 :=
    (position_bounds i j).2.trans_le ((base_mono lt).trans_eq (by decide : base 6=21))
  rw [agrees _ _ (sz _ _ (by omega))]
  have eq : col arr r 1=col tab r 1 := Finset.sum_congr rfl (fun i hi =>
    agrees _ _ (sz _ _ (by have := Finset.mem_range.mp hi;omega)))
  rw [eq]
  exact small_separate ⟨r,h⟩ pos
theorem first_five : col arr 5 1=75 := by
  have eq : col arr 5 1=col tab 5 1 := Finset.sum_congr rfl (fun i hi => agrees i 1
    ((position_bounds i 1).2.trans_le ((base_mono (by have := Finset.mem_range.mp hi;omega : i+1+1 ≤ 6)).trans_eq (by decide : base 6=21))))
  rw [eq];decide +kernel
end PrimeArray.Prefix

namespace PrimeArray
open OMA.S_oeis_a117351
theorem separate {r c : ℕ} (all : Past arr (position r c)) (hr : 0 < r) (hc : 0 < c) :
    row arr r c ≠ col arr r c := by
  by_cases c1 : c=1
  · subst c
    have er : row arr r 1=arr r 0 := by simp [row]
    rw [er]
    by_cases small : r < 5
    · exact Prefix.small_col hr small
    have cheapBound := cheap (r:=r) (by omega) all ((before (by omega : r+0 < r+1)).le)
    by_cases mid : r < 12
    · have mono : col arr 5 1 ≤ col arr r 1 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (by intros;omega)
      rw [Prefix.first_five] at mono
      omega
    obtain ⟨d,hd⟩ : ∃ d, r=12+d := ⟨r-12,by omega⟩
    have cheapBound := cheap (r:=r) (by omega) all ((before (by omega : r+0 < r+1)).le)
    have low := col_lower (r:=r) (c:=1) all
      (fun i hi => before (by omega : i + 1  <  r + 1))
    intro he
    rw [←he,hd] at low
    rw [hd] at cheapBound
    nlinarith [Nat.zero_le (d*d)]
  obtain ⟨j,rfl⟩ : ∃ j, c=j+2 := ⟨c-2,by omega⟩
  have prev : position r (j+1) < position r (j+2) := before (by omega)
  have ⟨hp,ho⟩ := row_prime all prev
  by_cases r1 : r=1
  · subst r
    have prev0 : position 0 (j+2) < position 1 (j+2) := before (by omega)
    have even : arr 0 (j+2)%2 ≠ 1 := fun odd => by have := odd_column all prev0 odd;omega
    intro eq
    rw [eq] at ho
    exact even (by simpa [col] using ho)
  · obtain ⟨i,rfl⟩ : ∃ i,r=i+2 := ⟨r-2,by omega⟩
    have prev0 : position (i+1) (j+2) < position (i+2) (j+2) := before (by omega)
    have notPrime := ((all _ _ prev0).2.2.2 (by omega)).2
    change ¬(col arr (i+1) (j+2)+arr (i+1) (j+2)).Prime at notPrime
    rw [←col_succ] at notPrime
    exact fun eq => notPrime (eq ▸ hp)

theorem admissible : ∀ r c, GoodAt arr r c := by
  suffices H : ∀ n, ∀ r c, position r c=n → GoodAt arr r c from fun r c => H _ r c rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro r c he
    have past : Past arr (position r c) := fun i j h => ih _ (h.trans_eq he) i j rfl
    apply (greedy_at ?_).1
    apply (extend_at _ _ _).2
    by_cases hr : r=0
    · exact Or.inl hr
    by_cases hc : c=0
    · exact Or.inr (Or.inl hc)
    exact Or.inr (Or.inr (separate past (by omega) (by omega)))

theorem least (r c : ℕ) : IsLeast {m | Eligible arr r c m} (arr r c) :=
  greedy_at ⟨_,admissible r c⟩

theorem injective : Function.Injective (fun cell : ℕ × ℕ => arr cell.1 cell.2) := by
  rintro ⟨r,c⟩ ⟨i,j⟩ eq
  have all : Past arr (position r c+position i j+1) := fun a b _ => admissible a b
  obtain ⟨e,f⟩ := distinct all (by omega : position r c < _) (by omega : position i j < _) eq
  exact Prod.ext e f

theorem unique_array {A : ArrayFn} (hA : ∀ r c, IsLeast {m | Eligible A r c m} (A r c)) :
    A=arr := by
  suffices H : ∀ n r c, position r c=n → A r c=arr r c by
    funext r c;exact H _ r c rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro r c he
    have ec := eligible_congr (A:=A) (B:=arr) (r:=r) (c:=c) (fun i j e => ih _ (e.trans_eq he) i j rfl)
    exact le_antisymm ((hA r c).2 ((ec _).mpr (least r c).1)) ((least r c).2 ((ec _).mp (hA r c).1))

end PrimeArray

namespace PrimeArray
open OMA.S_oeis_a117351 Finset

theorem tall (K : ℕ) : ∃ r, K < r ∧ K < arr r 0 := by
  classical
  let f := fun i => arr (K+1+i) 0
  have inj : Function.Injective f := by
    intro a b h
    have he := injective (a₁:=(K+1+a,0)) (a₂:=(K+1+b,0)) h
    have := congrArg Prod.fst he
    dsimp at this;omega
  by_contra! h
  have sub : (range (K+2)).image f ⊆ range (K+1) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    apply mem_range.mpr
    have := h (K+1+i) (by omega)
    dsimp [f];omega
  have cnt := card_le_card sub
  rw [card_image_of_injective _ inj,card_range,card_range] at cnt
  omega

/-- For each prime there is an entire residue class of represented positive integers. -/
theorem represented_class (p : ℕ) (hp : p.Prime) : ∃ a : Fin p,
    ∀ m : ℕ, 0 < m → m%p=a.val → ∃ r c, arr r c=m := by
  classical
  by_contra! miss
  choose v pv rv absent using miss
  let K := max p ((univ : Finset (Fin p)).sup v)
  have vk (a : Fin p) : v a ≤ K := (le_sup (f:=v) (mem_univ a)).trans (le_max_right ..)
  have pk : p ≤ K := le_max_left ..
  obtain ⟨r,hr,large⟩ := tall K
  let C := col arr r 0
  have low := col_lower (A:=arr) (r:=r) (c:=0) (t:=position r 0)
    (fun a b _ => admissible a b) (fun i hi => before (by omega))
  change r*(r+1) ≤ 2*C at low
  have rle : r ≤ C := by
    have rr : 1 ≤ r := by omega
    nlinarith [Nat.mul_le_mul_left r rr]
  let a : Fin p := ⟨(p-C%p)%p,Nat.mod_lt _ hp.pos⟩
  have dv : p ∣ C+v a := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod,rv]
    change (C%p+(p-C%p)%p)%p=0
    have rem := Nat.mod_lt C hp.pos
    by_cases hz : C%p=0
    · simp [hz]
    · rw [Nat.mod_eq_of_lt (by omega : p-C%p < p),Nat.add_sub_of_le rem.le,Nat.mod_self]
  have nonprime : ¬(C+v a).Prime := by
    intro q
    rcases (Nat.dvd_prime q).mp dv with e|e <;> have := hp.two_le <;> omega
  have cand : Eligible arr r 0 (v a) :=
    ⟨pv a,fun i j _ => absent a i j,by omega,fun _ => ⟨by change 2 ≤ C+v a;have := hp.two_le;omega,nonprime⟩⟩
  have le := (least r 0).2 cand
  have := vk a
  omega
end PrimeArray

namespace PrimeArray
open OMA.S_oeis_a117351 Finset Filter

theorem shifted_primes {m : ℕ} (hm : 0 < m) (absent : ∀ i j,arr i j ≠ m) :
    ∃ R, ∀ r ≥ R, (col arr r 0+m).Prime ∧ 3 ≤ col arr r 0 := by
  have inj : Function.Injective (fun i => arr i 0) := by
    intro i j h
    exact congrArg Prod.fst (injective (a₁:=(i,0)) (a₂:=(j,0)) h)
  obtain ⟨K,hK⟩ := eventually_atTop.mp (inj.nat_tendsto_atTop.eventually_gt_atTop m)
  refine ⟨max K 3,fun r hr => ?_⟩
  have big : m < arr r 0 := hK r (by omega)
  have low := col_lower (A:=arr) (r:=r) (c:=0) (t:=position r 0)
    (fun a b _ => admissible a b) (fun i hi => before (by omega))
  have C3 : 3 ≤ col arr r 0 := by
    have : 3 ≤ r := by omega
    nlinarith
  refine ⟨?_,C3⟩
  by_contra nonprime
  have cand : Eligible arr r 0 m :=
    ⟨hm,fun i j _ => absent i j,by omega,fun _ => ⟨by change 2 ≤ col arr r 0+m;omega,nonprime⟩⟩
  exact big.not_ge ((least r 0).2 cand)

theorem small_if_odd_col {r : ℕ} (oddC : col arr r 0%2=1) (C3 : 3 ≤ col arr r 0) :
    arr r 0 ≤ 2*r+1 := by
  classical
  let val := fun j : ℕ => 2*j+1
  let S := (range r).image (oddRep arr)
  let B := (range (r+1)).image val
  have bs : B.card=r+1 := by
    change ((range (r+1)).image val).card=_
    rw [card_image_of_injective _ (by intro i j h;dsimp [val] at h;omega),card_range]
  have ss : S.card ≤ r := by simpa [S] using (card_image_le (s:=range r) (f:=oddRep arr))
  obtain ⟨m,hm,hn⟩ := exists_mem_notMem_of_card_lt_card (s:=S) (t:=B) (by omega)
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
  have jlt := mem_range.mp hj
  have odd : val j%2=1 := by dsimp [val];omega
  have fm : ∀ i k, position i k < position r 0 → arr i k ≠ val j := by
    intro i k hl e
    have ilt : i < r := by
      by_contra! inge
      by_cases eq : i+k=r
      · have ir : i=r := by omega
        have kz : k=0 := by omega
        subst i;subst k;omega
      · have := before (r:=i) (c:=k) (i:=r) (j:=0) (by omega)
        omega
    have past : Past arr (position r 0) := fun a b _ => admissible a b
    have got := odd_eq_rep past hl (e ▸ odd)
    exact hn (mem_image.mpr ⟨i,mem_range.mpr ilt,got.symm.trans e⟩)
  have nc : ¬(col arr r 0+val j).Prime := by
    intro hp
    rcases hp.eq_two_or_odd with h|h <;> omega
  have cand : Eligible arr r 0 (val j) := ⟨by dsimp [val];omega,fm,by omega,
    fun _ => ⟨by change 2 ≤ col arr r 0+val j;omega,nc⟩⟩
  exact ((least r 0).2 cand).trans (by dsimp [val];omega)

theorem no_even_tail (R : ℕ)
    (tail : ∀ r ≥ R, arr r 0%2=0 ∧ arr r 0 ≤ 2*r+1) : False := by
  classical
  let extra := fun j : ℕ => arr 0 (j+2)
  let L := (range (R+2)).sup extra + 1
  let cell (i : ℕ) : ℕ × ℕ := if i < L then (R+i,0) else (0,i-L+2)
  let g (i : ℕ) := arr (cell i).1 (cell i).2
  have bounds {i : ℕ} (hi : i < L+R+2) : g i%2=0 ∧ g i/2 < R+L+1 := by
    by_cases h : i < L
    · obtain ⟨e,ub⟩ := tail (R+i) (by omega)
      simp only [g,cell,if_pos h]
      omega
    · have jlt : i-L < R+2 := by omega
      have ub := le_sup (f:=extra) (mem_range.mpr jlt)
      change arr 0 (i-L+2) ≤ (range (R+2)).sup extra at ub
      have past : Past arr (position 0 (i-L+2)+1) := fun a b _ => admissible a b
      have even : arr 0 (i-L+2)%2 ≠ 1 := fun odd => by
        have := odd_column past (Nat.lt_succ_self _) odd
        omega
      simp only [g,cell,if_neg h]
      dsimp [L] at *;omega
  let f := fun i : ℕ => g i/2
  have inj : Set.InjOn f (range (L+R+2)) := by
    intro i hi j hj e
    have ei := (bounds (mem_range.mp hi)).1
    have ej := (bounds (mem_range.mp hj)).1
    have eq : g i=g j := by change g i/2=g j/2 at e;omega
    have ecell := injective (a₁:=cell i) (a₂:=cell j) eq
    have hx := congrArg Prod.fst ecell
    have hy := congrArg Prod.snd ecell
    dsimp only [cell] at hx hy
    split_ifs at hx hy <;> simp_all <;> try omega
  have sub : (range (L+R+2)).image f ⊆ range (R+L+1) := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact mem_range.mpr (bounds (mem_range.mp hi)).2
  have impossible := card_le_card sub
  rw [card_image_of_injOn inj,card_range,card_range] at impossible
  omega

/-- Every positive even integer occurs in the array. -/
theorem all_even (m : ℕ) (hm : 0 < m) (even : m%2=0) : ∃ r c, arr r c=m := by
  by_contra! absent
  obtain ⟨R,hR⟩ := shifted_primes hm absent
  apply no_even_tail R
  intro r hr
  obtain ⟨hp,hC⟩ := hR r hr
  obtain ⟨hq,hD⟩ := hR (r+1) (by omega)
  have curr := hp.eq_two_or_odd
  have next := hq.eq_two_or_odd
  rw [col_succ] at next hD
  have odd : col arr r 0%2=1 := by omega
  exact ⟨by omega,small_if_odd_col odd hC⟩
end PrimeArray

namespace PrimeArray.Density
open Finset
open scoped BigOperators

def period (s : Finset Nat.Primes) : ℕ := ∏ p ∈ s,p.val
def allowed (s : Finset Nat.Primes) : ℕ := ∏ p ∈ s,(p.val-1)

theorem congr_prod (s : Finset Nat.Primes) {x y : ℕ}
    (h : ∀ p∈s,Nat.ModEq p.val x y) : Nat.ModEq (period s) x y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [period,Nat.modEq_one]
  | @insert a s ha ih =>
    rw [period,prod_insert ha,←Nat.modEq_and_modEq_iff_modEq_mul]
    · exact ⟨h _ (mem_insert_self ..),ih (fun p hp => h _ (mem_insert_of_mem hp))⟩
    · apply Nat.Coprime.prod_right
      intro p hp
      exact (Nat.coprime_primes a.prop p.prop).mpr (fun eq => ha ((Subtype.ext eq) ▸ hp))

theorem count (s : Finset Nat.Primes) (a : (p : Nat.Primes) → Fin p.val)
    (missing : ℕ → Prop) [DecidablePred missing]
    (avoid : ∀ x, missing x → ∀ p : Nat.Primes, x % p.val ≠ (a p).val) (N : ℕ) :
    ((range N).filter missing).card ≤ (N / period s + 1) * allowed s := by
  classical
  let S := (range N).filter missing
  let B (p : s) := {z : Fin p.val.val // z ≠ a p.val}
  let f (x : S) : Fin (N/period s + 1) × ((p : s) → B p) :=
    (⟨x.val/period s,Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp (mem_filter.mp x.property).1).le)⟩,
     fun p => ⟨⟨x.val%p.val.val,Nat.mod_lt _ p.val.prop.pos⟩,fun e =>
       avoid x.val (mem_filter.mp x.property).2 p.val (congrArg Fin.val e)⟩)
  have inj : Function.Injective f := by
    intro x y eq
    have hd := congrArg (fun z => (z.1:ℕ)) eq
    have he := congr_prod s (x:=x.val) (y:=y.val) (fun p hp =>
      by
        change x.val%p.val=y.val%p.val
        exact congrArg (fun z : Fin (N/period s+1) × ((p:s) → B p) => ((z.2 ⟨p,hp⟩).val).val) eq)
    change x.val/period s=y.val/period s at hd
    change x.val%period s=y.val%period s at he
    apply Subtype.ext
    have hx := Nat.mod_add_div x.val (period s)
    have hy := Nat.mod_add_div y.val (period s)
    rw [he,hd,hy] at hx
    exact hx.symm
  have card (p : s) : Fintype.card (B p) = p.val.val-1 := by
    change Fintype.card {z : Fin p.val.val // ¬z=a p.val}=_
    rw [Fintype.card_subtype_compl]
    simp
  have bound := Fintype.card_le_of_injective f inj
  have prodEq := Finset.prod_attach s (fun p : Nat.Primes => p.val-1)
  simpa [S,Fintype.card_prod,Fintype.card_pi,card,prodEq,allowed] using bound
end PrimeArray.Density

namespace PrimeArray.Density
open Finset

theorem harmonic_bound (s : Finset Nat.Primes) :
    (1+∑ p ∈ s, (1:ℝ)/(p.val:ℝ))*(allowed s:ℝ) ≤ (period s:ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [allowed,period]
  | @insert a s ha ih =>
    let U := ∑ p ∈ s, (1:ℝ)/(p.val:ℝ)
    have hU : 0 ≤ U := sum_nonneg (fun p _ => by positivity)
    have hpos : 0 < (a.val:ℝ) := by exact_mod_cast a.prop.pos
    have sub : ((a.val-1:ℕ):ℝ)=(a.val:ℝ)-1 := by
      rw [Nat.cast_sub a.prop.one_lt.le,Nat.cast_one]
    have scalar : (1+((1:ℝ)/a.val+U))*((a.val:ℝ)-1) ≤ (a.val:ℝ)*(1+U) := by
      field_simp
      nlinarith [mul_nonneg hU hpos.le]
    have side := mul_le_mul_of_nonneg_right scalar (Nat.cast_nonneg (α:=ℝ) (allowed s))
    have scaled := mul_le_mul_of_nonneg_left ih hpos.le
    rw [show allowed (insert a s)=(a.val-1)*allowed s by simp [allowed,ha],
        show period (insert a s)=a.val*period s by simp [period,ha],sum_insert ha,
        Nat.cast_mul,Nat.cast_mul,sub]
    change (1+(1/(a.val:ℝ)+U))*(((a.val:ℝ)-1)*_) ≤ _
    rw [←mul_assoc]
    exact side.trans (by simpa only [mul_assoc,U] using scaled)

theorem thin_period (k : ℕ) : ∃ s : Finset Nat.Primes, 2*k*allowed s ≤ period s := by
  classical
  obtain ⟨s,hs⟩ : ∃ s : Finset Nat.Primes, (2*(k:ℝ)) < ∑ p ∈ s,(1:ℝ)/p.val := by
    by_contra! bounded
    exact Nat.Primes.not_summable_one_div (summable_of_sum_le (fun p => by positivity) bounded)
  have bound := harmonic_bound s
  have hs' : (2*(k:ℝ)) ≤ 1+∑ p ∈ s,(1:ℝ)/p.val := by linarith
  have result := (mul_le_mul_of_nonneg_right hs' (Nat.cast_nonneg (α:=ℝ) (allowed s))).trans bound
  exact ⟨s,by exact_mod_cast result⟩

theorem zero_density (a : (p : Nat.Primes) → Fin p.val) (missing : ℕ → Prop)
    [DecidablePred missing] (avoid : ∀ x, missing x → ∀ p : Nat.Primes, x%p.val ≠ (a p).val)
    (k : ℕ) : ∃ N, ∀ n ≥ N, k*((range n).filter missing).card ≤ n := by
  obtain ⟨s,hs⟩ := thin_period k
  refine ⟨period s,fun n hn => ?_⟩
  let q := n/period s
  have pos : 0 < period s := prod_pos (fun p _ => p.prop.pos)
  have one : 1 ≤ q := (Nat.le_div_iff_mul_le pos).mpr (by simpa using hn)
  have base := count s a missing avoid n
  calc k*((range n).filter missing).card
    _ ≤ k*((q+1)*allowed s) := Nat.mul_le_mul_left _ base
    _ ≤ k*((q+q)*allowed s) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    _ = q*(2*k*allowed s) := by ring
    _ ≤ q*period s := Nat.mul_le_mul_left _ hs
    _ ≤ n := Nat.div_mul_le_self ..
end PrimeArray.Density

namespace PrimeArray
open OMA.S_oeis_a117351 Finset Filter

theorem col_bound (r : ℕ) : col arr r 0 ≤ 6*r^2+10*r := by
  induction r with
  | zero => simp [col]
  | succ r ih =>
    rw [col_succ]
    by_cases h : 2 ≤ r
    · have hi := cheap (r:=r) (t:=position r 0) h (fun i j _ => admissible i j) le_rfl
      nlinarith
    · interval_cases r <;> rw [Prefix.agrees (h:=by decide)] <;> norm_num [Prefix.tab,Prefix.raw,Prefix.vals,position,col,Finset.sum_range_succ] at * <;> omega

theorem increasing_first {r : ℕ} (rpos : 3 ≤ r) (C : col arr r 0%2=0)
    (next : arr (r+1) 0%2=0) : arr r 0 < arr (r+1) 0 := by
  let m := arr (r+1) 0
  have hm : 0 < m := (admissible (r+1) 0).1
  have later : position r 0 < position (r+1) 0 := before (by omega)
  have fresh := (admissible (r+1) 0).2.1
  have low := col_lower (r:=r) (c:=0) (t:=position r 0) (A:=arr)
    (fun i j _ => admissible i j) (fun i hi => before (by omega))
  have big : 3 ≤ col arr r 0 := by nlinarith
  have comp : ¬(col arr r 0+m).Prime := by
    intro hp
    have h := hp.eq_two_or_odd
    change m%2=0 at next
    omega
  have cand : Eligible arr r 0 m := ⟨hm,fun i j h => fresh _ _ (h.trans later),by omega,
    fun _ => ⟨by change 2 ≤ col arr r 0+m;omega,comp⟩⟩
  exact lt_of_le_of_ne ((least r 0).2 cand) (fresh r 0 later)

theorem convex_witness {m : ℕ} (hm : 0 < m) (missing : ∀ r c,arr r c ≠ m) :
    ∃ q : ℕ→ℕ, StrictMono q ∧ (∀ n, (q n).Prime ∧ q (n+1)-q n < q (n+2)-q (n+1)) ∧
      ∃ N, ∀ n ≥ N, q n ≤ 45*n^2 := by
  obtain ⟨R,hR⟩ := shifted_primes hm missing
  let T := max R 3
  let q := fun n => col arr (T+n) 0+m
  have odd : m%2=1 := by
    by_contra! bad
    obtain ⟨i,j,e⟩ := all_even m hm (by omega)
    exact missing i j e
  have prime (n : ℕ) := (hR (T+n) (by dsimp [T];omega)).1
  have even (n : ℕ) : col arr (T+n) 0%2=0 := by
    have big := (hR (T+n) (by dsimp [T];omega)).2
    have := (prime n).eq_two_or_odd
    omega
  have ediff (n : ℕ) : arr (T+n) 0%2=0 := by
    have b := even (n+1)
    rw [←Nat.add_assoc,col_succ] at b
    have := even n
    omega
  have step (n : ℕ) : q (n+1)=q n+arr (T+n) 0 := by
    dsimp [q]
    rw [←Nat.add_assoc,col_succ];omega
  refine ⟨q,strictMono_nat_of_lt_succ (fun n => ?_),fun n => ⟨prime n,?_⟩,max (max T m) 1,?_⟩
  · have pos := (admissible (T+n) 0).1
    rw [step];omega
  · have h := increasing_first (r:=T+n) (by dsimp [T];omega) (even n)
      (by simpa only [Nat.add_assoc] using ediff (n+1))
    rw [step (n+1),step n,←Nat.add_assoc T n 1]
    omega
  · intro n hn
    have a : T+n ≤ 2*n := by omega
    have sq := Nat.pow_le_pow_left a 2
    have cb := col_bound (T+n)
    change col arr (T+n) 0+m ≤ 45*n^2
    have nn : n ≤ n^2 := by nlinarith [Nat.mul_le_mul_left n (show 1 ≤ n by omega)]
    have mn : m ≤ n := by omega
    nlinarith

/-- Erdős–Graham problem 455 implies the full permutation conjecture A117351. -/
theorem of_erdos455 (grow : ∀ q : ℕ→ℕ, StrictMono q →
    (∀ n, (q n).Prime ∧ q (n+2)-q (n+1) ≥ q (n+1)-q n) →
    Tendsto (fun n : ℕ => (q n : ℝ)/n^2) atTop atTop) :
    ∀ m : ℕ, 0 < m → ∃ i j, arr i j=m := by
  intro m hm
  by_contra! absent
  obtain ⟨q,mono,hq,N,hN⟩ := convex_witness hm absent
  have inf := grow q mono (fun n => ⟨(hq n).1,(hq n).2.le⟩)
  obtain ⟨L,hL⟩ := eventually_atTop.mp (inf.eventually_gt_atTop 45)
  let n := max 1 (max L N)
  have high := hL n (by dsimp [n];omega)
  have low := hN n (by dsimp [n];omega)
  have pos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by dsimp [n];omega)
  have high' := (lt_div_iff₀ (sq_pos_of_pos pos)).mp high
  exact (not_lt_of_ge (by exact_mod_cast low : (q n:ℝ) ≤ 45*(n:ℝ)^2)) high'
end PrimeArray

namespace PrimeArray
open OMA.S_oeis_a117351 Finset Filter

/-- A uniform sieve for translated intervals beyond the interval length. -/
theorem translated_bound (k : ℕ) : ∃ E, ∀ n ≥ E, ∀ C > n,
    k*((range n).filter (fun x => (C+x).Prime)).card ≤ n := by
  classical
  obtain ⟨s,hs⟩ := Density.thin_period k
  refine ⟨Density.period s,fun n hn C hC => ?_⟩
  let hit := fun x => x < n ∧ (C+x).Prime
  let a (p : Nat.Primes) : Fin p.val := if h : n < p.val then ⟨n,h⟩ else
    ⟨(p.val-C%p.val)%p.val,Nat.mod_lt _ p.prop.pos⟩
  have avoid (x : ℕ) (hx : hit x) (p : Nat.Primes) : x%p.val ≠ (a p).val := by
    obtain ⟨lt,prime⟩ := hx
    unfold a
    split_ifs with h
    · simp only [Nat.mod_eq_of_lt (lt.trans h)]
      omega
    · intro e
      have rem := Nat.mod_lt C p.prop.pos
      have dv : p.val ∣ C+x := by
        apply Nat.dvd_of_mod_eq_zero
        rw [Nat.add_mod,e]
        by_cases hz : C%p.val=0
        · simp [hz]
        · simp only [Nat.mod_eq_of_lt (by omega : p.val-C%p.val < p.val),
             Nat.add_sub_of_le rem.le,Nat.mod_self]
      rcases (Nat.dvd_prime prime).mp dv with eq|eq
      · have := p.prop.two_le;omega
      · omega
  have cnt := @Density.count s a hit (fun x => inferInstance) avoid n
  have filters : (range n).filter hit=(range n).filter (fun x => (C+x).Prime) := by ext x;simp [hit]
  rw [filters] at cnt
  let q := n/Density.period s
  have pos : 0 < Density.period s := prod_pos (fun p _ => p.prop.pos)
  have one : 1 ≤ q := (Nat.le_div_iff_mul_le pos).mpr (by simpa using hn)
  calc k*((range n).filter (fun x => (C+x).Prime)).card
    _ ≤ k*((q+1)*Density.allowed s) := Nat.mul_le_mul_left _ cnt
    _ ≤ k*((q+q)*Density.allowed s) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    _ = q*(2*k*Density.allowed s) := by ring
    _ ≤ q*Density.period s := Nat.mul_le_mul_left _ hs
    _ ≤ n := Nat.div_mul_le_self ..

theorem odd_or_prime (r : ℕ) (r3 : 3 ≤ r) :
    arr r 0/2 ≤ r+((range (arr r 0)).filter (fun x => (col arr r 0+x).Prime)).card := by
  classical
  let e := arr r 0
  let C := col arr r 0
  let B := (range (e/2)).image (fun j => 2*j+1)
  let S := (range r).image (oddRep arr)
  let P := (range e).filter (fun x => (C+x).Prime)
  have bs : B.card=e/2 := by
    dsimp [B]
    rw [card_image_of_injective _ (by intro i j h;dsimp at h;omega),card_range]
  have ss : S.card ≤ r := by simpa [S] using (card_image_le (s:=range r) (f:=oddRep arr))
  have sub : B⊆S∪P := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    have jl := mem_range.mp hj
    have lt : 2*j+1 < e := by omega
    by_cases used : ∃ i k, position i k < position r 0 ∧ arr i k=2*j+1
    · obtain ⟨i,k,hl,eq⟩ := used
      have ilt : i < r := by
        by_contra! inge
        by_cases eq : i+k=r
        · have ir : i=r := by omega
          have kz : k=0 := by omega
          subst i;subst k;omega
        · have := before (r:=i) (c:=k) (i:=r) (j:=0) (by omega)
          omega
      have all : Past arr (position r 0) := fun a b _ => admissible a b
      have rep := odd_eq_rep all hl (by rw [eq];omega)
      exact mem_union_left _ (mem_image.mpr ⟨i,mem_range.mpr ilt,rep.symm.trans eq⟩)
    · apply mem_union_right
      apply mem_filter.mpr
      refine ⟨mem_range.mpr lt,?_⟩
      by_contra! nonprime
      have cand : Eligible arr r 0 (2*j+1) := ⟨by omega,
        fun i k hl eq => used ⟨i,k,hl,eq⟩,by omega,fun _ => ⟨?_,nonprime⟩⟩
      · exact lt.not_ge ((least r 0).2 cand)
      · change 2 ≤ col arr r 0+(2*j+1)
        have low := col_lower (r:=r) (c:=0) (t:=position r 0) (A:=arr)
          (fun i k _ => admissible i k) (fun i hi => before (by omega))
        nlinarith
  have cnt := (card_le_card sub).trans (card_union_le S P)
  rw [bs] at cnt
  exact cnt.trans (Nat.add_le_add_right ss _)

theorem first_column_rate (k : ℕ) : ∃ R, ∀ r ≥ R, k*arr r 0 ≤ (2*k+1)*r := by
  obtain ⟨E,hE⟩ := translated_bound (32*k)
  have inj : Function.Injective (fun r => arr r 0) := by
    intro r s eq;exact congrArg Prod.fst (injective (a₁:=(r,0)) (a₂:=(s,0)) eq)
  obtain ⟨L,hL⟩ := eventually_atTop.mp (inj.nat_tendsto_atTop.eventually_gt_atTop E)
  refine ⟨max (max L 20) (2*k),fun r hr => ?_⟩
  have r20 : 20 ≤ r := by omega
  have kr : 2*k ≤ r := by omega
  have eE := hL r (by omega)
  have cheapB := cheap (r:=r) (t:=position r 0) (by omega) (fun i j _ => admissible i j) le_rfl
  have low := col_lower (r:=r) (c:=0) (t:=position r 0) (A:=arr)
    (fun i j _ => admissible i j) (fun i hi => before (by omega))
  have ec : arr r 0 < col arr r 0 := by
    nlinarith [Nat.mul_le_mul_left r r20]
  have hb := hE (arr r 0) eE.le (col arr r 0) ec
  have odd := odd_or_prime r (by omega)
  have factor := Nat.mul_le_mul_left (2*k) odd
  have ea : arr r 0 ≤ 2*(arr r 0/2)+1 := by omega
  have mult := Nat.mul_le_mul_left k ea
  nlinarith
end PrimeArray

namespace PrimeArray
open OMA.S_oeis_a117351
theorem quadratic_upper (k : ℕ) : ∃ R D,∀ n ≥ R,
    (2*k)*col arr n 0 ≤ (2*k+1)*n^2+D := by
  obtain ⟨R,hR⟩ := first_column_rate k
  refine ⟨R,2*k*col arr R 0,?_⟩
  intro n hn
  induction n,hn using Nat.le_induction with
  | base => omega
  | succ n hn ih =>
    have e := hR n hn
    rw [col_succ]
    nlinarith

/-- In any counterexample, the associated strictly convex prime sequence has q(n)/n² → 1. -/
theorem sharp_witness {m : ℕ} (hm : 0 < m) (missing : ∀ r c, arr r c ≠ m) :
    ∃ q : ℕ→ℕ, StrictMono q ∧ (∀ n, (q n).Prime ∧ q (n+1)-q n < q (n+2)-q (n+1)) ∧
    ∀ k : ℕ, ∃ L,∀ n ≥ L, k*n^2 ≤ (k+1)*q n ∧ k*q n ≤ (k+1)*n^2 := by
  obtain ⟨R,hR⟩ := shifted_primes hm missing
  let T := max R 3
  let q := fun n => col arr (T+n) 0+m
  have odd : m%2=1 := by
    by_contra! bad
    obtain ⟨i,j,e⟩ := all_even m hm (by omega)
    exact missing i j e
  have prime (n : ℕ) := (hR (T+n) (by dsimp [T];omega)).1
  have even (n : ℕ) : col arr (T+n) 0%2=0 := by
    have big := (hR (T+n) (by dsimp [T];omega)).2
    have := (prime n).eq_two_or_odd
    omega
  have ediff (n : ℕ) : arr (T+n) 0%2=0 := by
    have b := even (n+1)
    rw [←Nat.add_assoc,col_succ] at b
    have := even n
    omega
  have step (n : ℕ) : q (n+1)=q n+arr (T+n) 0 := by
    dsimp [q]
    rw [←Nat.add_assoc,col_succ];omega
  have dstep (n : ℕ) : arr (T+n) 0+2 ≤ arr (T+(n+1)) 0 := by
    have h := increasing_first (r:=T+n) (by dsimp [T];omega) (even n)
      (by simpa only [Nat.add_assoc] using ediff (n+1))
    rw [Nat.add_assoc] at h
    have := ediff n
    have := ediff (n+1)
    omega
  have dlow (n : ℕ) : 2*n ≤ arr (T+n) 0 := by
    induction n with
    | zero => omega
    | succ n ih => have := dstep n;omega
  have qlow (n : ℕ) : n^2 ≤ q n+n := by
    induction n with
    | zero => simp
    | succ n ih => rw [step];nlinarith [dlow n]
  refine ⟨q,strictMono_nat_of_lt_succ (fun n => ?_),fun n => ⟨prime n,?_⟩,?_⟩
  · have pos := (admissible (T+n) 0).1
    rw [step];omega
  · rw [step (n+1),step n]
    have := dstep n
    omega
  · intro k
    obtain ⟨K,D,h⟩ := quadratic_upper k
    let a := 2*(2*k+1)*T
    let b := (2*k+1)*T^2+D+2*k*m
    refine ⟨max (max (max K (k+1)) (2*a)) (2*b+1),fun n hn => ?_⟩
    have kn : k+1 ≤ n := by omega
    have an : 2*a ≤ n := by omega
    have bn : 2*b ≤ n := by omega
    have npos : 1 ≤ n := by omega
    have n2 : n ≤ n^2 := by nlinarith [Nat.mul_le_mul_left n npos]
    have upper := h (T+n) (by omega)
    have alow := Nat.mul_le_mul_right n an
    have bl : 2*b ≤ n^2 := bn.trans n2
    have absorb : a*n+b ≤ n^2 := by nlinarith
    have kk := Nat.mul_le_mul_right n kn
    have low := Nat.mul_le_mul_left (k+1) (qlow n)
    constructor
    · nlinarith
    · dsimp [q,a,b] at absorb ⊢
      nlinarith
end PrimeArray

theorem OMA.solution : OMA.R_oeis_a117351_R1_H1_R1.H2 := by
  rintro A greedy ⟨m,hm,absent⟩
  obtain rfl := PrimeArray.unique_array greedy
  exact PrimeArray.sharp_witness hm absent
