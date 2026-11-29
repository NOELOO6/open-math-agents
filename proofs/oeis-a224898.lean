import OMAStatements.S_oeis_a224898
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic
import Mathlib.RingTheory.PowerSeries.Expand

/-! # Generating series for finite fibres of a nonnegative weight

Disjoint unions add the series, Cartesian products multiply them, and
a constant shift multiplies by a monomial. Coefficients count the
actual elements in each fibre.
-/

namespace Conjectures.Graded
open PowerSeries Finset
open scoped PowerSeries
noncomputable section

def series {A : Type*} (w : A → ℕ) : ℤ⟦X⟧ :=
  mk fun n => (Nat.card {x : A // w x=n} : ℤ)

theorem congr_series {A B : Type*} (e : A ≃ B) (w : A → ℕ) (v : B → ℕ)
    (h : ∀ x,w x=v (e x)) : series w=series v := by
  ext n
  simp only [series,coeff_mk]
  exact_mod_cast Nat.card_congr (e.subtypeEquiv (fun x => by rw [← h x]) :
    {x : A // w x=n} ≃ {y : B // v y=n})

def sigmaFiber {I : Type*} {A : I → Type*} (w : ∀ i,A i → ℕ) (n : ℕ) :
    {u : Σ i,A i // w u.1 u.2=n} ≃ (Σ i,{x : A i // w i x=n}) where
  toFun u := ⟨u.1.1,⟨u.1.2,u.2⟩⟩
  invFun u := ⟨⟨u.1,u.2.1⟩,u.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem sigma_series {I : Type*} [Fintype I] {A : I → Type*} (w : ∀ i,A i → ℕ)
    [∀ i n,Finite {x : A i // w i x=n}] :
    series (fun u : Σ i,A i => w u.1 u.2)=∑ i,series (w i) := by
  ext n
  simp only [map_sum,series,coeff_mk]
  rw [Nat.card_congr (sigmaFiber w n),Nat.card_sigma,Nat.cast_sum]

def productFiber {A B : Type*} (w : A → ℕ) (v : B → ℕ) (n : ℕ) :
    {p : A × B // w p.1+v p.2=n} ≃
    (Σ i : Fin (n+1), {a : A // w a=i.val} × {b : B // v b=n-i.val}) where
  toFun p := ⟨⟨w p.1.1,by have := p.2; omega⟩,⟨p.1.1,rfl⟩,⟨p.1.2,by have := p.2; dsimp; omega⟩⟩
  invFun p := ⟨(p.2.1.1,p.2.2.1),by rw [p.2.1.2,p.2.2.2]; have := p.1.isLt; omega⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨i,hi⟩,⟨a,ha⟩,⟨b,hb⟩⟩
    dsimp at ha
    subst i
    rfl

instance productFinite {A B : Type*} (w : A → ℕ) (v : B → ℕ)
    [∀ n,Finite {a : A // w a=n}] [∀ n,Finite {b : B // v b=n}] (n : ℕ) :
    Finite {p : A × B // w p.1+v p.2=n} :=
  Finite.of_equiv _ (productFiber w v n).symm

theorem product_series {A B : Type*} (w : A → ℕ) (v : B → ℕ)
    [∀ n,Finite {a : A // w a=n}] [∀ n,Finite {b : B // v b=n}] :
    series (fun p : A × B => w p.1+v p.2)=series w*series v := by
  ext n
  simp only [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,series,coeff_mk]
  rw [Nat.card_congr (productFiber w v n),Nat.card_sigma,Nat.cast_sum,← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  rw [Nat.card_prod,Nat.cast_mul]

theorem shift_series {A : Type*} (w : A → ℕ) (k : ℕ) :
    series (fun a => k+w a)=X^k*series w := by
  ext n
  rw [coeff_X_pow_mul']
  simp only [series,coeff_mk]
  by_cases h : k ≤ n
  · rw [if_pos h]
    exact_mod_cast Nat.card_congr (Equiv.subtypeEquivProp (funext fun a => propext (by omega)) :
      {a : A // k+w a=n} ≃ {a : A // w a=n-k})
  · rw [if_neg h]
    haveI : IsEmpty {a : A // k+w a=n} := ⟨fun a => by have := a.2; omega⟩
    simp

end
end Conjectures.Graded

/-! # Partitions with gaps of at least two

The parts are listed in increasing order. Each gap, including the gap
from zero to the smallest part, is two plus one free natural number.
Thus a list of fixed length has a unique vector of independent gaps.
-/

namespace Conjectures.GapPartitions
open PowerSeries Finset
open scoped PowerSeries
noncomputable section

def gaps : ℕ → List ℕ → Prop
  | _,[] => True
  | s,a::L => s+2≤a ∧ gaps a L

def Dials : ℕ → Type | 0 => Unit | m+1 => ℕ × Dials m

def decode : (m s : ℕ) → Dials m → List ℕ
  | 0,_,_ => []
  | m+1,s,t => (s+2+t.1)::decode m (s+2+t.1) t.2

def mass : (m : ℕ) → Dials m → ℕ
  | 0,_ => 0
  | m+1,t => 2*(m+1)+((m+1)*t.1+mass m t.2)

theorem decoding (m s : ℕ) (t : Dials m) :
    (decode m s t).length=m ∧ gaps s (decode m s t) ∧ (decode m s t).sum=m*s+mass m t := by
  induction m generalizing s with
  | zero => simp [decode,gaps,mass]
  | succ m ih =>
    obtain ⟨hl,hg,hm⟩:=ih (s+2+t.1) t.2
    simp only [decode,List.length_cons,List.sum_cons,hl,gaps,hm,mass]
    exact ⟨trivial,⟨by omega,hg⟩,by ring⟩

theorem decode_inj (m s : ℕ) : Function.Injective (decode m s) := by
  induction m generalizing s with
  | zero => exact fun _ _ _ => Subsingleton.elim (α:=Unit) _ _
  | succ m ih =>
    rintro ⟨a,u⟩ ⟨b,v⟩ h
    obtain ⟨e,f⟩:=List.cons.inj h
    have eq : a=b := by omega
    subst b
    exact Prod.ext rfl (ih _ f)

theorem decode_exists (m s : ℕ) (L : List ℕ) (hl : L.length=m) (hg : gaps s L) :
    ∃ t : Dials m,decode m s t=L := by
  induction L generalizing m s with
  | nil => cases m <;> simp_all [decode,Dials]
  | cons w L ih =>
    cases m with
    | zero => simp at hl
    | succ m =>
      obtain ⟨hw,hL⟩:=hg
      obtain ⟨v,hv⟩:=ih m w (by simpa using hl) hL
      let a:=w-(s+2)
      have h : s+2+a=w := by dsimp [a]; omega
      exact ⟨(a,v),by simp only [decode,h,hv]⟩

theorem mass_length (m : ℕ) (t : Dials m) : m≤mass m t := by
  cases m with
  | zero => omega
  | succ m => simp only [mass]; omega

abbrev Fibre (m n : ℕ) := {x : Dials m // mass m x=n}

instance fibreFinite (m n : ℕ) : Finite (Fibre m n) := by
  induction m generalizing n with
  | zero => exact inferInstanceAs (Finite {u : Unit // _})
  | succ m ih =>
    let encode (a : Fibre (m+1) n) : Σ k : Fin (n+1), Fibre m (n-(2*(m+1)+(m+1)*k.val)) :=
      ⟨⟨a.val.1,by
        have h:=a.2
        change 2*(m+1)+((m+1)*a.val.1+mass m a.val.2)=n at h
        have := Nat.le_mul_of_pos_left a.val.1 (by omega : 0<m+1)
        omega⟩,a.val.2,by have h:=a.2; change 2*(m+1)+((m+1)*a.val.1+mass m a.val.2)=n at h; dsimp; omega⟩
    letI (k : Fin (n+1)) : Finite (Fibre m (n-(2*(m+1)+(m+1)*k.val))) := ih _
    apply Finite.of_injective encode
    rintro ⟨⟨a,u⟩,h⟩ ⟨⟨b,v⟩,g⟩ eq
    have ab : a=b := congrArg (fun t => (Sigma.fst t).val) eq
    subst b
    have uv : u=v := congrArg (fun t => (Sigma.snd t).val) eq
    exact Subtype.ext (Prod.ext rfl uv)

def ray (k : ℕ) : ℤ⟦X⟧ := expand (k+1) (by omega) (invOneSubPow ℤ 1).val

theorem ray_inverse (k : ℕ) : (1-X^(k+1))*ray k=1 := by
  have h:=(invOneSubPow ℤ 1).inv_val
  rw [invOneSubPow_inv_eq_one_sub_pow,pow_one] at h
  have e:=congrArg (expand (k+1) (by omega)) h
  simpa only [map_mul,map_sub,map_one,expand_X,ray] using e

theorem ray_series (k : ℕ) : Graded.series (fun t : ℕ => (k+1)*t)=ray k := by
  ext n
  simp only [Graded.series,coeff_mk,ray,coeff_expand]
  by_cases h : k+1 ∣ n
  · obtain ⟨t,rfl⟩:=h
    rw [if_pos (dvd_mul_right _ _),invOneSubPow_val_succ_eq_mk_add_choose ℤ 0,coeff_mk]
    have sc : Subsingleton {t' : ℕ // (k+1)*t'=(k+1)*t} :=
      ⟨fun a b => Subtype.ext (Nat.eq_of_mul_eq_mul_left (by omega) (a.2.trans b.2.symm))⟩
    have c : Nat.card {t' : ℕ // (k+1)*t'=(k+1)*t}=1 :=
      Nat.card_eq_one_iff_unique.mpr ⟨sc,⟨⟨t,rfl⟩⟩⟩
    simp [c]
  · rw [if_neg h]
    haveI : IsEmpty {t : ℕ // (k+1)*t=n} := ⟨fun a => h ⟨a.val,a.2.symm⟩⟩
    simp

def terms (m : ℕ) : ℤ⟦X⟧ := X^(m*(m+1))*∏ k∈range m,ray k

theorem fixed_length (m : ℕ) : Graded.series (mass m)=terms m := by
  induction m with
  | zero =>
    ext n
    cases n with
    | zero =>
      simp only [Graded.series,coeff_mk,terms,Nat.zero_mul,pow_zero,range_zero,prod_empty,
        one_mul,coeff_zero_one]
      haveI : Unique (Fibre 0 0) := ⟨⟨⟨(),rfl⟩⟩,fun _ => Subtype.ext (Subsingleton.elim (α:=Unit) _ _)⟩
      simp [Nat.card_unique (α:=Fibre 0 0)]
    | succ n =>
      haveI : IsEmpty (Fibre 0 (n+1)) := ⟨fun a => by have e:=a.2; change 0=n+1 at e; omega⟩
      simp only [Graded.series,coeff_mk,terms,Nat.zero_mul,pow_zero,range_zero,prod_empty,one_mul,coeff_one,if_neg (by omega : n+1≠0)]
      change (Nat.card (Fibre 0 (n+1)):ℤ)=0
      simp
  | succ m ih =>
    haveI (n : ℕ) : Finite {t : ℕ // (m+1)*t=n} := Finite.of_injective
      (fun t => (⟨t.val,by have := t.2; have := Nat.le_mul_of_pos_left t.val (by omega : 0<m+1); omega⟩ : Fin (n+1)))
      (fun _ _ h => Subtype.ext (congrArg Fin.val h))
    change Graded.series (fun p : ℕ × Dials m => 2*(m+1)+((m+1)*p.1+mass m p.2))=_
    rw [Graded.shift_series,Graded.product_series,ray_series,ih,terms,terms,prod_range_succ,
      show (m+1)*(m+1+1)=2*(m+1)+m*(m+1) by ring,pow_add]
    ring

end
end Conjectures.GapPartitions

/-! # Beck’s signed partition counts and the index shift

The coefficient in degree n is the number of even-length gap partitions
of n minus the number of odd-length ones. Both OEIS counting sequences
start at zero. The proposed shift by one already fails at n = 1.
-/

namespace Conjectures.GapPartitions
open PowerSeries Finset
open scoped PowerSeries
noncomputable section

def Parts (n p : ℕ) := {L : List ℕ // gaps 0 L ∧ L.sum=n ∧ L.length%2=p}
def Slot (m n p : ℕ) := {x : Dials m // mass m x=n ∧ m%2=p}

instance slotFinite (m n p : ℕ) : Finite (Slot m n p) := Finite.of_injective
  (fun t => (⟨t.val,t.2.1⟩ : Fibre m n)) (fun _ _ eq => Subtype.ext (congrArg (fun u : Fibre m n => u.val) eq))

def assemble (n p : ℕ) (z : Σ i : Fin (n+1),Slot i.val n p) : Parts n p :=
  ⟨decode z.1.val 0 z.2.val,(decoding ..).2.1,by
    rw [(decoding ..).2.2,Nat.mul_zero,zero_add,z.2.2.1],by rw [(decoding ..).1,z.2.2.2]⟩

theorem assemble_bijective (n p : ℕ) : Function.Bijective (assemble n p) := by
  constructor
  · rintro ⟨a,u⟩ ⟨b,v⟩ h
    have e:=congrArg Subtype.val h
    change decode a.val 0 u.val=decode b.val 0 v.val at e
    have l:=congrArg List.length e
    rw [(decoding ..).1,(decoding ..).1] at l
    have ab:=Fin.ext l
    subst b
    exact congrArg (Sigma.mk a) (Subtype.ext (decode_inj _ _ e))
  · rintro ⟨L,hg,hs,hp⟩
    obtain ⟨t,ht⟩:=decode_exists L.length 0 L rfl hg
    have m:= (decoding L.length 0 t).2.2
    rw [ht,hs,Nat.mul_zero,zero_add] at m
    have b:=mass_length _ t
    let i : Fin (n+1) := ⟨L.length,by omega⟩
    exact ⟨⟨i,t,m.symm,hp⟩,Subtype.ext ht⟩

theorem parts_count (n p : ℕ) : Nat.card (Parts n p)=
    ∑ m∈range (n+1),if m%2=p then Nat.card (Fibre m n) else 0 := by
  rw [← Nat.card_congr (Equiv.ofBijective _ (assemble_bijective n p)),Nat.card_sigma,
    ← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro m _
  by_cases eq : m.val%2=p
  · rw [if_pos eq]
    exact Nat.card_congr (Equiv.subtypeEquivProp (by funext t; simp only [eq,and_true,eq_self]) :
      Slot m.val n p ≃ Fibre m.val n)
  · rw [if_neg eq]
    haveI : IsEmpty (Slot m.val n p) := ⟨fun t => eq t.2.2⟩
    simp

def partialSum (N : ℕ) : ℤ⟦X⟧ := ∑ m∈range (N+1),C ((-1:ℤ)^m)*terms m
def signedGF : ℤ⟦X⟧ := mk fun n => coeff n (partialSum n)

theorem fixed_coeff (m n : ℕ) : coeff n (terms m)=(Nat.card (Fibre m n):ℤ) := by
  rw [← fixed_length,Graded.series,coeff_mk]

theorem stable {n N : ℕ} (h : n≤N) : coeff n (partialSum N)=coeff n signedGF := by
  simp only [signedGF,coeff_mk,partialSum,map_sum,coeff_C_mul,fixed_coeff]
  symm
  apply sum_subset_zero_on_sdiff (range_mono (by omega : n+1≤N+1)) _ (fun _ _ => rfl)
  intro m hm
  have lt : n<m := by simp only [mem_sdiff,mem_range] at hm; omega
  haveI : IsEmpty (Fibre m n) := ⟨fun t => by have := mass_length _ t.val; have := t.2; omega⟩
  simp

theorem beck_unshifted (n : ℕ) : coeff n signedGF=
    (Nat.card (Parts n 0):ℤ)-(Nat.card (Parts n 1):ℤ) := by
  simp only [signedGF,coeff_mk,partialSum,map_sum,coeff_C_mul,fixed_coeff,parts_count,Nat.cast_sum,
    ← sum_sub_distrib]
  apply sum_congr rfl
  intro m _
  rcases Nat.even_or_odd m with even|odd
  · simp [Nat.even_iff.mp even,even.neg_one_pow]
  · simp [Nat.odd_iff.mp odd,odd.neg_one_pow]

theorem initial : coeff 0 signedGF=1 ∧ coeff 1 signedGF=0 ∧ coeff 2 signedGF= -1 := by
  norm_num [signedGF,partialSum,sum_range_succ,terms,prod_range_succ,coeff_X_pow_mul',ray,
    coeff_C_mul,coeff_expand,invOneSubPow_val_succ_eq_mk_add_choose,coeff_zero_eq_constantCoeff_apply]

theorem beck :
    (∀ n N : ℕ, n≤N → coeff n (partialSum N)=coeff n signedGF) ∧
    (∀ n : ℕ, coeff n signedGF=(Nat.card (Parts n 0):ℤ)-(Nat.card (Parts n 1):ℤ)) ∧
    coeff 1 signedGF≠(Nat.card (Parts 0 0):ℤ)-(Nat.card (Parts 0 1):ℤ) ∧
    coeff 2 signedGF≠(Nat.card (Parts 1 0):ℤ)-(Nat.card (Parts 1 1):ℤ) := by
  refine ⟨fun _ _ h => stable h,beck_unshifted,?_,?_⟩ <;>
    rw [← beck_unshifted] <;> have h:=initial <;> omega

end
end Conjectures.GapPartitions

open Conjectures.GapPartitions in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a224898.main) := by
  intro h
  have gap (s : ℕ) (L : List ℕ) : OMA.S_oeis_a224898.gaps s L ↔ gaps s L := by
    induction L generalizing s with
    | nil => rfl
    | cons a L ih => simp only [OMA.S_oeis_a224898.gaps,gaps,ih]
  have c (n p : ℕ) : Nat.card (OMA.S_oeis_a224898.Parts n p)=Nat.card (Parts n p) :=
    Nat.card_congr (Equiv.subtypeEquivProp (by funext L; simp only [gap]))
  have e:=h 1
  rw [c,c] at e
  exact beck.2.2.2 e
