import OMAStatements.S_oeis_a327551
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.FieldTheory.Separable
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement

/-! # Counting the idempotents of a squarefree polynomial quotient -/

namespace Conjectures.PerfectShuffle
open Polynomial UniqueFactorizationMonoid BigOperators
noncomputable section

abbrev BitField := ZMod 2
abbrev Idems (R : Type*) [Mul R] := {x : R // x*x=x}

def idemCongr {R S : Type*} [NonAssocSemiring R] [NonAssocSemiring S] (e : R ≃+* S) :
    Idems R ≃ Idems S where
  toFun x := ⟨e x.1, (e.map_mul ..).symm.trans (congrArg e x.2)⟩
  invFun x := ⟨e.symm x.1, (e.symm.map_mul ..).symm.trans (congrArg e.symm x.2)⟩
  left_inv _ := Subtype.ext (e.symm_apply_apply _)
  right_inv _ := Subtype.ext (e.apply_symm_apply _)

def fieldBits {I : Type*} (BitField : I → Type*) [∀ i, Field (BitField i)] : Idems (∀ i, BitField i) ≃ (I → Bool) := by
  classical
  refine {
    toFun := fun x i => decide (x.1 i=1)
    invFun := fun b => ⟨fun i => if b i then 1 else 0,funext (fun i => by cases h : b i <;> simp [h])⟩
    left_inv := ?_
    right_inv := ?_ }
  · intro x;apply Subtype.ext;funext i
    have h : x.1 i*x.1 i=x.1 i := congrFun x.2 i
    have z : x.1 i * (x.1 i-1)=0 := by rw [mul_sub,h,mul_one,sub_self]
    rcases mul_eq_zero.mp z with eq|eq
    · simp [eq]
    · simp [sub_eq_zero.mp eq]
  · intro b;funext i;cases h : b i <;> simp [h]

theorem count_factors (p : BitField[X]) (hm : p.Monic) (hs : Squarefree p) :
    Nat.card (Idems (AdjoinRoot p)) = 2^(normalizedFactors p).toFinset.card := by
  classical
  let F := (normalizedFactors p).toFinset
  let T := ↥F
  let J (i : T) : Ideal BitField[X] := Ideal.span {i.val}
  have mem (i : T) : i.val ∈ normalizedFactors p := Multiset.mem_toFinset.mp i.2
  have irr (i : T) := irreducible_of_normalized_factor _ (mem i)
  have norm (i : T) := normalize_normalized_factor _ (mem i)
  have cop : Pairwise (fun i j : T => IsCoprime (J i) (J j)) := by
    intro i j ne
    apply (Ideal.isCoprime_span_singleton_iff _ _).2
    apply (irr i).coprime_iff_not_dvd.mpr
    intro hd
    exact ne (Subtype.ext (((irr i).associated_of_dvd (irr j) hd).eq_of_normalized (norm i) (norm j)))
  have nd := (squarefree_iff_nodup_normalizedFactors hm.ne_zero).mp hs
  have eqprod : (∏ i : T, i.val) = p := by
    change (∏ i : ↥(normalizedFactors p).toFinset, i.val) = _
    rw [show (∏ i : ↥(normalizedFactors p).toFinset, i.val) = ∏ i ∈ (normalizedFactors p).toFinset, id i from Finset.prod_coe_sort _ id]
    rw [← Finset.prod_val]
    rw [Multiset.toFinset_val,Multiset.dedup_eq_self.mpr nd,prod_normalizedFactors_eq hm.ne_zero,hm.normalize_eq_self]
  have ideal : Ideal.span {p} = ⨅ i : T, J i := by
    calc
      Ideal.span {p} = ∏ i : T, J i := by simp only [J,Ideal.prod_span_singleton,eqprod]
      _ = _ := by simpa using Ideal.prod_eq_iInf_of_pairwise_isCoprime (s:=Finset.univ)
                        (J:=J) (fun i _ j _ h => cop h)
  let e : AdjoinRoot p ≃+* (∀ i : T, AdjoinRoot i.val) :=
    (Ideal.quotEquivOfEq ideal).trans (Ideal.quotientInfRingEquivPiQuotient J cop)
  letI (i : T) : Fact (Irreducible i.val) := ⟨irr i⟩
  have q := Nat.card_congr ((idemCongr e).trans (fieldBits (fun i : T => AdjoinRoot i.val)))
  refine q.trans ?_
  change Nat.card (↥F → Bool)=2^F.card
  simp only [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe]

end
end Conjectures.PerfectShuffle

/-! # Squaring rotates coefficients in the binary cyclic polynomial algebra -/

namespace Conjectures.PerfectShuffle
open Polynomial BigOperators
noncomputable section

export OMA.S_oeis_a327551 (Residue shuffle shuffleCycles nonzeroCosets factorCount)
def modulus (k : ℕ) : BitField[X] := X^(2*k+1)-1
abbrev Cyclic (k : ℕ) := AdjoinRoot (modulus k)

theorem mod_monic (k : ℕ) : (modulus k).Monic := monic_X_pow_sub_C 1 (by omega)
theorem mod_degree (k : ℕ) : (modulus k).natDegree=2*k+1 := natDegree_X_pow_sub_C (r := (1:BitField))
theorem mod_squarefree (k : ℕ) : Squarefree (modulus k) := by
  apply (X_pow_sub_one_separable_iff.mpr ?_).squarefree
  have z : (2:BitField)=0 := by decide
  push_cast
  simp [z]

def doublePerm (k : ℕ) : Equiv.Perm (Residue k) :=
  (ZMod.unitOfCoprime 2 (by simp [Nat.coprime_two_left])).mulLeft

theorem double_apply (k : ℕ) (i : Residue k) : doublePerm k i=2*i := rfl

def indexEquiv (k : ℕ) : Fin (modulus k).natDegree ≃ Residue k :=
  (finCongr (mod_degree k)).trans (ZMod.finEquiv (2*k+1)).toEquiv

def basis (k : ℕ) : Module.Basis (Residue k) BitField (Cyclic k) :=
  (AdjoinRoot.powerBasis' (mod_monic k)).basis.reindex (indexEquiv k)

theorem basis_value (k : ℕ) (i : Residue k) : basis k i = AdjoinRoot.root (modulus k)^i.val := by
  let B:=AdjoinRoot.powerBasis' (mod_monic k)
  exact (B.basis.reindex_apply (indexEquiv k) i).trans (B.basis_eq_pow _)

theorem root_pow (k : ℕ) : AdjoinRoot.root (modulus k)^(2*k+1)=1 := by
  have h:=AdjoinRoot.mk_self (f := modulus k)
  change AdjoinRoot.mk (modulus k) (X^(2*k+1)-1)=0 at h
  rw [map_sub,map_pow,AdjoinRoot.mk_X,map_one,sub_eq_zero] at h
  exact h

theorem basis_square (k : ℕ) (i : Residue k) :
    (basis k i)^2=basis k (doublePerm k i) := by
  rw [basis_value,basis_value,double_apply,← pow_mul]
  have e : (2*i).val=(2*i.val)%(2*k+1) := by
    have hc : ((2*i.val : ℕ) : Residue k)=2*i := by simp
    rw [← hc,ZMod.val_natCast]
  rw [e,Nat.mul_comm i.val]
  let m:=2*k+1
  let t:=2*i.val
  change AdjoinRoot.root (modulus k)^t=AdjoinRoot.root (modulus k)^(t%m)
  conv_lhs => rw [← Nat.mod_add_div t m]
  rw [pow_add,pow_mul,root_pow,one_pow,mul_one]

def assemble (k : ℕ) : (Residue k → BitField) ≃ Cyclic k := (basis k).equivFun.symm.toEquiv

theorem assemble_sum (k : ℕ) (f : Residue k → BitField) :
    assemble k f=∑ i, f i • basis k i := (basis k).equivFun_symm_apply f

theorem assemble_sq (k : ℕ) (f : Residue k → BitField) :
    (assemble k f)^2=assemble k (fun i => f ((doublePerm k).symm i)) := by
  letI : Nontrivial (Cyclic k) := AdjoinRoot.nontrivial _ (by
    exact (Polynomial.natDegree_pos_iff_degree_pos.mp (by rw [mod_degree];omega)).ne')
  letI : CharP (Cyclic k) 2 := charP_of_injective_algebraMap (algebraMap BitField (Cyclic k)).injective 2
  rw [assemble_sum,assemble_sum,sum_pow_char]
  calc
    _ = ∑ i, f i • basis k (doublePerm k i) := by
      apply Finset.sum_congr rfl
      intro i _
      have bit : f i=0 ∨ f i=1 := by
        have := (f i).val_lt
        exact (show (f i).val=0 ∨ (f i).val=1 by omega).elim
          (fun h => Or.inl (by rw [← ZMod.natCast_zmod_val (f i),h];rfl))
          (fun h => Or.inr (by rw [← ZMod.natCast_zmod_val (f i),h];rfl))
      rcases bit with h|h <;> simp [h,basis_square]
    _ = ∑ i, f ((doublePerm k).symm i) • basis k i := by
      simpa using Equiv.sum_comp (doublePerm k) (fun i => f ((doublePerm k).symm i) • basis k i)

def FixedBits {V : Type*} (d : Equiv.Perm V) := {f : V → BitField // ∀ i, f (d i)=f i}

def fixedEquiv (k : ℕ) : FixedBits (doublePerm k) ≃ Idems (Cyclic k) := by
  let e:=assemble k
  have he (f : Residue k → BitField) :
      e f*e f=e f ↔ ∀ i, f (doublePerm k i)=f i := by
    change (assemble k f)*(assemble k f)=assemble k f ↔ _
    rw [← pow_two,assemble_sq,Equiv.apply_eq_iff_eq]
    constructor
    · intro h i
      simpa using (congrFun h (doublePerm k i)).symm
    · intro h;funext i;exact (by simpa using (h ((doublePerm k).symm i)).symm)
  exact e.subtypeEquiv fun f => (he f).symm

end
end Conjectures.PerfectShuffle

/-! # Functions on the cycles of a permutation -/

namespace Conjectures.PerfectShuffle
noncomputable section

variable {V : Type*} [Fintype V]

def orbit (d : Equiv.Perm V) (i : V) : Set V := Set.range (fun t : ℕ => (d^t) i)
def orbitSet (d : Equiv.Perm V) : Finset (Set V) := by
  classical
  exact Finset.univ.image (orbit d)

theorem orbitSet_mem (d : Equiv.Perm V) (i : V) : orbit d i ∈ orbitSet d := by
  classical
  exact Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩

theorem self_mem_orbit (d : Equiv.Perm V) (i : V) : i ∈ orbit d i := ⟨0,by simp⟩

theorem orbit_sub {d : Equiv.Perm V} {i j : V} (h : j∈orbit d i) : orbit d j ⊆ orbit d i := by
  obtain ⟨a,rfl⟩:=h
  rintro _ ⟨b,rfl⟩
  exact ⟨b+a,by dsimp only; rw [pow_add];rfl⟩

theorem orbit_step (d : Equiv.Perm V) (i : V) : orbit d (d i)=orbit d i := by
  apply Set.Subset.antisymm
  · exact orbit_sub ⟨1,by simp⟩
  · apply orbit_sub
    refine ⟨orderOf d-1,?_⟩
    change (d^(orderOf d-1)*d) i=i
    rw [← pow_succ,show orderOf d-1+1=orderOf d by have := orderOf_pos d;omega,pow_orderOf_eq_one]
    rfl

def key (d : Equiv.Perm V) (i : V) : ↥(orbitSet d) := ⟨orbit d i,orbitSet_mem d i⟩

theorem key_surj (d : Equiv.Perm V) : Function.Surjective (key d) := by
  intro q
  obtain ⟨i,hi,h⟩:=Finset.mem_image.mp q.2
  exact ⟨i,Subtype.ext h⟩

theorem fixed_on_orbit (d : Equiv.Perm V) (f : FixedBits d) {i j : V} (h : j∈orbit d i) :
    f.1 j = f.1 i := by
  obtain ⟨t,rfl⟩:=h
  induction t with
  | zero => simp
  | succ t ih =>
    dsimp only at ih ⊢
    rw [pow_succ']
    exact (f.2 _).trans ih

def orbitBits (d : Equiv.Perm V) : FixedBits d ≃ (↥(orbitSet d) → BitField) := by
  classical
  let rep (q : ↥(orbitSet d)) := Classical.choose (key_surj d q)
  have kr (q) : key d (rep q)=q := Classical.choose_spec (key_surj d q)
  refine {
    toFun := fun f q => f.1 (rep q)
    invFun := fun g => ⟨fun i => g (key d i),fun i => congrArg g (Subtype.ext (orbit_step d i))⟩
    left_inv := ?_
    right_inv := ?_ }
  · intro f;apply Subtype.ext;funext i
    have eq:=congrArg Subtype.val (kr (key d i))
    apply fixed_on_orbit d f
    change orbit d (rep (key d i))=orbit d i at eq
    rw [← eq];exact self_mem_orbit .. 
  · intro g;funext q;exact congrArg g (kr q)

theorem count_fixedBits (d : Equiv.Perm V) :
    Nat.card (FixedBits d) = 2^(orbitSet d).card := by
  rw [Nat.card_congr (orbitBits d),Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_coe]
  simp [BitField]

theorem factor_orbits (k : ℕ) :
    (UniqueFactorizationMonoid.normalizedFactors (modulus k)).toFinset.card = (orbitSet (doublePerm k)).card := by
  have eq := (count_factors (modulus k) (mod_monic k) (mod_squarefree k)).symm.trans
    ((Nat.card_congr (fixedEquiv k)).symm.trans (count_fixedBits (doublePerm k)))
  exact Nat.pow_right_injective (by decide : 2≤2) eq

end
end Conjectures.PerfectShuffle

/-! # A327551. Perfect shuffle cycles and irreducible binary factors

The four definitions of the sequences follow Blake Stone's translation
in LeftToSolve #18091. The cycle and factor count proofs are given here.
-/

namespace Conjectures.PerfectShuffle
noncomputable section

theorem shuffle_map (k : ℕ) (i : Residue k) : shuffle k (some i)=some (doublePerm k i) := by
  simp only [shuffle,Option.map_some,double_apply,Option.some.injEq]
  split
  · simp
  · rename_i h
    have e : 2*(i.val-(k+1))+1+(2*k+1)=2*i.val := by omega
    calc
      _ = ((2*(i.val-(k+1))+1+(2*k+1) : ℕ) : Residue k) := by
          rw [Nat.cast_add (2*(i.val-(k+1))+1) (2*k+1),ZMod.natCast_self,add_zero]
      _ = _ := by rw [e];simp

theorem iterate_some (k t : ℕ) (i : Residue k) :
    (shuffle k)^[t] (some i)=some ((doublePerm k^t) i) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply,shuffle_map,ih,pow_succ];rfl

theorem iterate_none (k t : ℕ) : (shuffle k)^[t] none=none := by
  induction t with
  | zero => rfl
  | succ t ih => exact ih

def liftOrbit {V : Type*} (s : Set V) : Set (Option V) := some '' s

theorem option_orbit (k : ℕ) (i : Residue k) :
    Set.range (fun t : ℕ => (shuffle k)^[t] (some i)) = liftOrbit (orbit (doublePerm k) i) := by
  ext q
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨_,⟨t,rfl⟩,(iterate_some k t i).symm⟩
  · rintro ⟨_,⟨t,rfl⟩,rfl⟩
    exact ⟨t,iterate_some k t i⟩

theorem shuffle_count (k : ℕ) : shuffleCycles k=(orbitSet (doublePerm k)).card+1 := by
  classical
  let d:=doublePerm k
  let orb (x : Option (Residue k)) := Set.range (fun t : ℕ => (shuffle k)^[t] x)
  have noneEq : orb none={none} := by ext x;simp [orb,iterate_none]
  have eq : Finset.univ.image orb=insert {none} ((orbitSet d).image liftOrbit) := by
    ext q
    constructor
    · rintro h
      obtain ⟨x,_,rfl⟩:=Finset.mem_image.mp h
      cases x with
      | none => simp [noneEq]
      | some i =>
        apply Finset.mem_insert_of_mem
        exact Finset.mem_image.mpr ⟨_,orbitSet_mem d i,(option_orbit k i).symm⟩
    · intro h
      rcases Finset.mem_insert.mp h with rfl|h
      · exact Finset.mem_image.mpr ⟨none,Finset.mem_univ _,noneEq⟩
      · obtain ⟨_,hs,rfl⟩:=Finset.mem_image.mp h
        obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hs
        exact Finset.mem_image.mpr ⟨some i,Finset.mem_univ _,option_orbit k i⟩
  have notin : ({none} : Set (Option (Residue k))) ∉ (orbitSet d).image liftOrbit := by
    rintro h
    obtain ⟨s,_,eq⟩:=Finset.mem_image.mp h
    have mem : none ∈ liftOrbit s := eq.symm ▸ Set.mem_singleton _
    obtain ⟨_,_,bad⟩:=mem
    cases bad
  change (Finset.univ.image orb).card=_
  rw [eq,Finset.card_insert_of_notMem notin,Finset.card_image_of_injective]
  exact Set.image_injective.mpr (Option.some_injective _)

theorem all_nonzero (k : ℕ) : (orbitSet (doublePerm k)).card=nonzeroCosets k+1 := by
  classical
  let d:=doublePerm k
  have mulPower (t : ℕ) (i : Residue k) : (d^t) i=2^t*i := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ',Equiv.Perm.mul_apply,double_apply,ih,pow_succ'];ring
  have orbeq (i : Residue k) : orbit d i=Set.range (fun t : ℕ => (2 : Residue k)^t*i) :=
    congrArg Set.range (funext (fun t => mulPower t i))
  let nz := (Finset.univ.erase (0 : Residue k)).image (orbit d)
  have fresh : orbit d 0 ∉ nz := by
    intro e
    obtain ⟨i,hi,eq⟩:=Finset.mem_image.mp e
    have h : i ∈ orbit d 0 := eq ▸ (show i∈orbit d i from ⟨0,rfl⟩)
    obtain ⟨t,ht⟩:=h
    change (d^t) 0=i at ht
    rw [mulPower,mul_zero] at ht
    exact (Finset.mem_erase.mp hi).1 ht.symm
  have eq : orbitSet d=insert (orbit d 0) nz := by
    unfold orbitSet nz
    rw [← Finset.image_insert,Finset.insert_erase (Finset.mem_univ _)]
  change (orbitSet d).card=_
  rw [eq,Finset.card_insert_of_notMem fresh]
  unfold nz nonzeroCosets
  rw [funext orbeq]

theorem shuffling (k : ℕ) : shuffleCycles k=nonzeroCosets k+2 ∧ shuffleCycles k=factorCount k+1 := by
  rw [shuffle_count]
  exact ⟨by rw [all_nonzero],congrArg (·+1) (factor_orbits k).symm⟩

end
end Conjectures.PerfectShuffle

theorem OMA.solution : type_of% @OMA.S_oeis_a327551.main := Conjectures.PerfectShuffle.shuffling
