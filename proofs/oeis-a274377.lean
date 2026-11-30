import OMAStatements.S_oeis_a274377
import Mathlib

namespace Conjectures.InverseDerivativeDigits
variable {R : Type*} [CommRing R]
abbrev Der (R : Type*) [CommRing R] := Derivation ℤ R R

private lemma iter_const (D : Der R) (c a : R) (hc : D c=0) (n : ℕ) :
    D^[n] (c*a)=c*D^[n] a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,D.leibniz,hc,smul_eq_mul,smul_eq_mul,mul_zero,add_zero]

private lemma fourth (D : Der R) (v b c d : R) (hv : D v= -(v^3*b))
    (hb : D b=v*c) (hc : D c=v*d) :
    D^[3] v= -15*v^7*b^3+10*v^6*b*c-v^5*d := by
  have e : D^[2] v=3*v^5*b^2-v^4*c := by
    change D (D v)=_;rw [hv]
    simp only [map_neg,D.leibniz,D.leibniz_pow,smul_eq_mul,nsmul_eq_mul,hv,hb]
    norm_num;ring
  rw [show 3=2+1 by decide,Function.iterate_succ_apply',e]
  simp only [map_sub,D.leibniz,D.leibniz_pow,smul_eq_mul,nsmul_eq_mul,(show D 3=0 from D.map_natCast 3),hv,hb,hc]
  norm_num;ring

private lemma fifth (D : Der R) (v b c d e : R) (hv : D v= -(v^3*b))
    (hb : D b=v*c) (hc : D c=v*d) (hd : D d=v*e) :
    D^[4] v=105*v^9*b^4-105*v^8*b^2*c+10*v^7*c^2+15*v^7*b*d-v^6*e := by
  rw [show 4=3+1 by decide,Function.iterate_succ_apply',fourth D v b c d hv hb hc]
  simp only [map_sub,map_add,map_neg,D.leibniz,D.leibniz_pow,smul_eq_mul,nsmul_eq_mul,(show D 10=0 from D.map_natCast 10),(show D 15=0 from D.map_natCast 15),hv,hb,hc,hd]
  norm_num;ring

/-- In characteristic five the inverse derivatives have period four after
evaluation if v(0)=1 and the fifth derivative of the inverse input is -6. -/
theorem five [CharP R 5] (D : Der R) (ev : R →+* ZMod 5) (v b c d : R)
    (hv : D v= -(v^3*b)) (hb : D b=v*c) (hc : D c=v*d) (hd : D d=v*(-6))
    (e0 : ev v=1) (n : ℕ) : ev (D^[n+4] v)=ev (D^[n] v) := by
  have z : (5:R)=0 := by exact_mod_cast (CharP.cast_eq_zero R 5)
  have h := fifth D v b c d (-6) hv hb hc hd
  have e : D^[4] v=v^5*v := by
    rw [h]
    linear_combination (21*v^9*b^4-21*v^8*b^2*c+2*v^7*c^2+3*v^7*b*d+v^6)*z
  have hcst : D (v^5)=0 := by simp [D.leibniz_pow,smul_eq_mul,nsmul_eq_mul,z]
  rw [Function.iterate_add_apply,e,iter_const D _ _ hcst,map_mul,map_pow,e0,one_pow,one_mul]

/-- In characteristic two, every derivative from the fourth on contains
a constant factor b² that evaluates to zero. -/
theorem two [CharP R 2] (D : Der R) (ev : R →+* ZMod 2) (v b c : R)
    (hv : D v= -(v^3*b)) (hb : D b=v*c) (hc : D c=0)
    (b0 : ev b=0) (n : ℕ) : ev (D^[n+3] v)=0 := by
  have z : (2:R)=0 := by exact_mod_cast (CharP.cast_eq_zero R 2)
  have h := fourth D v b c 0 hv hb (by simpa using hc)
  have e : D^[3] v=b^2*(v^7*b) := by
    rw [h]
    linear_combination (-8*v^7*b^3+5*v^6*b*c)*z
  have hcst : D (b^2)=0 := by simp [D.leibniz_pow,smul_eq_mul,nsmul_eq_mul,z]
  rw [Function.iterate_add_apply,e,iter_const D _ _ hcst,map_mul,map_pow,b0]
  simp


/-- Formal expressions for successive derivatives of the inverse. X 0 is
the reciprocal first derivative, and X (i+1) represents H^(i+2) at F. -/
inductive Term
  | var (i : ℕ)
  | neg (t : Term)
  | add (s t : Term)
  | mul (s t : Term)

namespace Term

def eval {S : Type*} [CommRing S] (v : ℕ → S) : Term → S
  | var i => v i
  | neg a => -eval v a
  | add a b => eval v a+eval v b
  | mul a b => eval v a*eval v b

def diff : Term → Term
  | var 0 => neg (mul (mul (var 0) (var 0)) (mul (var 0) (var 1)))
  | var (i+1) => mul (var 0) (var (i+2))
  | neg a => neg (diff a)
  | add a b => add (diff a) (diff b)
  | mul a b => add (mul (diff a) b) (mul a (diff b))

theorem eval_diff (D : Der R) (v : ℕ → R) (h0 : D (v 0)= -(v 0^3*v 1))
    (hs : ∀ i,D (v (i+1))=v 0*v (i+2)) (t : Term) :
    eval v (diff t)=D (eval v t) := by
  induction t with
  | var i => cases i with
    | zero => simp only [diff,eval,h0];ring
    | succ i => exact (hs i).symm
  | neg a ih => simp [diff,eval,ih]
  | add a b h₁ h₂ => simp [diff,eval,h₁,h₂]
  | mul a b h₁ h₂ => simp [diff,eval,h₁,h₂,D.leibniz,smul_eq_mul];ring

theorem eval_iter (D : Der R) (v : ℕ → R) (h0 : D (v 0)= -(v 0^3*v 1))
    (hs : ∀ i,D (v (i+1))=v 0*v (i+2)) (n : ℕ) :
    eval v (diff^[n] (var 0))=D^[n] (v 0) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',eval_diff D v h0 hs,ih]

theorem map_eval {S : Type*} [CommRing S] (f : R →+* S) (a : ℕ → R) (t : Term) :
    f (eval a t)=eval (fun i => f (a i)) t := by
  induction t <;> simp [eval, *]
end Term

def initial : ℕ → ℤ
  | 0 => 1
  | i+1 => if Odd i then -(i.factorial:ℤ) else 0

/-- Integer derivative recurrence, with the constant term of A equal to one. -/
def digitSeq : ℕ → ℤ
  | 0 => 1
  | n+1 => Term.eval initial (Term.diff^[n] (.var 0))

private abbrev P (p : ℕ) := MvPolynomial ℕ (ZMod p)
open MvPolynomial

private noncomputable def fiveVar (i : ℕ) : P 5 :=
  if i<4 then X i else if i=4 then -6 else 0

private noncomputable def fiveD : Der (P 5) :=
  (mkDerivation (ZMod 5) (fun i => if i=0 then -(fiveVar 0^3*fiveVar 1)
    else fiveVar 0*fiveVar (i+1))).restrictScalars ℤ

private lemma fiveRules : fiveD (fiveVar 0)= -(fiveVar 0^3*fiveVar 1) ∧
    ∀ i,fiveD (fiveVar (i+1))=fiveVar 0*fiveVar (i+2) := by
  constructor
  · change mkDerivation (ZMod 5) _ (X 0)=_;rw [mkDerivation_X,if_pos rfl]
  · intro i;by_cases h : i+1<4
    · rw [show fiveVar (i+1)=X (i+1) from if_pos h]
      change mkDerivation (ZMod 5) _ (X (i+1))=_
      rw [mkDerivation_X,if_neg (by omega : i+1≠0)]
    · have vz : fiveVar (i+2)=0 := by unfold fiveVar;rw [if_neg (by omega),if_neg (by omega)]
      rw [vz,mul_zero]
      by_cases he : i+1=4
      · rw [he];change fiveD (-6)=0
        rw [map_neg,show fiveD 6=0 from fiveD.map_natCast 6,neg_zero]
      · rw [show fiveVar (i+1)=0 by unfold fiveVar;rw [if_neg h,if_neg he],map_zero]


private noncomputable def twoVar (i : ℕ) : P 2 :=
  if i<2 then X i else if i=2 then -1 else 0

private noncomputable def twoD : Der (P 2) :=
  (mkDerivation (ZMod 2) (fun i => if i=0 then -(twoVar 0^3*twoVar 1)
    else twoVar 0*twoVar (i+1))).restrictScalars ℤ

private lemma twoRules : twoD (twoVar 0)= -(twoVar 0^3*twoVar 1) ∧
    ∀ i,twoD (twoVar (i+1))=twoVar 0*twoVar (i+2) := by
  constructor
  · change mkDerivation (ZMod 2) _ (X 0)=_;rw [mkDerivation_X,if_pos rfl]
  · intro i;by_cases h : i+1<2
    · rw [show twoVar (i+1)=X (i+1) from if_pos h]
      change mkDerivation (ZMod 2) _ (X (i+1))=_
      rw [mkDerivation_X,if_neg (by omega : i+1≠0)]
    · have vz : twoVar (i+2)=0 := by unfold twoVar;rw [if_neg (by omega),if_neg (by omega)]
      rw [vz,mul_zero]
      by_cases he : i+1=2
      · rw [he];change twoD (-1)=0
        rw [map_neg,show twoD 1=0 from twoD.map_one_eq_zero,neg_zero]
      · rw [show twoVar (i+1)=0 by unfold twoVar;rw [if_neg h,if_neg he],map_zero]

private noncomputable def atZero (p : ℕ) : P p →+* ZMod p :=
  MvPolynomial.eval (fun i => (initial i:ZMod p))

private lemma factorial_zero (p k : ℕ) (hp : 0<p) (hk : p≤k) :
    (k.factorial : ZMod p)=0 := by
  obtain ⟨m,hm⟩ := Nat.dvd_factorial hp hk
  rw [hm,Nat.cast_mul,ZMod.natCast_self,zero_mul]

private theorem five_eval (i : ℕ) : atZero 5 (fiveVar i)=(initial i:ZMod 5) := by
  by_cases h : i<4
  · simp only [fiveVar,if_pos h,atZero,eval_X]
  · by_cases e : i=4
    · subst i;norm_num [fiveVar,atZero,initial,Nat.factorial,show Odd 3 by decide,show Odd 1 by decide]
    · by_cases he : i=5
      · subst i;norm_num [fiveVar,initial,show ¬ Odd 4 by decide]
      · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i≠0)
        simp only [fiveVar,if_neg h,if_neg e,map_zero,initial]
        split <;> simp [factorial_zero 5 k (by decide) (by omega)]

private theorem two_eval (i : ℕ) : atZero 2 (twoVar i)=(initial i:ZMod 2) := by
  by_cases h : i<2
  · simp only [twoVar,if_pos h,atZero,eval_X]
  · by_cases e : i=2
    · subst i;norm_num [twoVar,atZero,initial,Nat.factorial,show Odd 3 by decide,show Odd 1 by decide];decide
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i≠0)
      simp only [twoVar,if_neg h,if_neg e,map_zero,initial]
      split <;> simp [factorial_zero 2 k (by decide) (by omega)]

private theorem transfer (p : ℕ) (D : Der (P p)) (v : ℕ → P p)
    (h0 : D (v 0)= -(v 0^3*v 1)) (hs : ∀ i,D (v (i+1))=v 0*v (i+2))
    (he : ∀ i,atZero p (v i)=(initial i:ZMod p)) (n : ℕ) :
    (digitSeq (n+1):ZMod p)=atZero p (D^[n] (v 0)) := by
  rw [←Term.eval_iter D v h0 hs,Term.map_eval]
  change (Int.castRingHom (ZMod p)) (Term.eval initial _)=_
  rw [Term.map_eval,funext he];rfl

theorem five_period (n : ℕ) : (digitSeq (n+4+1):ZMod 5)=(digitSeq (n+1):ZMod 5) := by
  rw [transfer 5 fiveD fiveVar fiveRules.1 fiveRules.2 five_eval,transfer 5 fiveD fiveVar fiveRules.1 fiveRules.2 five_eval]
  exact five fiveD (atZero 5) _ _ _ _ fiveRules.1 (fiveRules.2 0) (fiveRules.2 1)
    (by simpa only [show fiveVar 4=(-6) by rfl] using fiveRules.2 2)
    ((five_eval 0).trans (by norm_num [initial])) n

theorem two_zero (n : ℕ) : (digitSeq (n+3+1):ZMod 2)=0 := by
  rw [transfer 2 twoD twoVar twoRules.1 twoRules.2 two_eval]
  exact two twoD (atZero 2) _ _ _ twoRules.1 (twoRules.2 0)
    (by simpa only [show twoVar 3=0 by rfl,mul_zero] using twoRules.2 1)
    ((two_eval 1).trans (by norm_num [initial])) n

private theorem odd_one (k : ℕ) : (digitSeq (2*k+1):ZMod 5)=1 := by
  induction k using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more k ih _ =>
    rw [show 2*(k+2)+1=2*k+4+1 by omega,five_period,ih]

theorem final_digit (n : ℕ) (hn : 1<n) : digitSeq (2*n+1)%10=6 := by
  have e2 := two_zero (2*n-3);rw [show 2*n-3+3+1=2*n+1 by omega] at e2
  have a := (ZMod.intCast_eq_intCast_iff' (digitSeq (2*n+1)) 0 2).mp (by simpa using e2)
  have b := (ZMod.intCast_eq_intCast_iff' (digitSeq (2*n+1)) 1 5).mp (by simpa using odd_one n)
  norm_num at a b
  omega

open PowerSeries

/-- The input of the series reversion, given by its exponential Taylor coefficients. -/
def inputJet : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | k+2 => initial (k+1)

noncomputable def inputSeries : PowerSeries ℚ :=
  PowerSeries.mk fun n => (inputJet n : ℚ) / n.factorial

private theorem input_constant : inputSeries.constantCoeff = 0 := by
  rw [←PowerSeries.coeff_zero_eq_constantCoeff];simp [inputSeries,inputJet]

theorem input_unit : IsUnit (inputSeries.coeff 1) := by
  simp [inputSeries,inputJet]

/-- The EGF 1 + H⁻¹ under formal composition. -/
noncomputable def egf : PowerSeries ℚ := 1 + inputSeries.substInvOfIsUnit input_unit

private theorem input_deriv (n : ℕ) :
    PowerSeries.constantCoeff ((PowerSeries.derivative ℚ)^[n] inputSeries)=(inputJet n : ℚ) := by
  rw [constantCoeff_iterate_derivative];simp only [inputSeries,coeff_mk];field_simp

private theorem const_comp {F : PowerSeries ℚ} (h : F.constantCoeff=0) (g : PowerSeries ℚ) :
    PowerSeries.constantCoeff (R:=ℚ) (PowerSeries.subst F g)=g.constantCoeff := by
  have hs : PowerSeries.HasSubst F := .of_constantCoeff_zero' h
  have e := PowerSeries.constantCoeff_subst_eq_zero h (g-PowerSeries.C g.constantCoeff)
    (by simp)
  change PowerSeries.constantCoeff (PowerSeries.subst F (g-PowerSeries.C g.constantCoeff))=0 at e
  rw [PowerSeries.subst_sub hs,PowerSeries.subst_C,map_sub] at e
  change PowerSeries.constantCoeff (PowerSeries.subst F g) - PowerSeries.constantCoeff (PowerSeries.C (PowerSeries.constantCoeff g))=0 at e
  simpa using sub_eq_zero.mp e

private noncomputable def jets (F : PowerSeries ℚ) : ℕ → PowerSeries ℚ
  | 0 => PowerSeries.derivative ℚ F
  | k+1 => PowerSeries.subst F ((PowerSeries.derivative ℚ)^[k+2] inputSeries)

private theorem coeff_inverse (n : ℕ) :
    ((n+1).factorial:ℚ)*egf.coeff (n+1)=(digitSeq (n+1):ℚ) := by
  let F := inputSeries.substInvOfIsUnit input_unit
  let D := PowerSeries.derivative ℚ
  let J := jets F
  have f0 : F.constantCoeff=0 := PowerSeries.constantCoeff_substInvOfIsUnit ..
  have hs : PowerSeries.HasSubst F := .of_constantCoeff_zero' f0
  have rev : PowerSeries.subst F inputSeries=PowerSeries.X :=
    PowerSeries.subst_substInvOfIsUnit_right _ input_constant _
  have inv : PowerSeries.subst F (D inputSeries) * D F = 1 := by
    rw [← PowerSeries.derivative_subst hs,rev,PowerSeries.derivative_X]
  have init : ∀ i, (J i).constantCoeff=(initial i:ℚ) := by
    intro i
    cases i with
    | zero =>
      have e := congrArg (PowerSeries.constantCoeff (R:=ℚ)) inv
      rw [map_mul,const_comp f0,show (D inputSeries).constantCoeff=1 by
        simpa [inputJet] using input_deriv 1,one_mul,map_one] at e
      simpa [J,jets,initial,D] using e
    | succ k =>
      change PowerSeries.constantCoeff (R:=ℚ) (PowerSeries.subst F _)=_
      rw [const_comp f0,input_deriv];rfl
  have first : D (J 0)= -(J 0^3*J 1) := by
    have e := congrArg D inv
    rw [D.leibniz,D.map_one_eq_zero,smul_eq_mul,smul_eq_mul,PowerSeries.derivative_subst hs] at e
    change D (D F)= -((D F)^3*PowerSeries.subst F (D (D inputSeries)))
    linear_combination (D F)*e - (D (D F)) * (inv)
  have step : ∀ k,D (J (k+1))=J 0*J (k+2) := by
    intro k
    change D (PowerSeries.subst F (D^[k+2] inputSeries))=D F*PowerSeries.subst F (D^[k+3] inputSeries)
    rw [PowerSeries.derivative_subst hs,Function.iterate_succ_apply' D (k+2),mul_comm]
  have chain (t : Term) : Term.eval J (Term.diff t)=D (Term.eval J t) := by
    induction t with
    | var i => cases i with
      | zero => simp only [Term.diff,Term.eval,first];ring
      | succ i => exact (step i).symm
    | neg a ih => simp [Term.diff,Term.eval,ih]
    | add a b ha hb => simp [Term.diff,Term.eval,ha,hb]
    | mul a b ha hb => simp [Term.diff,Term.eval,ha,hb,D.leibniz,smul_eq_mul];ring
  have iter (k : ℕ) : Term.eval J (Term.diff^[k] (.var 0))=D^[k] (J 0) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',chain,ih]
  have eq := iter n
  have ee := congrArg (PowerSeries.constantCoeff (R:=ℚ)) eq
  rw [Term.map_eval,funext init] at ee
  change _=PowerSeries.constantCoeff (D^[n] (D F)) at ee
  rw [←Function.iterate_succ_apply,constantCoeff_iterate_derivative] at ee
  change _=(Int.castRingHom ℚ) (Term.eval initial _)
  rw [Term.map_eval]
  simpa [egf,F,PowerSeries.coeff_one] using ee.symm

/-- Hanna's last digit for the exponential coefficients of the reverted series. -/
theorem hanna (n : ℕ) (hn : 1<n) : ∃ z : ℤ,
    ((2*n+1).factorial:ℚ)*egf.coeff (2*n+1)=z ∧ z%10=6 :=
  ⟨digitSeq _,coeff_inverse _,final_digit _ hn⟩

/-- Coefficients of H at degree k+2, displaying the denominator in the OEIS reversion. -/
theorem input_coeff (k : ℕ) : inputSeries.coeff (k+2) =
    if Odd k then -(1 : ℚ)/((k+1)*(k+2)) else 0 := by
  simp only [inputSeries,PowerSeries.coeff_mk,inputJet,initial]
  split <;> rename_i h
  · rw [Int.cast_neg,Int.cast_natCast,Nat.factorial_succ,Nat.factorial_succ]
    push_cast
    field_simp
    ring
  · simp


end Conjectures.InverseDerivativeDigits

namespace ReflectedSeries
open PowerSeries OMA.S_oeis_a274377 Conjectures.InverseDerivativeDigits
abbrev S := PowerSeries ℚ
private noncomputable def G : S := logOnePlus + logOnePlus * X

private theorem shift (f : S) (n : ℕ) : coeff (n+1) (f*X) = coeff n f := by
  simpa using coeff_mul_X_pow f 1 n

private theorem odd_part : G - rescale (-1 : ℚ) G = inputSeries + inputSeries := by
  ext n
  simp only [map_sub, map_add, coeff_rescale]
  match n with
  | 0 => norm_num [G,inputSeries,inputJet]
  | 1 => norm_num [G,inputSeries,inputJet,logOnePlus,shift]
  | k+2 =>
    rw [input_coeff]
    simp only [G,map_add,shift,logOnePlus,coeff_mk]
    have ne₁ : k+1 ≠ 0 := by omega
    have ne₂ : k+2 ≠ 0 := by omega
    simp only [if_neg ne₁, if_neg ne₂, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    rcases Nat.even_or_odd k with h|h
    · simp [Nat.not_odd_iff_even.mpr h, pow_succ, h.neg_one_pow]
    · simp [h, pow_succ, h.neg_one_pow]
      field_simp
      ring

private theorem odd_F {A : S} (h : IsEGF A) : rescale (-1 : ℚ) (A-1) = -(A-1) := by
  ext n
  simp only [coeff_rescale,map_neg,map_sub,coeff_one]
  rcases Nat.even_or_odd n with e|o
  · obtain ⟨j,rfl⟩:=e
    cases j with
    | zero => simp [coeff_zero_eq_constantCoeff_apply,h.1]
    | succ j =>
      have hv := h.2.1 (j+1) (by omega)
      rw [show 2*(j+1)=j+1+(j+1) by omega] at hv
      simp [hv]
  · rw [o.neg_one_pow]
    ring

private theorem exp_argument (E : S) (ec : constantCoeff E = 0)
    (eqn : subst E (exp ℚ) = rescale (2 : ℚ) (exp ℚ) *
        rescale (-1 : ℚ) (subst E (exp ℚ))) :
    E - rescale (-1 : ℚ) E = X+X := by
  let D := derivative ℚ
  let B := rescale (-1 : ℚ) E
  let Y : S := X+X
  let U := subst E (exp ℚ)
  let V := subst B (exp ℚ)
  let W := subst Y (exp ℚ)
  have es : HasSubst E := .of_constantCoeff_zero' ec
  have bc : constantCoeff B = 0 := by
    rw [←coeff_zero_eq_constantCoeff_apply] at ec ⊢
    simpa [B] using ec
  have bs : HasSubst B := .of_constantCoeff_zero' bc
  have ys : HasSubst Y := .of_constantCoeff_zero' (by simp [Y])
  have negs : HasSubst ((-1 : ℚ) • (X : S)) := .of_constantCoeff_zero' (by simp)
  have link : rescale (-1 : ℚ) (subst E (exp ℚ)) = V := by
    change _ = subst (rescale (-1 : ℚ) E) (exp ℚ)
    rw [rescale_eq_subst,rescale_eq_subst,subst_comp_subst_apply es negs]
  have two : (2 : ℚ) • (X : S) = Y := by simp [Y,two_smul]
  have eq : U = W*V := by simpa only [rescale_eq_subst (2:ℚ),two,link] using eqn
  have du : D U = U * D E := by simp only [D,U,derivative_subst es,derivative_exp]
  have dv : D V = V * D B := by simp only [D,V,derivative_subst bs,derivative_exp]
  have dw : D W = W * D Y := by simp only [D,W,derivative_subst ys,derivative_exp]
  have unitU : U ≠ 0 := by
    intro z
    have h := Conjectures.InverseDerivativeDigits.const_comp ec (exp ℚ)
    change constantCoeff U = _ at h
    simp [z] at h
  have d := congrArg D eq
  rw [du, D.leibniz, smul_eq_mul, smul_eq_mul, dw, dv] at d
  have de : D E = D Y + D B := by
    apply mul_left_cancel₀ unitU
    rw [mul_add]
    calc
      _ = _ := d
      _ = _ := by rw [eq]; ring
  apply PowerSeries.derivative.ext
  · change D (E-B) = D Y
    rw [map_sub,de]
    ring
  · simp [ec,bc,Y,show rescale (-1:ℚ) E = B from rfl]

private theorem determine (A : S) (h : IsEGF A) : A = egf := by
  let F := A-1
  have fc : constantCoeff F=0 := by simp [F,h.1]
  have fs : HasSubst F := .of_constantCoeff_zero' fc
  let E := A * subst F logOnePlus
  have ec : constantCoeff E=0 := by
    simp only [E,map_mul,Conjectures.InverseDerivativeDigits.const_comp fc]
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp [logOnePlus]
  have reflected := exp_argument E ec h.2.2
  have comp : subst F G=E := by
    rw [G,subst_add fs,subst_mul fs,subst_X fs]
    dsimp [E,F]
    ring
  have negs : HasSubst ((-1 : ℚ) • (X : S)) := .of_constantCoeff_zero' (by simp)
  have symmetry : subst F (rescale (-1 : ℚ) G) = rescale (-1 : ℚ) E := by
    rw [←comp,rescale_eq_subst,rescale_eq_subst,subst_comp_subst_apply negs fs,
      subst_comp_subst_apply fs negs,←rescale_eq_subst,subst_smul fs,subst_X fs]
    rw [show rescale (-1:ℚ) F= -F from odd_F h]
    simp
  have argument := congrArg (subst F) odd_part
  rw [subst_sub fs, subst_add fs,comp,symmetry,reflected] at argument
  have inverse : subst F inputSeries = X := by
    ext n
    have eq := congrArg (coeff n) argument
    simp only [map_add] at eq
    linarith
  have ins : HasSubst inputSeries := .of_constantCoeff_zero' Conjectures.InverseDerivativeDigits.input_constant
  have compinv := congrArg (subst F) (subst_substInvOfIsUnit_left inputSeries
    Conjectures.InverseDerivativeDigits.input_constant input_unit)
  rw [subst_comp_subst_apply ins fs, inverse, X_subst, subst_X fs] at compinv
  change A = 1 + _
  rw [compinv]
  dsimp [F]
  ring

end ReflectedSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a274377.main := by
  intro A h n hn
  rw [ReflectedSeries.determine A h]
  exact Conjectures.InverseDerivativeDigits.hanna n hn
