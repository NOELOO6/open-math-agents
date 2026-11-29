import OMAStatements.S_oeis_a294115
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Tactic
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.RingTheory.PowerSeries.Inverse

/-! # Coefficientwise continuity of normalized substitution

Agreement in degrees below n is divisibility of the difference by xⁿ.
Composition preserves this agreement when the inner series have
constant term zero. Multiplying two such series improves the agreement
by one degree when both factors vary.
-/

namespace Conjectures.Reversion
open PowerSeries Finset
open scoped PowerSeries
noncomputable section
variable {R : Type*} [CommRing R]
abbrev PS (R : Type*) [CommRing R] := PowerSeries R
abbrev Vanish (a : PS R) := constantCoeff a=0
abbrev Close (n : ℕ) (a b : PS R) := X^n ∣ a-b

theorem close_iff (n : ℕ) (a b : PS R) :
    Close n a b ↔ ∀ i<n,coeff i a=coeff i b := by simp only [Close,X_pow_dvd_iff,map_sub,sub_eq_zero]

theorem close_refl (n : ℕ) (a : PS R) : Close n a a := by simp [Close]
theorem close_pow {n : ℕ} {a b : PS R} (h : Close n a b) (k : ℕ) : Close n (a^k) (b^k) :=
  h.trans (sub_dvd_pow_sub_pow a b k)

theorem coeff_comp (a f : PS R) (ha : Vanish a) (n : ℕ) :
    coeff n (subst a f)=∑ j∈range (n+1),coeff j f*coeff n (a^j) := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' ha)]
  have hb : Function.support (fun j => coeff j f • coeff n (a^j)) ⊆ (range (n+1) : Set ℕ) := by
    intro j hj
    by_contra h
    have lt : n<j := by change j∉range (n+1) at h; simp only [mem_range] at h; omega
    apply hj
    obtain ⟨p,ep⟩ := X_dvd_iff.mpr ha
    change coeff j f • coeff n (a^j)=0
    rw [ep,mul_pow,coeff_X_pow_mul',if_neg (by omega)]
    exact smul_zero _
  rw [finsum_eq_sum_of_support_subset _ hb]
  simp only [smul_eq_mul]

theorem comp_constant {a : PS R} (ha : Vanish a) (f : PS R) :
    constantCoeff (subst a f)=constantCoeff f := by
  rw [← coeff_zero_eq_constantCoeff_apply,coeff_comp _ _ ha]
  simp [coeff_zero_eq_constantCoeff_apply]

theorem close_comp {n : ℕ} {a b f g : PS R} (ha : Vanish a) (hb : Vanish b)
    (ab : Close n a b) (fg : Close n f g) : Close n (subst a f) (subst b g) := by
  apply (close_iff ..).mpr
  intro k hk
  rw [coeff_comp _ _ ha,coeff_comp _ _ hb]
  apply sum_congr rfl
  intro j hj
  rw [(close_iff ..).mp fg j (by simp only [mem_range] at hj; omega),
    (close_iff ..).mp (close_pow ab j) k hk]

end
end Conjectures.Reversion

/-! # Exponentiating finite sums of logarithms formally over the rationals -/

namespace Conjectures.GrammarLog
open PowerSeries Finset Reversion
open scoped PowerSeries
noncomputable section
abbrev S := ℚ⟦X⟧

def formalExp (f : S) := subst f (PowerSeries.exp ℚ)
def logOne : S := mk fun n => if n=0 then 0 else (-1:ℚ)^(n+1)/(n:ℚ)

theorem log_zero : Vanish logOne := by rw [Vanish,← coeff_zero_eq_constantCoeff_apply]; simp [logOne]
theorem ode_unique {f g z : S} (init : constantCoeff f=constantCoeff g)
    (d₁ : derivative ℚ f=f*z) (d₂ : derivative ℚ g=g*z) : f=g := by
  ext n
  induction n using Nat.strong_induction_on with | _ n ih
  cases n with
  | zero => simpa [coeff_zero_eq_constantCoeff_apply] using init
  | succ n =>
    apply mul_right_cancel₀ (show (n:ℚ)+1≠0 by positivity)
    rw [← coeff_derivative,← coeff_derivative,d₁,d₂,coeff_mul,coeff_mul]
    apply sum_congr rfl
    rintro ⟨i,j⟩ hij
    have e:=mem_antidiagonal.mp hij
    change i+j=n at e
    rw [ih i (by omega)]

theorem exp_init {f : S} (hf : Vanish f) : constantCoeff (formalExp f)=1 :=
  (comp_constant hf _).trans constantCoeff_exp

theorem exp_deriv {f : S} (hf : Vanish f) : derivative ℚ (formalExp f)=formalExp f*derivative ℚ f := by
  rw [formalExp,derivative_subst (HasSubst.of_constantCoeff_zero' hf),derivative_exp]

theorem exp_add {f g : S} (hf : Vanish f) (hg : Vanish g) :
    formalExp (f+g)=formalExp f*formalExp g := by
  have vs : Vanish (f+g) := by simp [Vanish,hf,hg]
  apply ode_unique (z:=derivative ℚ (f+g))
  · rw [exp_init vs,map_mul,exp_init hf,exp_init hg,one_mul]
  · exact exp_deriv vs
  · rw [Derivation.leibniz,exp_deriv hf,exp_deriv hg,map_add];simp only [smul_eq_mul];ring

theorem exp_zero : formalExp 0=1 := by
  have vz : Vanish (0:S) := by simp [Vanish]
  apply ode_unique (z:=0)
  · simp [exp_init vz]
  · simpa using exp_deriv vz
  · simp

theorem log_derivative (n : ℕ) : coeff n (derivative ℚ logOne)=(-1:ℚ)^n := by
  rw [coeff_derivative,logOne,coeff_mk,if_neg (Nat.succ_ne_zero _),pow_succ _ (n+1),pow_succ _ n]
  push_cast;field_simp

theorem base_exp : formalExp logOne=1+X := by
  apply ode_unique (z:=derivative ℚ logOne)
  · rw [exp_init log_zero];simp
  · exact exp_deriv log_zero
  · rw [map_add,derivative_one,derivative_X,zero_add,add_mul,one_mul]
    ext n
    cases n with
    | zero => rw [map_add,coeff_zero_X_mul,log_derivative];norm_num
    | succ n =>
      rw [map_add,coeff_succ_X_mul,log_derivative,log_derivative,pow_succ,coeff_one,if_neg (by omega)]
      ring

theorem subst_unit {a : S} (h : HasSubst a) : subst a (1:S)=1 := by
  rw [← coe_substAlgHom (R:=ℚ) h,map_one]

end
end Conjectures.GrammarLog

/-! # Hanna's exponential transform and exponential inputs

Multiplying coefficient n by (n−1)! converts an exponential generating
series into the logarithm of the required ordinary series. Addition of
inputs becomes multiplication. An input exp(jx) gives the reciprocal
linear factor 1/(1−jx).
-/

namespace Conjectures.HannaLog
open PowerSeries Finset Reversion
open scoped PowerSeries
noncomputable section
export OMA.S_oeis_a294115 (S ZS weight transform linear)

def phase (j : ℚ) := rescale j (exp ℚ)

theorem weight_zero_constant (f : S) : Vanish (weight f) := by
  rw [Vanish,←coeff_zero_eq_constantCoeff_apply,weight,coeff_mk,if_pos rfl]

theorem weight_add (f g : S) : weight (f+g)=weight f+weight g := by
  ext n
  simp only [weight,coeff_mk,map_add]
  split_ifs <;> ring

theorem transform_add (f g : S) : transform (f+g)=transform f*transform g := by
  unfold transform
  rw [weight_add]
  exact GrammarLog.exp_add (weight_zero_constant f) (weight_zero_constant g)

theorem transform_zero : transform 0=1 := by
  have h : weight 0=0 := by ext n; simp [weight]
  unfold transform
  rw [h]
  exact GrammarLog.exp_zero

theorem transform_initial (f : S) : constantCoeff (transform f)=1 :=
  GrammarLog.exp_init (weight_zero_constant f)

theorem transform_neg (f : S) : transform f*transform (-f)=1 := by
  rw [←transform_add,add_neg_cancel,transform_zero]

theorem phase_weight (j : ℚ) : weight (phase j)= -rescale (-j) GrammarLog.logOne := by
  ext n
  cases n with
  | zero =>
    rw [weight,coeff_mk,if_pos rfl,map_neg,coeff_rescale,GrammarLog.logOne,coeff_mk,if_pos rfl]
    simp
  | succ n =>
    simp only [weight,phase,coeff_mk,if_neg (Nat.succ_ne_zero _),Nat.add_one_sub_one,
      map_neg,coeff_rescale,coeff_exp,Algebra.algebraMap_self,RingHom.id_apply,GrammarLog.logOne]
    have sign : (-j)^(n+1)*(-1:ℚ)^(n+1+1)= -j^(n+1) := by
      rw [pow_succ (-1:ℚ) (n+1),←mul_assoc,←mul_pow]
      simp
    rw [←mul_div_assoc ((-j)^(n+1)) ((-1:ℚ)^(n+1+1)) _,sign,neg_div,neg_neg,Nat.factorial_succ]
    push_cast
    have h : (n.factorial:ℚ)≠0 := by positivity
    have hn : (n:ℚ)+1≠0 := by positivity
    field_simp <;> ring

theorem exp_scaled_log (a : ℚ) :
    GrammarLog.formalExp (rescale a GrammarLog.logOne)=1+C a*X := by
  have h := congrArg (rescale a) GrammarLog.base_exp
  rw [map_add,map_one,rescale_X] at h
  rw [rescale_eq_subst,GrammarLog.formalExp,subst_comp_subst_apply
    (HasSubst.of_constantCoeff_zero' GrammarLog.log_zero)] at h
  · simpa only [rescale_eq_subst,GrammarLog.formalExp] using h
  · apply HasSubst.of_constantCoeff_zero'
    simp

theorem transform_phase (j : ℚ) : transform (phase j)*linear j=1 := by
  have hz : Vanish (rescale (-j) GrammarLog.logOne) := by
    rw [Vanish,←coeff_zero_eq_constantCoeff_apply,coeff_rescale]
    simp [GrammarLog.logOne]
  have hn : Vanish (-rescale (-j) GrammarLog.logOne) := by simpa only [Vanish,map_neg,hz,neg_zero]
  unfold transform linear
  rw [phase_weight]
  change GrammarLog.formalExp _ * _=1
  rw [show (1-C j*X:S)=1+C (-j)*X by rw [map_neg];ring,← exp_scaled_log,← GrammarLog.exp_add hn hz,
    neg_add_cancel,GrammarLog.exp_zero]

theorem phase_add (a b : ℚ) : phase a*phase b=phase (a+b) :=
  exp_mul_exp_eq_exp_add a b

theorem phase_zero : phase 0=1 := by
  ext n
  cases n <;> simp [phase,coeff_rescale,coeff_one]

end
end Conjectures.HannaLog

/-! # Integrality via finite sums of exponential functions

At each degree, only a finite truncation of the integral inverse series
contributes. Each integral multiple of exp(jx)(exp(x)−1)^k has an
integral transform by induction on k. Formal substitution preserves
agreement through the truncation degree.
-/

namespace Conjectures.HannaLog
open PowerSeries Finset Reversion
open scoped PowerSeries
noncomputable section

export OMA.S_oeis_a294115 (liftZ)
def unitStep : S := exp ℚ-1

theorem unitStep_vanish : Vanish unitStep := by simp [unitStep,Vanish]

theorem transform_ne (f : S) : transform f≠0 := by
  intro h
  have e:=transform_initial f
  rw [h,map_zero] at e
  exact zero_ne_one e

theorem lift_inv {z : ZS} {f g : S} (hz : liftZ z=f)
    (hc : constantCoeff f=1) (hfg : f*g=1) : ∃ w : ZS,liftZ w=g := by
  have c : ((constantCoeff z : ℤ):ℚ)=1 := by
    rw [←hz,←coeff_zero_eq_constantCoeff_apply,liftZ,coeff_map,coeff_zero_eq_constantCoeff_apply] at hc
    exact hc
  have cz : constantCoeff z=1 := by exact_mod_cast c
  refine ⟨invOfUnit z 1,?_⟩
  have ne : f≠0 := by intro h;rw [h,map_zero] at hc;exact zero_ne_one hc
  apply mul_left_cancel₀ ne
  calc f*liftZ (invOfUnit z 1) = liftZ (z*invOfUnit z 1) := by rw [map_mul,hz]
       _ = 1 := by rw [mul_invOfUnit z 1 cz,map_one]
       _ = f*g := hfg.symm

def integralInputs : AddSubgroup S where
  carrier := {f | ∃ z : ZS,liftZ z=transform f}
  zero_mem' := ⟨1,by rw [map_one,transform_zero]⟩
  add_mem' := by
    rintro f g ⟨z,hz⟩ ⟨w,hw⟩
    exact ⟨z*w,by rw [map_mul,hz,hw,transform_add]⟩
  neg_mem' := by
    rintro f ⟨z,hz⟩
    exact lift_inv hz (transform_initial f) (transform_neg f)

theorem phase_integral (j : ℤ) : phase (j:ℚ)∈integralInputs := by
  apply lift_inv (z:=1-C j*X) (f:=linear (j:ℚ))
  · simp [liftZ,linear]
  · simp [linear]
  · rw [mul_comm,transform_phase]

theorem translated_powers (k : ℕ) (j : ℤ) :
    phase (j:ℚ)*unitStep^k∈integralInputs := by
  induction k generalizing j with
  | zero => simpa using phase_integral j
  | succ k ih =>
    have e : phase (j:ℚ)*exp ℚ=phase ((j+1:ℤ):ℚ) := by
      have h:=phase_add (j:ℚ) 1
      simpa [phase] using h
    have h : phase (j:ℚ)*unitStep^(k+1)=
        phase ((j+1:ℤ):ℚ)*unitStep^k-phase (j:ℚ)*unitStep^k := by
      rw [←e,pow_succ,show unitStep=exp ℚ-1 from rfl]
      ring
    rw [h]
    exact integralInputs.sub_mem (ih (j+1)) (ih j)

theorem weighted_powers (z : ℤ) (k : ℕ) :
    C (z:ℚ)*unitStep^k∈integralInputs := by
  have p := translated_powers k 0
  have p' : unitStep^k∈integralInputs := by simpa [phase_zero] using p
  have e:=integralInputs.zsmul_mem p' z
  simpa only [zsmul_eq_mul,map_intCast] using e

def approx (h : ZS) (N : ℕ) : S := ∑ k∈range N,C ((coeff k h:ℤ):ℚ)*unitStep^k

theorem approx_integral (h : ZS) (N : ℕ) : approx h N∈integralInputs :=
  integralInputs.sum_mem fun k _ => weighted_powers _ k

theorem approx_close (h : ZS) (N : ℕ) :
    Close N ((liftZ h).subst unitStep) (approx h N) := by
  apply (close_iff ..).mpr
  intro n hn
  rw [coeff_comp _ _ unitStep_vanish,approx,map_sum]
  simp only [liftZ,coeff_map,Int.coe_castRingHom,coeff_C_mul]
  apply Finset.sum_subset (Finset.range_mono (by omega : n+1 ≤ N))
  intro k hk hkn
  have hnk : n < k := by simp only [mem_range] at hkn;omega
  obtain ⟨u,hu⟩:=X_dvd_iff.mpr unitStep_vanish
  rw [hu,mul_pow,coeff_X_pow_mul',if_neg (by omega),mul_zero]

theorem transform_close {N : ℕ} {f g : S} (h : Close N f g) :
    Close N (transform f) (transform g) := by
  apply close_comp (weight_zero_constant f) (weight_zero_constant g) _ (close_refl ..)
  apply (close_iff ..).mpr
  intro n hn
  simp only [weight,coeff_mk,(close_iff ..).mp h n hn]

theorem integral_substitution (h : ZS) : (liftZ h).subst unitStep∈integralInputs := by
  classical
  have each (n : ℕ) : ∃ z : ℤ,(z:ℚ)=coeff n (transform ((liftZ h).subst unitStep)) := by
    obtain ⟨z,hz⟩:=approx_integral h (n+1)
    refine ⟨coeff n z,?_⟩
    have e:= (close_iff ..).mp (transform_close (approx_close h (n+1))) n (by omega)
    rw [←hz] at e
    simpa [liftZ,coeff_map] using e.symm
  refine ⟨mk (fun n => (each n).choose),?_⟩
  ext n
  simpa [liftZ,coeff_map] using (each n).choose_spec

end
end Conjectures.HannaLog

/-! # Reversion of the logarithm of an integral series

The inverse of G−1 exists over the integers whenever G(0)=G′(0)=1.
Composing this inverse with exp(x)−1 gives the two-sided inverse of
log G. Both substitution identities and uniqueness are proved here.
-/

namespace Conjectures.HannaLog
open PowerSeries Finset Reversion
open scoped PowerSeries
noncomputable section

export OMA.S_oeis_a294115 (IsReverse)

theorem reverse_unique {f a b : S} (hf : Vanish f) (ha : IsReverse f a)
    (hb : IsReverse f b) : a=b := by
  have h:=congrArg (subst b : S → S) ha.2.2
  rw [subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' hf)
    (HasSubst.of_constantCoeff_zero' hb.1),hb.2.1,X_subst,
    subst_X (HasSubst.of_constantCoeff_zero' hb.1)] at h
  exact h

theorem logOne_eq : GrammarLog.logOne=log ℚ := by
  ext n
  simp [GrammarLog.logOne,coeff_log]

theorem exp_log_right : unitStep.subst (log ℚ)=X := by
  have h := GrammarLog.base_exp
  change (exp ℚ).subst GrammarLog.logOne=1+X at h
  rw [logOne_eq] at h
  rw [unitStep,subst_sub HasSubst.log,h,GrammarLog.subst_unit HasSubst.log]
  ring

private theorem reverse_inverse {a u : S} (ha : Vanish a) (h₁ : coeff 1 a=1) (e : subst a u=X) :
    subst u a=X := by
  have unit : IsUnit (coeff 1 a) := h₁ ▸ isUnit_one
  let v := a.substInvOfIsUnit unit
  have hvs : HasSubst v := HasSubst.substInvOfIsUnit ..
  have hl : subst v a=X := subst_substInvOfIsUnit_right _ ha _
  have eq := congrArg (subst v) e
  rw [subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' ha) hvs,hl,X_subst,subst_X hvs] at eq
  rw [eq,hl]

theorem log_exp_right : (log ℚ).subst unitStep=X :=
  reverse_inverse constantCoeff_log coeff_one_log exp_log_right

theorem lifted_vanish {f : ZS} (h : Vanish f) : Vanish (liftZ f) := by
  rw [Vanish,←coeff_zero_eq_constantCoeff_apply,liftZ,coeff_map,coeff_zero_eq_constantCoeff_apply,h]
  rfl

theorem lifted_inverse {p h : ZS} (hp : Vanish p) (hh : Vanish h)
    (e : p.subst h=X) : (liftZ p).subst (liftZ h)=X := by
  calc (liftZ p).subst (liftZ h)=liftZ (p.subst h) :=
         (PowerSeries.map_subst (h:=Int.castRingHom ℚ) (HasSubst.of_constantCoeff_zero' hh) p).symm
       _ = X := by rw [e];simp [liftZ]

theorem log_reversion {g : ZS} (hg : constantCoeff g=1) (g₁ : coeff 1 g=1) :
    ∃ l : S,IsReverse (logOf (liftZ g)) l ∧ l∈integralInputs ∧
      ∀ b : S,IsReverse (logOf (liftZ g)) b → b=l := by
  let p := g-1
  have hp : Vanish p := by simp [p,Vanish,hg]
  have hu : IsUnit (coeff 1 p) := by simpa [p,coeff_one,g₁] using (isUnit_one : IsUnit (1:ℤ))
  let h := p.substInvOfIsUnit hu
  have hh : Vanish h := constantCoeff_substInvOfIsUnit ..
  have ph := lifted_inverse hp hh (subst_substInvOfIsUnit_right p hp hu)
  have hp' := lifted_inverse hh hp (subst_substInvOfIsUnit_left p hp hu)
  let l := (liftZ h).subst unitStep
  have hl : Vanish l := (comp_constant unitStep_vanish _).trans (lifted_vanish hh)
  have hs := HasSubst.of_constantCoeff_zero' hl
  have hps := HasSubst.of_constantCoeff_zero' (lifted_vanish hp)
  have hhs := HasSubst.of_constantCoeff_zero' (lifted_vanish hh)
  have hes := HasSubst.of_constantCoeff_zero' unitStep_vanish
  have hlog : logOf (liftZ g)=(log ℚ).subst (liftZ p) := by
    rw [logOf_eq,show liftZ p=liftZ g-1 by simp [p]]
  have hv : Vanish (logOf (liftZ g)) := by
    rw [hlog]
    exact (comp_constant (lifted_vanish hp) _).trans constantCoeff_log
  have hls := HasSubst.of_constantCoeff_zero' hv
  have inv : IsReverse (logOf (liftZ g)) l := by
    refine ⟨hl,?_,?_⟩
    · rw [hlog,subst_comp_subst_apply hps hs]
      have t : (liftZ p).subst l=unitStep := by
        change (liftZ p).subst ((liftZ h).subst unitStep)=unitStep
        rw [←subst_comp_subst_apply hhs hes,ph,subst_X hes]
      rw [t,log_exp_right]
    · change PowerSeries.subst (logOf (liftZ g)) (PowerSeries.subst unitStep (liftZ h))=X
      rw [subst_comp_subst_apply hes hls]
      have t : unitStep.subst (logOf (liftZ g))=liftZ p := by
        rw [hlog,←subst_comp_subst_apply HasSubst.log hps,exp_log_right,subst_X hps]
      rw [t,hp']
  exact ⟨l,inv,integral_substitution h,fun _ hb => reverse_unique hv hb inv⟩

theorem original_substitution {g l : S} (hg : constantCoeff g=1)
    (hl : IsReverse (logOf g) l) : g.subst l=exp ℚ := by
  have hp : Vanish (g-1) := by simp [Vanish,hg]
  have hs := HasSubst.of_constantCoeff_zero' hl.1
  have h := hl.2.1
  rw [logOf_eq,subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' hp) hs] at h
  have v : Vanish ((g-1).subst l) := (comp_constant hl.1 _).trans hp
  have eq:=congrArg (fun z : S => unitStep.subst z) h
  rw [←subst_comp_subst_apply HasSubst.log (HasSubst.of_constantCoeff_zero' v),
    exp_log_right,subst_X (HasSubst.of_constantCoeff_zero' v),X_subst,
    subst_sub hs,GrammarLog.subst_unit hs] at eq
  change g.subst l-1=exp ℚ-1 at eq
  linear_combination eq

end
end Conjectures.HannaLog

/-! # Hanna's two logarithmic-reversion conjectures (A294115)

Every normalized integral series yields an integral ordinary generating
series under Hanna's transform. For G = 1 + x G^m, the reverted logarithm
is exp((1−m)x)−exp(−mx). The transformed generating function is therefore
(1+mx)/(1+(m−1)x). The theorem covers every integer m.
-/

namespace Conjectures.HannaLog
open PowerSeries Reversion
open scoped PowerSeries
noncomputable section

export OMA.S_oeis_a294115 (FussEquation rationalPower)

theorem integer_shift (m : ℤ) : -(m:ℚ)+(m.toNat:ℚ)=((-m).toNat:ℚ) := by
  exact_mod_cast (show -m+(m.toNat:ℤ)=((-m).toNat:ℤ) by omega)

theorem reversed_fuss (m : ℤ) {g l : S} (hg : constantCoeff g=1)
    (he : FussEquation m g) (hl : IsReverse (logOf g) l) :
    l=phase (1-(m:ℚ))-phase (-(m:ℚ)) := by
  have hs := HasSubst.of_constantCoeff_zero' hl.1
  have e:=congrArg (subst l : S → S) he
  simp only [subst_mul hs,subst_sub hs,subst_pow hs,subst_X hs,
    GrammarLog.subst_unit hs,original_substitution hg hl] at e
  have tb : phase (-(m:ℚ))*(exp ℚ)^m.toNat=(exp ℚ)^(-m).toNat := by
    rw [exp_pow_eq_rescale_exp,exp_pow_eq_rescale_exp]
    exact (phase_add _ _).trans (congrArg phase (integer_shift m))
  have z : exp ℚ≠0 := (isUnit_exp ℚ).ne_zero
  apply mul_right_cancel₀ (pow_ne_zero m.toNat z)
  calc l*(exp ℚ)^m.toNat = (exp ℚ-1)*(exp ℚ)^(-m).toNat := e.symm
       _ = ((exp ℚ-1)*phase (-(m:ℚ)))*(exp ℚ)^m.toNat := by rw [mul_assoc,tb]
       _ = _ := by
         have h : exp ℚ*phase (-(m:ℚ))=phase (1-(m:ℚ)) := by
           simpa [phase,sub_eq_add_neg] using phase_add 1 (-(m:ℚ))
         rw [sub_mul,one_mul,h]

theorem closed_difference (m : ℚ) {l : S} (rev : l=phase (1-m)-phase (-m)) :
    transform l*linear (1-m)=linear (-m) := by
  have e : transform l*transform (phase (-m))=transform (phase (1-m)) := by
    rw [←transform_add,rev,sub_add_cancel]
  apply mul_right_cancel₀ (transform_ne (phase (-m)))
  calc (transform l*linear (1-m))*transform (phase (-m)) =
      (transform l*transform (phase (-m)))*linear (1-m) := by ring
       _ = 1 := by rw [e,transform_phase]
       _ = _ := by rw [mul_comm (linear _) _,transform_phase]

theorem rational_fuss (m : ℚ) {g l : S} (hg : constantCoeff g=1)
    (he : g=1+X*rationalPower g m) (hl : IsReverse (logOf g) l) :
    transform l*linear (1-m)=linear (-m) := by
  have hs:=HasSubst.of_constantCoeff_zero' hl.1
  have hv : Vanish (C m*logOf g) := by simp [Vanish,constantCoeff_logOf hg]
  have pw : (rationalPower g m).subst l=phase m := by
    rw [rationalPower,subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' hv) hs,
      subst_mul hs,subst_C,hl.2.1,phase,rescale_eq_subst,smul_eq_C_mul]
    rfl
  have e:=congrArg (subst l : S → S) he
  rw [original_substitution hg hl,subst_add hs,GrammarLog.subst_unit hs,subst_mul hs,subst_X hs,pw] at e
  have t : l*phase m=exp ℚ-1 := by rw [e];ring
  have inv : phase m*phase (-m)=1 := by rw [phase_add,add_neg_cancel,phase_zero]
  have shift : exp ℚ*phase (-m)=phase (1-m) := by
    simpa [phase,sub_eq_add_neg] using phase_add 1 (-m)
  apply closed_difference
  calc l = l*(phase m*phase (-m)) := by rw [inv,mul_one]
       _ = (exp ℚ-1)*phase (-m) := by rw [←mul_assoc,t]
       _ = _ := by rw [sub_mul,one_mul,shift]

/-- The integral-series conclusion includes existence and uniqueness of the
reverted logarithm. The second identity is expressed without series division. -/
theorem hanna_logarithmic_reversion :
    (∀ g : ZS,constantCoeff g=1 → coeff 1 g=1 →
      ∃ l : S,IsReverse (logOf (liftZ g)) l ∧ (∃ z : ZS,liftZ z=transform l) ∧
        ∀ b : S,IsReverse (logOf (liftZ g)) b → b=l) ∧
    (∀ (m : ℤ) (g l : S),constantCoeff g=1 → FussEquation m g →
      IsReverse (logOf g) l → transform l*linear (1-(m:ℚ))=linear (-(m:ℚ))) ∧
    (∀ (m : ℚ) (g l : S),constantCoeff g=1 → g=1+X*rationalPower g m →
      IsReverse (logOf g) l → transform l*linear (1-m)=linear (-m)) :=
  ⟨fun _ hg h₁ => log_reversion hg h₁,
   fun m _ _ hg he hl => closed_difference _ (reversed_fuss m hg he hl),
   fun m _ _ hg he hl => rational_fuss m hg he hl⟩

end
end Conjectures.HannaLog

theorem OMA.solution : type_of% @OMA.S_oeis_a294115.main :=
  Conjectures.HannaLog.hanna_logarithmic_reversion
