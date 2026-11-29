import OMAStatements.S_oeis_a381932
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.Algebra.Polynomial.Roots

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
theorem close_add {n : ℕ} {a b f g : PS R} (h : Close n a b) (k : Close n f g) :
    Close n (a+f) (b+g) := by
  convert dvd_add h k using 1 <;> ring
theorem close_sub {n : ℕ} {a b f g : PS R} (h : Close n a b) (k : Close n f g) :
    Close n (a-f) (b-g) := by
  change X^n ∣ (a-f)-(b-g)
  rw [show (a-f)-(b-g)=(a-b)-(f-g) by ring]
  exact dvd_sub h k
theorem close_const_mul {n : ℕ} (c : PS R) {a b : PS R} (h : Close n a b) :
    Close n (c*a) (c*b) := by simpa only [Close,← mul_sub] using dvd_mul_of_dvd_right h c

theorem close_prod {n : ℕ} {a b f g : PS R} (h : Close n a b) (k : Close n f g)
    (ha : Vanish a) (hg : Vanish g) : Close (n+1) (a*f) (b*g) := by
  have p := mul_dvd_mul (X_dvd_iff.mpr ha) k
  have q := mul_dvd_mul h (X_dvd_iff.mpr hg)
  rw [← pow_succ'] at p
  rw [← pow_succ] at q
  convert dvd_add p q using 1 <;> ring

theorem close_pow {n : ℕ} {a b : PS R} (h : Close n a b) (k : ℕ) : Close n (a^k) (b^k) :=
  h.trans (sub_dvd_pow_sub_pow a b k)

theorem vanish_pow {a : PS R} (h : Vanish a) {k : ℕ} (hk : 0<k) : Vanish (a^k) := by
  simp only [Vanish,map_pow,h,zero_pow hk.ne']

theorem close_pow_succ {n : ℕ} {a b : PS R} (h : Close n a b) (ha : Vanish a) (hb : Vanish b)
    (j : ℕ) (hj : 0<j) : Close (n+1) (a^(j+1)) (b^(j+1)) := by
  rw [pow_succ,pow_succ]
  exact close_prod (close_pow h j) h (vanish_pow ha hj) hb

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

/-! # The first two surviving coefficients of a forward difference of iterates -/
namespace Conjectures.ExpIteration
open PowerSeries Finset
open scoped PowerSeries
noncomputable section

export OMA.S_oeis_a381932 (E)

def U : ℚ⟦X⟧ := mk (fun j => 1/((j+1).factorial:ℚ))

theorem E_factor : E=X*U := by
  ext n
  cases n with
  | zero => simp [E,coeff_zero_eq_constantCoeff_apply,constantCoeff_exp]
  | succ n => simp [E,U,coeff_exp,coeff_succ_X_mul]

theorem E_vanish : constantCoeff E=0 := by simp [E_factor]
theorem E_sub : HasSubst E := HasSubst.of_constantCoeff_zero' E_vanish

def act : Module.End ℚ ℚ⟦X⟧ := (substAlgHom (R:=ℚ) E_sub).toLinearMap
def delta : Module.End ℚ ℚ⟦X⟧ := act-1
def diff (k : ℕ) : ℚ⟦X⟧ := (delta^k) X

theorem act_eq (v : ℚ⟦X⟧) : act v=subst E v := congrFun (coe_substAlgHom E_sub) v

theorem U_zero : constantCoeff U=1 := by rw [←coeff_zero_eq_constantCoeff_apply];norm_num [U,Nat.factorial]
theorem U_one : coeff 1 U=1/2 := by norm_num [U,Nat.factorial]
theorem U_two : coeff 2 U=1/6 := by norm_num [U,Nat.factorial]

theorem two_product (f g : ℚ⟦X⟧) :
    coeff 2 (f*g)=constantCoeff f*coeff 2 g+coeff 1 f*coeff 1 g+coeff 2 f*constantCoeff g := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [sum_range_succ,coeff_zero_eq_constantCoeff_apply,add_assoc]

theorem U_pow_one (d : ℕ) : coeff 1 (U^d)=(d:ℚ)/2 := by
  rw [coeff_one_pow,U_one,U_zero,one_pow];ring

theorem U_pow_two (d : ℕ) : coeff 2 (U^d)=(d:ℚ)/6+d*(d-1:ℚ)/8 := by
  induction d with
  | zero => norm_num
  | succ d ih =>
    rw [pow_succ,two_product,ih,U_pow_one,map_pow,U_zero,U_one,U_two,one_pow]
    push_cast;ring

theorem act_jets (v : ℚ⟦X⟧) :
    constantCoeff (act v)=constantCoeff v ∧ coeff 1 (act v)=coeff 1 v ∧
    coeff 2 (act v)=coeff 2 v+coeff 1 v/2 := by
  rw [act_eq]
  refine ⟨Conjectures.Reversion.comp_constant E_vanish v,?_,?_⟩
  · rw [Conjectures.Reversion.coeff_comp E v E_vanish]
    simp [sum_range_succ,E,coeff_exp]
  · rw [Conjectures.Reversion.coeff_comp E v E_vanish]
    simp [sum_range_succ,two_product,pow_two,E,coeff_exp,constantCoeff_exp]
    ring

theorem delta_step (d : ℕ) (v : ℚ⟦X⟧) :
    ∃ w : ℚ⟦X⟧, delta (X^d*v)=X^(d+1)*w ∧
    constantCoeff w=d/2*constantCoeff v ∧
    coeff 1 w=(d/6+d*(d-1:ℚ)/8)*constantCoeff v+(d+1)/2*coeff 1 v := by
  let z := U^d*act v-v
  obtain ⟨v0,v1,v2⟩ := act_jets v
  have z0 : constantCoeff z=0 := by simp [z,U_zero,v0]
  obtain ⟨w,hw⟩ := X_dvd_iff.mpr z0
  refine ⟨w,?_,?_,?_⟩
  · change act (X^d*v)-X^d*v=_
    rw [act_eq]
    rw [subst_mul E_sub,subst_pow E_sub,subst_X E_sub,E_factor,mul_pow,pow_succ]
    rw [show subst (X*U) v=act v by rw [←E_factor,act_eq]]
    rw [mul_assoc,←mul_sub,mul_assoc];exact congrArg (fun u => X^d*u) hw
  · have h := congrArg (coeff 1) hw
    simpa [z,coeff_one_mul,map_pow,U_zero,U_pow_one,v0,v1,
      coeff_succ_X_mul,coeff_zero_eq_constantCoeff_apply] using h.symm
  · have h := congrArg (coeff 2) hw
    rw [show coeff 2 (X*w)=coeff 1 w from coeff_succ_X_mul 1 w] at h
    rw [show coeff 2 z=coeff 2 (U^d*act v)-coeff 2 v by simp [z],two_product,map_pow,U_zero,one_pow,one_mul,U_pow_one,U_pow_two,v0,v1,v2] at h
    linarith

end
end Conjectures.ExpIteration

/-! # The first two coefficients of each forward difference -/
namespace Conjectures.ExpIteration
open PowerSeries Finset
open scoped PowerSeries
noncomputable section

def leading (k : ℕ) : ℚ := k.factorial/(2:ℚ)^k
def second (k : ℕ) : ℚ := leading (k+1)*((k:ℚ)/2-(harmonic (k+1)-1)/3)
def difference (k : ℕ) : ℚ⟦X⟧ := (delta^k) X

theorem lead_next (k : ℕ) : leading (k+1)=(k+1)/2*leading k := by
  simp only [leading,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ]
  ring

theorem second_next (k : ℕ) : second (k+1)=
    ((k+1)/6+(k+1)*k/8)*leading k+(k+2)/2*second k := by
  have nz : (k:ℚ)+2≠0 := by positivity
  rw [second,second,lead_next (k+1),harmonic_succ (k+1),lead_next k]
  push_cast
  rw [show (k:ℚ)+1+1=k+2 by ring]
  field_simp
  ring

theorem diff_factor (k : ℕ) : ∃ v : ℚ⟦X⟧, difference k=X^(k+1)*v ∧
    constantCoeff v=leading k ∧ coeff 1 v=second k := by
  induction k with
  | zero =>
    refine ⟨1,by simp [difference],by simp [leading],?_⟩
    simp [second,harmonic_succ,harmonic_zero]
  | succ k ih =>
    obtain ⟨v,h,h₀,h₁⟩ := ih
    obtain ⟨w,hw,lw,sw⟩ := delta_step (k+1) v
    refine ⟨w,?_,?_,?_⟩
    · rw [difference,pow_succ',Module.End.mul_apply,←difference,h,hw]
    · rw [lw,h₀,lead_next];push_cast;ring
    · rw [sw,h₀,h₁,second_next];push_cast;ring

theorem diff_low (k j : ℕ) (hj : j≤k) : coeff j (difference k)=0 := by
  obtain ⟨v,e,_,_⟩ := diff_factor k
  simp [e,coeff_X_pow_mul',show ¬k+1≤j by omega]

theorem diff_leading (k : ℕ) : coeff (k+1) (difference k)=leading k := by
  obtain ⟨v,e,h,_⟩ := diff_factor k
  simpa [e,coeff_X_pow_mul',coeff_zero_eq_constantCoeff_apply] using h

theorem diff_second (k : ℕ) : coeff (k+2) (difference k)=second k := by
  obtain ⟨v,e,_,h⟩ := diff_factor k
  rw [e,coeff_X_pow_mul',if_pos (by omega),show k+2-(k+1)=1 by omega,h]

end
end Conjectures.ExpIteration

/-! # Newton interpolation of the actual functional iterates -/
namespace Conjectures.ExpIteration
open Finset PowerSeries
open scoped PowerSeries Polynomial
noncomputable section

export OMA.S_oeis_a381932 (iterateExp)

theorem iterate_act (t : ℕ) : iterateExp t=(act^t) X := by
  induction t with
  | zero => rfl
  | succ t ih => rw [iterateExp,ih,pow_succ',Module.End.mul_apply,act_eq]

theorem newton_sum (t : ℕ) : iterateExp t=∑ j∈range (t+1),t.choose j • difference j := by
  have h := LinearMap.congr_fun ((Commute.one_right delta).add_pow t) (X:ℚ⟦X⟧)
  rw [show delta+1=act by simp [delta]] at h
  simpa [iterate_act,difference,-nsmul_eq_mul] using h

def newton (j : ℕ) : ℚ[X] := Polynomial.C (1/(j.factorial:ℚ))*descPochhammer ℚ j

theorem newton_eval (t j : ℕ) : (newton j).eval (t:ℚ)=t.choose j := by
  rw [newton,Polynomial.eval_mul,Polynomial.eval_C,descPochhammer_eval_eq_descFactorial,Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  field_simp

def row (n : ℕ) : ℚ[X] := ∑ j∈range (n+1),
    Polynomial.C (coeff (n+1) (difference j))*newton j

theorem row_eval (n t : ℕ) : (row n).eval (t:ℚ)=coeff (n+1) (iterateExp t) := by
  have sm (a : ℕ) (f : ℚ⟦X⟧) : coeff (n+1) (a • f)=(a:ℚ)*coeff (n+1) f := by rw [map_nsmul,nsmul_eq_mul]
  rw [row,Polynomial.eval_finsetSum,newton_sum,map_sum]
  simp only [Polynomial.eval_mul,Polynomial.eval_C,newton_eval,sm]
  simp_rw [mul_comm (coeff (n+1) (difference _))]
  rcases le_total n t with h|h
  · apply sum_subset_zero_on_sdiff (range_mono (by omega : n+1≤t+1)) _ (fun _ _ => rfl)
    intro j hj
    have j' := mem_sdiff.mp hj
    have lt : n<j := by have := j'.2;simp only [mem_range] at this;omega
    rw [diff_low j (n+1) (by omega),mul_zero]
  · symm
    apply sum_subset_zero_on_sdiff (range_mono (by omega : t+1≤n+1)) _ (fun _ _ => rfl)
    intro j hj
    have j' := mem_sdiff.mp hj
    have lt : t<j := by have := j'.2;simp only [mem_range] at this;omega
    simp [Nat.choose_eq_zero_of_lt lt]

theorem newton_above (n j : ℕ) (h : j<n) : (newton j).coeff n=0 := by
  rw [newton,Polynomial.coeff_C_mul,Polynomial.coeff_eq_zero_of_natDegree_lt
    (by rw [descPochhammer_natDegree];exact h),mul_zero]

theorem newton_top (j : ℕ) : (newton j).coeff j=1/(j.factorial:ℚ) := by
  have h := (monic_descPochhammer ℚ j).coeff_natDegree
  rw [descPochhammer_natDegree] at h
  simp [newton,h]

theorem poch_second (j : ℕ) : (descPochhammer ℚ (j+1)).coeff j= -((j+1)*j:ℚ)/2 := by
  induction j with
  | zero => simp [descPochhammer_succ_right]
  | succ j ih =>
    have h := (monic_descPochhammer ℚ (j+1)).coeff_natDegree
    rw [descPochhammer_natDegree] at h
    rw [descPochhammer_succ_right ℚ (j+1),mul_sub,Polynomial.coeff_sub,Polynomial.coeff_mul_X,
      ←Polynomial.C_eq_natCast,Polynomial.coeff_mul_C,h,ih]
    push_cast;ring

theorem row_second (j : ℕ) : (row (j+1)).coeff j= -((j+1)/(3*2^(j+1)):ℚ)*(harmonic (j+1)-1) := by
  rw [row,sum_range_succ,sum_range_succ]
  simp only [Polynomial.coeff_add,Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul]
  rw [sum_eq_zero (fun i hi => by rw [newton_above j i (mem_range.mp hi),mul_zero]),zero_add,
    diff_second,diff_leading,newton_top,newton,Polynomial.coeff_C_mul,poch_second]
  simp only [second,leading,Nat.factorial_succ]
  push_cast
  field_simp
  ring

end
end Conjectures.ExpIteration

/-! # A381932. The subleading coefficient of the iterated exponential

Scheuerle's proposed numerator comparison fails with both the published
offset of A064169 and a one-place shift that matches the initial data.
-/
namespace Conjectures.ExpIteration
open PowerSeries
open scoped PowerSeries Polynomial
noncomputable section

export OMA.S_oeis_a381932 (represents harmonicDifference)

theorem row_unique {n : ℕ} {p : ℚ[X]} (hp : represents n p) : p=row n := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective (Nat.cast_injective (R:=ℚ))).mono
  rintro _ ⟨t,rfl⟩
  exact (hp t).trans (row_eval n t).symm

theorem main :
    (∀ n : ℕ, ∃! p : ℚ[X], represents n p) ∧
    (∀ j : ℕ, ∀ p : ℚ[X], represents (j+1) p →
      p.coeff j= -((j+1)/(3*2^(j+1)):ℚ)*(harmonic (j+1)-1)) ∧
    (∀ p : ℚ[X], represents 2 p → |(p.coeff 1).num|=1 ∧ harmonicDifference 1=0) ∧
    (∀ p : ℚ[X], represents 20 p → |(p.coeff 19).num|=201578155 ∧
      harmonicDifference 20=40315631) := by
  refine ⟨fun n => ⟨row n,row_eval n,fun _ h => row_unique h⟩,
    fun j p hp => row_unique hp ▸ row_second j,?_,?_⟩
  · intro p hp
    rw [row_unique hp,row_second 1]
    decide +kernel
  · intro p hp
    rw [row_unique hp,row_second 19]
    decide +kernel

end
end Conjectures.ExpIteration

theorem OMA.solution : type_of% @OMA.S_oeis_a381932.main := Conjectures.ExpIteration.main
