import OMAStatements.S_oeis_a153197
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Tactic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.WellKnown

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

/-! # Binomial and padded INVERT transforms

The ordinary generating series of the binomial transform is
`(1-X)⁻¹ f(X/(1-X))`. Prepending a 1 before and after the INVERT
operation gives `(1-X-X² f)⁻¹`, with the indexing of OEIS A153197.
The parameterized version prepends the integer b in the linear term.
-/

namespace Conjectures.Bessel
open PowerSeries Conjectures.Reversion
open scoped PowerSeries
noncomputable section
export OMA.S_oeis_a153197 (S geom binom strip truncation jacobi firstBinom firstInvert)

theorem geom_spec : (1-X)*geom=1 := PowerSeries.mul_inv_cancel _ (by simp)
theorem strip_spec (b : ℕ) (f : S) : (1-(b:S)*X-X^2*f)*strip b f=1 :=
  PowerSeries.mul_inv_cancel _ (by simp)

theorem strip_unique (b : ℕ) (f t : S) (h : (1-(b:S)*X-X^2*f)*t=1) : t=strip b f := by
  calc
    t = ((1-(b:S)*X-X^2*f)*strip b f)*t := by rw [strip_spec,one_mul]
    _ = ((1-(b:S)*X-X^2*f)*t)*strip b f := by ring
    _ = _ := by rw [h,one_mul]

theorem strip_close {n : ℕ} (b : ℕ) {f g : S} (h : Close n f g) :
    Close (n+2) (strip b f) (strip b g) := by
  obtain ⟨u,hu⟩ := h
  refine ⟨u*strip b f*strip b g,?_⟩
  calc
    strip b f-strip b g =
      ((1-(b:S)*X-X^2*g)*strip b g)*strip b f-
      ((1-(b:S)*X-X^2*f)*strip b f)*strip b g := by rw [strip_spec,strip_spec];ring
    _ = X^2*(f-g)*strip b f*strip b g := by ring
    _ = _ := by rw [hu,pow_add];ring

private theorem arg_zero : constantCoeff (X*geom)=0 := by simp

theorem binom_close {n : ℕ} {f g : S} (h : Close n f g) : Close n (binom f) (binom g) :=
  close_const_mul _ (close_comp arg_zero arg_zero (close_refl ..) h)

theorem binom_zero : binom 0=0 := by
  have hs := HasSubst.of_constantCoeff_zero' arg_zero
  simp [binom,← coe_substAlgHom hs]

theorem binom_strip (b : ℕ) (f : S) : binom (strip b f)=strip (b+1) (binom f) := by
  apply strip_unique
  have hs := HasSubst.of_constantCoeff_zero' arg_zero
  let H : S →ₐ[ℚ] S := substAlgHom hs
  have e := congrArg H (strip_spec b f)
  simp only [map_mul,map_sub,map_one,map_pow,map_natCast] at e
  have hx : H X = X*geom := by rw [show H X = subst (X*geom) (X:S) by simp [H,coe_substAlgHom],subst_X hs]
  rw [hx] at e
  simp only [binom,← coe_substAlgHom hs]
  change (1-((b+1:ℕ):S)*X-X^2*(geom*H f))*(geom*H (strip b f))=1
  push_cast
  calc
    _ = (1-(b:S)*(X*geom)-(X*geom)^2*H f)*H (strip b f) := by
      linear_combination (H (strip b f))*geom_spec
    _ = _ := e

end
end Conjectures.Bessel

/-! # The Jacobi continued fraction of the Bessel numbers

Its successive linear coefficients are 1, 2, 3, …, and every quadratic
numerator is X². A depth-d truncation determines all coefficients below
degree 2d. Shifting every linear coefficient up by one implements the
binomial transform.
-/

namespace Conjectures.Bessel
open PowerSeries Conjectures.Reversion
open scoped PowerSeries
noncomputable section



theorem truncations_agree (d k b : ℕ) : Close (2*d) (truncation b d) (truncation b (d+k)) := by
  induction d generalizing b with
  | zero => simp [Close]
  | succ d ih =>
    rw [Nat.succ_add]
    simpa only [truncation, Nat.mul_succ] using strip_close b (ih (b+1))

theorem truncation_close (d b : ℕ) : Close (2*d) (truncation b d) (jacobi b) := by
  apply (close_iff ..).mpr
  intro i hi
  rw [jacobi,coeff_mk]
  by_cases h : d ≤ i+1
  · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h
    rw [hk]
    exact (close_iff ..).mp (truncations_agree d k b) i hi
  · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ d by omega)
    rw [hk]
    exact ((close_iff ..).mp (truncations_agree (i+1) k b) i (by omega)).symm

theorem jacobi_eq (b : ℕ) : jacobi b=strip b (jacobi (b+1)) := by
  ext n
  have hc := strip_close b (truncation_close n (b+1))
  exact (close_iff ..).mp hc n (by omega) |> fun e => (by simpa [jacobi,truncation] using e)

theorem binom_truncation (d b : ℕ) : binom (truncation b d)=truncation (b+1) d := by
  induction d generalizing b with
  | zero => exact binom_zero
  | succ d ih => rw [truncation,truncation,binom_strip,ih]

theorem binom_jacobi (b : ℕ) : binom (jacobi b)=jacobi (b+1) := by
  ext n
  have hc := binom_close (truncation_close (n+1) b)
  have eq := (close_iff ..).mp hc n (by omega)
  rw [binom_truncation] at eq
  exact eq.symm.trans ((close_iff ..).mp (truncation_close (n+1) (b+1)) n (by omega))

end
end Conjectures.Bessel

/-! The generating-series transform used in the two-cycle is the ordinary
binomial transform, term by term. -/

namespace Conjectures.Bessel
open PowerSeries Finset Conjectures.Reversion
open scoped PowerSeries
noncomputable section

private theorem geom_eq : geom=(mk 1:S) := by
  have h := mk_one_mul_one_sub_eq_one (S:=ℚ)
  calc
    geom = ((mk 1:S)*(1-X))*geom := by rw [h,one_mul]
    _ = _ := by rw [mul_assoc,geom_spec,mul_one]

private def segment (f : S) (n : ℕ) : S := ∑ j ∈ range (n+1),C (coeff j f)*X^j

private theorem segment_close (f : S) (n : ℕ) : Close (n+1) f (segment f n) := by
  apply (close_iff ..).mpr
  intro i hi
  simp [segment,map_sum,coeff_C_mul,coeff_X_pow,mem_range.mpr hi]

theorem binomial_coefficients (f : S) (n : ℕ) :
    coeff n (binom f)= ∑ j ∈ range (n+1),(n.choose j:ℚ)*coeff j f := by
  have hc := (close_iff ..).mp (binom_close (segment_close f n)) n (by omega)
  rw [hc]
  have hs : HasSubst (X*geom) := HasSubst.of_constantCoeff_zero' (by simp)
  let H : S →ₐ[ℚ] S := substAlgHom hs
  have hx : H X=X*geom := by rw [show H X = subst (X*geom) (X:S) by simp [H,coe_substAlgHom],subst_X hs]
  have hC (v : ℚ) : H (C v)=C v := H.commutes v
  simp only [binom,← coe_substAlgHom hs]
  change coeff n (geom * H (∑ j ∈ range (n+1),C (coeff j f)*X^j))=_
  simp only [map_sum,map_mul,map_pow,hC,hx,mul_sum]
  apply sum_congr rfl
  intro j hj
  have le : j ≤ n := by simpa using hj
  rw [show geom*(C (coeff j f)*(X*geom)^j)=C (coeff j f)*(X^j*geom^(j+1)) by ring]
  rw [coeff_C_mul,coeff_X_pow_mul',if_pos le,geom_eq,mk_one_pow_eq_mk_choose_add,coeff_mk,
    Nat.add_sub_of_le le,mul_comm]

end
end Conjectures.Bessel

/-! # Adamson's two-cycle for the Bessel numbers (OEIS A153197)

In either alternating order, every pair of transforms fixes two more
coefficients. The two limits are the Bessel Jacobi fraction A006789 and
its binomial transform A153197. The proof applies to every initial
rational sequence, without a condition on its Hankel determinants.
-/

namespace Conjectures.Bessel
open PowerSeries Conjectures.Reversion
open scoped PowerSeries
noncomputable section



theorem cycle : binom (jacobi 1)=jacobi 2 ∧ strip 1 (jacobi 2)=jacobi 1 :=
  ⟨binom_jacobi 1,(jacobi_eq 1).symm⟩

theorem iterates (r : ℕ) (f : S) :
    Close (2*r) (firstBinom^[r] f) (jacobi 1) ∧
    Close (2*r) (firstInvert^[r] f) (jacobi 2) := by
  induction r with
  | zero => simp [Close]
  | succ r ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',Nat.mul_succ]
    constructor
    · have h := strip_close 1 (binom_close ih.1)
      rw [cycle.1,cycle.2] at h
      exact h
    · have h := binom_close (strip_close 1 ih.2)
      rw [cycle.2,cycle.1] at h
      exact h

theorem stabilization (f : S) (r n : ℕ) (hn : n < 2*r) :
    coeff n (firstBinom^[r] f)=coeff n (jacobi 1) ∧
    coeff n (binom (firstBinom^[r] f))=coeff n (jacobi 2) ∧
    coeff n (firstInvert^[r] f)=coeff n (jacobi 2) ∧
    coeff n (strip 1 (firstInvert^[r] f))=coeff n (jacobi 1) := by
  obtain ⟨h,k⟩ := iterates r f
  have h' := binom_close h
  have k' := strip_close 1 k
  rw [cycle.1] at h'
  rw [cycle.2] at k'
  exact ⟨(close_iff ..).mp h n hn,(close_iff ..).mp h' n hn,
    (close_iff ..).mp k n hn,(close_iff ..).mp k' n (by omega)⟩

end
end Conjectures.Bessel

theorem OMA.solution : type_of% @OMA.S_oeis_a153197.main :=
  ⟨Conjectures.Bessel.binomial_coefficients,Conjectures.Bessel.cycle,Conjectures.Bessel.stabilization⟩
