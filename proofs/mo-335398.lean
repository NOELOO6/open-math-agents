import OMAStatements.S_mo_335398
import Mathlib

/-! # One-row Schur functions in power-sum coordinates -/

namespace Conjectures.HurwitzCurve
open Finset PowerSeries
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

/-- The logarithm of the generating series of the complete symmetric functions. -/
def schurLog (q : ℕ → K) : PowerSeries K :=
  mk fun d => if d=0 then 0 else q d / (d : K)

/-- One-row Schur functions in the power-sum variables. -/
def oneRow (q : ℕ → K) : PowerSeries K :=
  (PowerSeries.exp K).subst (schurLog q)

lemma schurLog_zero (q : ℕ → K) : constantCoeff (schurLog q) = 0 := by
  rw [←coeff_zero_eq_constantCoeff_apply]
  simp [schurLog]

lemma subst_constant {g : PowerSeries K} (hg : constantCoeff g=0) (f : PowerSeries K) :
    constantCoeff (f.subst g) = constantCoeff f := by
  rw [←coeff_zero_eq_constantCoeff_apply,coeff_subst' (HasSubst.of_constantCoeff_zero' hg)]
  have h : Function.support (fun j => coeff j f • coeff 0 (g^j)) ⊆ ({0}:Finset ℕ) := by
    intro j hj
    by_contra hn
    have hne : j≠0 := by simpa using hn
    apply hj
    change coeff j f • coeff 0 (g^j)=0
    rw [coeff_zero_eq_constantCoeff_apply,map_pow,hg,zero_pow hne,smul_zero]
  rw [finsum_eq_sum_of_support_subset _ h]
  simp [coeff_zero_eq_constantCoeff_apply]

lemma oneRow_zero (q : ℕ → K) : coeff 0 (oneRow q) = 1 := by
  rw [coeff_zero_eq_constantCoeff_apply, oneRow, subst_constant (schurLog_zero q), constantCoeff_exp]

lemma schurLog_derivative (q : ℕ → K) (k : ℕ) : coeff k (derivative K (schurLog q)) = q (k+1) := by
  rw [coeff_derivative, schurLog, coeff_mk, if_neg (by omega), Nat.cast_add_one]
  exact div_mul_cancel₀ _ (by exact_mod_cast Nat.succ_ne_zero k)

theorem newton (q : ℕ → K) (n : ℕ) :
    ((n:K)+1)*coeff (n+1) (oneRow q) =
      ∑ j ∈ range (n+1), q (j+1)*coeff (n-j) (oneRow q) := by
  have he : derivative K (oneRow q) = derivative K (schurLog q) * oneRow q := by
    rw [oneRow, derivative_subst (.of_constantCoeff_zero' (schurLog_zero q)), derivative_exp, mul_comm]
  have hc := congrArg (coeff n) he
  rw [coeff_derivative,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hc
  simpa only [schurLog_derivative, mul_comm (coeff (n+1) (oneRow q))] using hc

end
end Conjectures.HurwitzCurve

/-! # The conjugated raising operator for a weighted Schur generating series -/

namespace Conjectures.HurwitzCurve
open Finset PowerSeries
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

/-- Diagonal weighting and the change of variables from x to x/h. -/
def wave (q W : ℕ → K) (h : K) : PowerSeries K :=
  mk fun n => W n * h⁻¹ ^ n * coeff n (oneRow q)

/-- On a monomial x^d, multiply by W(d+1)/W(d) and raise the degree by one. -/
def raise (W : ℕ → K) (f : PowerSeries K) : PowerSeries K :=
  mk fun n => match n with
    | 0 => 0
    | d+1 => W (d+1) / W d * coeff d f

lemma iter_coeff (W : ℕ → K) (hw : ∀ n, W n≠0) (f : PowerSeries K) (d j : ℕ) :
    coeff (d+j) ((raise W)^[j] f) = W (d+j) / W d * coeff d f := by
  induction j with
  | zero => simp [hw]
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    change coeff ((d+j)+1) (raise W ((raise W)^[j] f)) = _
    rw [raise,coeff_mk]
    dsimp only
    rw [ih]
    simp only [Nat.add_succ]
    field_simp [hw]

/-- Coefficientwise interpretation of the locally finite sum of powers of the raising operator. -/
def raisedSum (q W : ℕ → K) (h : K) (f : PowerSeries K) : PowerSeries K :=
  mk fun n => ∑ j ∈ range n,
    (h * h⁻¹ ^ (j+1)) * q (j+1) * coeff n ((raise W)^[j+1] f)

/-- Euler differentiation in the variable x, multiplied by h. -/
def hEuler (h : K) (f : PowerSeries K) : PowerSeries K := C h * (X * derivative K f)

lemma hEuler_succ (h : K) (f : PowerSeries K) (n : ℕ) :
    coeff (n+1) (hEuler h f) = h * (((n:K)+1) * coeff (n+1) f) := by
  rw [hEuler, coeff_C_mul, coeff_succ_X_mul,coeff_derivative,mul_comm (coeff _ f)]

theorem annihilator (q W : ℕ → K) (hw : ∀ n, W n≠0) (h : K) :
    hEuler h (wave q W h) = raisedSum q W h (wave q W h) := by
  ext n
  cases n with
  | zero => simp [hEuler, raisedSum,coeff_zero_eq_constantCoeff_apply]
  | succ n =>
    rw [hEuler_succ, raisedSum, coeff_mk]
    calc
      h * (((n:K)+1) * coeff (n+1) (wave q W h)) =
          (h * W (n+1) * h⁻¹^(n+1)) * (((n:K)+1)*coeff (n+1) (oneRow q)) := by
            rw [wave,coeff_mk]; ring
      _ = ∑ j ∈ range (n+1), (h * W (n+1) * h⁻¹^(n+1)) *
            (q (j+1)*coeff (n-j) (oneRow q)) := by rw [newton,Finset.mul_sum]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j hj
        have hjn : j≤n := by simpa only [mem_range_succ_iff] using hj
        have hd : (n-j)+(j+1)=n+1 := by omega
        have hc := iter_coeff W hw (wave q W h) (n-j) (j+1)
        rw [hd] at hc
        rw [hc,wave,coeff_mk]
        have hp : h⁻¹^(n+1) = h⁻¹^(n-j)*h⁻¹^(j+1) := by rw [←pow_add,hd]
        rw [hp]
        field_simp [hw] <;> ring

end
end Conjectures.HurwitzCurve

/-! # The corrected annihilator and a counterexample to the displayed operator

The generating function and the normalization of its exponent come from MathOverflow 335398.
The proof works in formal series in h and x, with each x-coefficient in the fraction field
of ℂ⟦h⟧. The general dressing calculation also applies to complex numerical weights.
-/

namespace Conjectures.HurwitzCurve
open Finset PowerSeries
noncomputable section

abbrev FormalField := FractionRing (PowerSeries ℂ)

instance formalCharZero : CharZero FormalField :=
  charZero_of_injective_ringHom (f := (algebraMap (PowerSeries ℂ) FormalField).comp (C (R:=ℂ)))
    ((IsFractionRing.injective (PowerSeries ℂ) FormalField).comp PowerSeries.C_injective)

def hvar : FormalField := algebraMap (PowerSeries ℂ) FormalField X

def liftParameter (a : ℂ) : FormalField :=
  algebraMap (PowerSeries ℂ) FormalField (C a)

/-- The exponent H(d) with independent coefficients w₁,w₂,... and the question's factorial. -/
def potential (w : ℕ → ℂ) (d : ℕ) : PowerSeries ℂ :=
  mk fun r => if r=0 then 0 else w r / ((r+1).factorial : ℂ) *
    (((d:ℂ)-1/2)^(r+1) - (-(1/2:ℂ))^(r+1))

def diagonal (w : ℕ → ℂ) (d : ℕ) : FormalField :=
  algebraMap (PowerSeries ℂ) FormalField ((PowerSeries.exp ℂ).subst (potential w d))

lemma diagonal_ne_zero (w : ℕ → ℂ) (d : ℕ) : diagonal w d ≠ 0 := by
  have h0 : constantCoeff (potential w d) = 0 := by
    rw [←coeff_zero_eq_constantCoeff_apply]
    simp [potential]
  change algebraMap (PowerSeries ℂ) FormalField _ ≠ 0
  apply (map_ne_zero_iff _ (IsFractionRing.injective (PowerSeries ℂ) FormalField)).mpr
  intro h
  have hc := congrArg (constantCoeff (R := ℂ)) h
  rw [subst_constant h0,constantCoeff_exp,map_zero] at hc
  exact one_ne_zero hc

lemma hvar_ne_zero : hvar ≠ 0 := by
  exact (map_ne_zero_iff _ (IsFractionRing.injective (PowerSeries ℂ) FormalField)).mpr X_ne_zero

/-- The question's arbitrary sequence of weights is interpreted formally in h. -/
theorem formal_curve (q w : ℕ → ℂ) :
    let p := fun j => liftParameter (q j)
    let W := diagonal w
    hEuler hvar (wave p W hvar) = raisedSum p W hvar (wave p W hvar) :=
  annihilator (fun j => liftParameter (q j)) (diagonal w) (diagonal_ne_zero w) hvar

/-- At e=1, q₁=h=1 and w=0, Ψ=exp(x) and the proposed x·A is multiplication by x². -/
theorem literal_fails : hEuler (1:ℚ) (PowerSeries.exp ℚ) ≠ X * (X * PowerSeries.exp ℚ) := by
  intro he
  have hc := congrArg (coeff 1) he
  rw [show 1=0+1 by decide,hEuler_succ,coeff_succ_X_mul,coeff_zero_eq_constantCoeff_apply] at hc
  norm_num [coeff_exp] at hc

/-- In the zero-weight specialization the ordinary one-row generating series reduces to exp(x). -/
theorem zero_specialization : wave (fun j : ℕ => if j=1 then (1:ℚ) else 0) (fun _ => 1) 1 =
    PowerSeries.exp ℚ := by
  let p : ℕ → ℚ := fun j => if j=1 then 1 else 0
  have hl : schurLog p = X := by
    ext n
    rw [schurLog,coeff_mk,coeff_X]
    by_cases h : n=1
    · subst n; norm_num [p]
    · by_cases h0 : n=0 <;> simp [p,h,h0,Ne.symm h]
  have hr : oneRow p = PowerSeries.exp ℚ := by
    rw [oneRow,hl,PowerSeries.X_subst]
    ext j
    simp only [coeff_exp]
    exact RingHom.congr_fun (Subsingleton.elim _ _) _
  ext n
  change coeff n (wave p (fun _ => 1) 1) = _
  simp [wave,hr]

/-- Even with a single degree shift per step, omitting h^(1-j) fails at j=2. -/
theorem unscaled_second_fails :
    let p := fun j : ℕ => if j=2 then (1:ℚ) else 0
    let f := wave p (fun _ => 1) 2
    hEuler 2 f ≠ X * (X * f) := by
  let p : ℕ → ℚ := fun j => if j=2 then 1 else 0
  change hEuler 2 (wave p (fun _ => 1) 2) ≠ X * (X * (wave p (fun _ => 1) 2))
  have hb := newton p 1
  have hzero := oneRow_zero p
  norm_num [Finset.sum_range_succ,p] at hb
  change 2 * coeff 2 (oneRow p) = constantCoeff (oneRow p) at hb
  rw [←coeff_zero_eq_constantCoeff_apply,hzero] at hb
  intro hh
  have hc := congrArg (coeff 2) hh
  rw [show 2=1+1 by decide,hEuler_succ,coeff_succ_X_mul,show 1=0+1 by decide,
    coeff_succ_X_mul] at hc
  norm_num [wave,coeff_mk,hzero] at hc
  linarith

end
end Conjectures.HurwitzCurve

theorem OMA.solution : type_of% @OMA.S_mo_335398.main :=
  ⟨Conjectures.HurwitzCurve.zero_specialization,Conjectures.HurwitzCurve.literal_fails,
   Conjectures.HurwitzCurve.unscaled_second_fails,Conjectures.HurwitzCurve.hvar_ne_zero,
   Conjectures.HurwitzCurve.formal_curve⟩
