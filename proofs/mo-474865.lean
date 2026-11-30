import OMAStatements.S_mo_474865
import Mathlib

/-!
# Binary moments and the Stirling generating function of MathOverflow 474865

Source: Mikhail Kurkov's original question and its positive-parameter update.
Formal proof by @NOELOO6. The sequence is constructed by two digit operators.
The Stirling row transforms, formal coefficient calculus, and both final EGF
identities are included. The substitution coefficient argument and ODE
uniqueness adapt the catalogue's ReversionContinuity and GrammarFormalLog.
-/

/-! # Two triangular formulas for an iterated shift and degree operator -/

namespace OMA.Proof_mo_474865
open Finset Function

abbrev Moments := ℕ → ℤ

def transfer (c : ℤ) (f : Moments) (j : ℕ) := f (j+1) + c*j*f j
def degree (f : Moments) (j : ℕ) := (j:ℤ)*f j

def secondRow (c : ℤ) (n j : ℕ) : ℤ :=
  (Nat.stirlingSecond n j : ℤ)*c^(n-j)
def firstRow (c : ℤ) (n j : ℕ) : ℤ :=
  (Nat.stirlingFirst n j : ℤ)*(-c)^(n-j)

lemma second_next (c : ℤ) (n j : ℕ) :
    secondRow c (n+1) (j+1) = secondRow c n j + c*(j+1)*secondRow c n (j+1) := by
  by_cases h : j<n
  · simp only [secondRow,Nat.stirlingSecond_succ_succ,Nat.cast_add,Nat.cast_mul,Nat.cast_one,
      Nat.succ_sub_succ_eq_sub,show n-j=n-(j+1)+1 by omega,pow_succ]
    ring
  · have hz:=Nat.stirlingSecond_eq_zero_of_lt (show n<j+1 by omega)
    simp [secondRow,Nat.stirlingSecond_succ_succ,hz]

lemma first_next (c : ℤ) (n j : ℕ) :
    firstRow c (n+1) (j+1) = firstRow c n j + (-c)*(n:ℤ)*firstRow c n (j+1) := by
  by_cases h : j<n
  · simp only [firstRow,Nat.stirlingFirst_succ_succ,Nat.cast_add,Nat.cast_mul,Nat.cast_one,
      Nat.succ_sub_succ_eq_sub,show n-j=n-(j+1)+1 by omega,pow_succ]
    ring
  · have hz:=Nat.stirlingFirst_eq_zero_of_lt (show n<j+1 by omega)
    simp [firstRow,Nat.stirlingFirst_succ_succ,hz]

/-- Summing a triangular row after one shift, including the two end terms. -/
lemma triangular_step (w v a f : ℕ → ℤ) (n : ℕ)
    (ht : w (n+1)=0) (hb : v 0=a 0*w 0)
    (hr : ∀ j, v (j+1)=w j+a (j+1)*w (j+1)) :
    (∑ j ∈ range (n+2), v j*f j) =
      ∑ j ∈ range (n+1), w j*(f (j+1)+a j*f j) := by
  rw [sum_range_succ' (fun j => v j*f j)]
  simp_rw [hr,add_mul]
  rw [sum_add_distrib,hb]
  have hshift : (∑ j ∈ range (n+1), a (j+1)*w (j+1)*f (j+1)) + a 0*w 0*f 0 =
      ∑ j ∈ range (n+1), a j*w j*f j := by
    have h := sum_range_succ' (fun j => a j*w j*f j) (n+1)
    rw [sum_range_succ,ht,mul_zero,zero_mul,add_zero] at h
    exact h.symm
  rw [add_assoc,hshift,←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  ring

theorem forward_transform (c : ℤ) (d : ℕ) (f : Moments) :
    ((transfer c)^[d] f) 0 = ∑ j ∈ range (d+1), secondRow c d j*f j := by
  induction d generalizing f with
  | zero => simp [secondRow]
  | succ d ih =>
    rw [Function.iterate_succ_apply,ih]
    symm
    exact triangular_step _ _ (fun j => c*(j:ℤ)) f d
      (by simp [secondRow,Nat.stirlingSecond_eq_zero_of_lt (show d<d+1 by omega)])
      (by simp [secondRow])
      (fun j => by simpa only [Nat.cast_add,Nat.cast_one] using second_next c d j)

theorem backward_transform (c : ℤ) (d : ℕ) (f : Moments) :
    f d = ∑ i ∈ range (d+1), firstRow c d i*((transfer c)^[i] f) 0 := by
  induction d generalizing f with
  | zero => simp [firstRow]
  | succ d ih =>
    have hb : firstRow c (d+1) 0 = (-c)*(d:ℤ)*firstRow c d 0 := by
      cases d <;> simp [firstRow]
    rw [triangular_step _ _ (fun _ => (-c)*(d:ℤ)) (fun i => ((transfer c)^[i] f) 0) d
      (by simp [firstRow,Nat.stirlingFirst_eq_zero_of_lt (show d<d+1 by omega)]) hb (first_next c d)]
    calc
      _ = transfer c f d + (-c)*(d:ℤ)*f d := by dsimp [transfer]; ring
      _ = _ := by
        rw [ih (transfer c f),ih f,mul_sum,←sum_add_distrib]
        apply sum_congr rfl
        intro i _
        rw [Function.iterate_succ_apply]
        ring

end OMA.Proof_mo_474865

namespace OMA.Proof_mo_474865
open Finset Function

def initial (q : ℤ) : Moments
  | 0 => 1
  | j+1 => (1+q*j)*initial q j

lemma leading_zero (q : ℤ) : transfer (-q) (initial q) = initial q := by
  funext j
  simp only [transfer,initial]
  ring

/-- Read a binary integer from its most significant digit. -/
def moments (q : ℤ) (k : ℕ) : Moments :=
  if h : k=0 then initial q else
    if k%2=0 then transfer (-q) (moments q (k/2)) else degree (moments q (k/2))
termination_by k
decreasing_by all_goals omega

lemma moments_zero (q : ℤ) : moments q 0=initial q := by rw [moments, dif_pos rfl]

lemma moments_even (q : ℤ) (k : ℕ) : moments q (2*k)=transfer (-q) (moments q k) := by
  by_cases h : k=0
  · subst k; simpa only [mul_zero,moments_zero] using (leading_zero q).symm
  · conv_lhs => rw [moments]
    simp [h,show (2*k)/2=k by omega]

lemma moments_odd (q : ℤ) (k : ℕ) : moments q (2*k+1)=degree (moments q k) := by
  conv_lhs => rw [moments]
  simp [show (2*k+1)%2=1 by omega,show (2*k+1)/2=k by omega]

def sequence (q : ℤ) (k : ℕ) := moments q k 1

lemma moments_pow (q : ℤ) (m k : ℕ) :
    moments q (2^m*k) = (transfer (-q))^[m] (moments q k) := by
  induction m with
  | zero => simp
  | succ m ih => rw [show 2^(m+1)*k=2*(2^m*k) by ring,moments_even,ih,iterate_succ_apply']

lemma moment_index (q : ℤ) (m k : ℕ) :
    ((transfer (-q))^[m] (transfer (-q) (moments q k))) 0 = sequence q (2^m*k) := by
  rw [←iterate_succ_apply,iterate_succ_apply',sequence,moments_pow]
  simp [transfer]

lemma suffix_ones (q : ℤ) (n k j : ℕ) : moments q (2^n*(2*k+1)-1) j =
    (j:ℤ)^n*transfer (-q) (moments q k) j := by
  induction n with
  | zero => simp [moments_even]
  | succ n ih =>
    have hp : 0<2^n*(2*k+1) := by positivity
    rw [show 2^(n+1)*(2*k+1)-1=2*(2^n*(2*k+1)-1)+1 by
      rw [show 2^(n+1)*(2*k+1)=2*(2^n*(2*k+1)) by ring]; omega,
      moments_odd,degree,ih,pow_succ]
    ring

lemma read_word (q : ℤ) (m n k : ℕ) :
    sequence q (2^m*(2^n*(2*k+1)-1)) =
    ∑ j ∈ range (m+2), secondRow (-q) (m+1) j * ((j:ℤ)^n *
      ∑ i ∈ range (j+1), firstRow (-q) j i * sequence q (2^i*k)) := by
  let x := 2^n*(2*k+1)-1
  have h : sequence q (2^m*x) = ((transfer (-q))^[m+1] (moments q x)) 0 := by
    rw [iterate_succ_apply',sequence,moments_pow]
    simp [transfer]
  rw [h,forward_transform]
  apply sum_congr rfl
  intro j _
  dsimp only [x]
  rw [suffix_ones,backward_transform (-q) j (transfer (-q) (moments q k))]
  simp only [moment_index]

lemma sum_double (f : ℕ → ℤ) (N : ℕ) :
    (∑ i ∈ range (2*N), f i) = ∑ i ∈ range N, (f (2*i)+f (2*i+1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2*(N+1)=2*N+1+1 by omega,sum_range_succ,sum_range_succ,ih,sum_range_succ]
    ring

theorem sum_words (q : ℤ) (n j : ℕ) :
    (∑ k ∈ range (2^n), moments q k j) = ((transfer (1-q))^[n] (initial q)) j := by
  induction n generalizing j with
  | zero => simp [moments_zero]
  | succ n ih =>
    rw [show 2^(n+1)=2*2^n by ring,sum_double,iterate_succ_apply']
    simp only [moments_even,moments_odd,transfer,degree]
    simp_rw [show ∀ a b : ℤ, a+ -q*j*b+j*b=a+(1-q)*j*b by intros;ring]
    rw [sum_add_distrib,←mul_sum,ih,ih]

theorem partial_sum (q : ℤ) (n : ℕ) :
    (∑ k ∈ range (2^n), sequence q k) = ((transfer (1-q))^[n+1] (initial q)) 0 := by
  rw [iterate_succ_apply']
  simpa [sequence,transfer] using sum_words q n 1

end OMA.Proof_mo_474865

namespace OMA.Proof_mo_474865
open Finset Function

def signedStirling (j i : ℕ) : ℤ :=
  (-1 : ℤ) ^ (j-i) * (Nat.stirlingFirst j i : ℤ)

def satisfiesRecurrence (q : ℕ) (b : ℕ → ℤ) : Prop :=
  b 0 = 1 ∧ ∀ m n k : ℕ,
    b (2^m*(2^n*(2*k+1)-1)) =
      ∑ i ∈ Icc 1 (m+1), b (2^i*k) * (-(q:ℤ))^(m+1-i) *
        ∑ j ∈ Icc i (m+1), (j:ℤ)^n*signedStirling j i*(Nat.stirlingSecond (m+1) j:ℤ)

lemma weight_sign (q : ℤ) {D j i : ℕ} (hi : i≤j) (hj : j≤D) :
    (-q)^(D-j)*q^(j-i)=(-q)^(D-i)*(-1:ℤ)^(j-i) := by
  rw [show D-i=(D-j)+(j-i) by omega,pow_add,mul_assoc,←mul_pow]
  simp

theorem obeys (q : ℕ) : satisfiesRecurrence q (sequence q) := by
  constructor
  · simp [sequence,moments_zero,initial]
  intro m n k
  rw [read_word]
  let v (j i : ℕ) := secondRow (-(q:ℤ)) (m+1) j *
    ((j:ℤ)^n*(firstRow (-q) j i*sequence q (2^i*k)))
  have small (j i : ℕ) (h : j < i) : v j i=0 := by
    simp [v,firstRow,Nat.stirlingFirst_eq_zero_of_lt h]
  calc
    _ = ∑ j ∈ range (m+2), ∑ i ∈ range (m+2), v j i := by
      apply sum_congr rfl
      intro j hj
      simp_rw [mul_sum]
      apply sum_subset (range_mono (by have := mem_range.mp hj; omega))
      intro i _ hi
      exact small j i (by simpa using hi)
    _ = ∑ i ∈ Icc 1 (m+1), ∑ j ∈ Icc i (m+1), v j i := by
      rw [sum_comm]
      symm
      calc
        _ = ∑ i ∈ Icc 1 (m+1), ∑ j ∈ range (m+2), v j i := by
          apply sum_congr rfl
          intro i _
          apply sum_subset (by intro j h; have := (mem_Icc.mp h).2; simpa using (show j < m+2 by omega))
          intro j hj hn
          have htop := mem_range.mp hj
          exact small j i (by simp only [mem_Icc,not_and] at hn; omega)
        _ = _ := by
          apply sum_subset (by intro i h; have := (mem_Icc.mp h).2; simpa using (show i < m+2 by omega))
          intro i hi hn
          have htop := mem_range.mp hi
          have hz : i=0 := by simp only [mem_Icc,not_and] at hn; omega
          subst i
          apply sum_eq_zero
          intro j _
          cases j <;> simp [v,firstRow,secondRow]
    _ = _ := by
      apply sum_congr rfl
      intro i hi
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      obtain ⟨hij,hjm⟩:=mem_Icc.mp hj
      dsimp only [v,secondRow,firstRow,signedStirling]
      rw [neg_neg]
      linear_combination
        (Nat.stirlingSecond (m+1) j : ℤ) * (j:ℤ)^n * (Nat.stirlingFirst j i : ℤ) *
          sequence q (2^i*k) * weight_sign (q:ℤ) hij hjm

theorem recurrence_unique (q : ℕ) {b a : ℕ → ℤ}
    (hb : satisfiesRecurrence q b) (ha : satisfiesRecurrence q a) : b=a := by
  funext N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hz : N=0
    · simpa [hz] using hb.1.trans ha.1.symm
    obtain ⟨m,u,⟨t,ht⟩,hu⟩ := Nat.exists_eq_two_pow_mul_odd hz
    obtain ⟨r,v,⟨k,hk⟩,hv⟩ := Nat.exists_eq_two_pow_mul_odd (show t+1≠0 by omega)
    have hu' : u=2*t+1 := by omega
    have hv' : v=2*k+1 := by omega
    have hh : 2^(r+1)*(2*k+1)=2*(t+1) := by rw [←hv',pow_succ,hv]; ring
    have hx : N=2^m*(2^(r+1)*(2*k+1)-1) := by rw [hh,hu,hu']; congr 1
    rw [hx,hb.2,ha.2]
    apply sum_congr rfl
    intro i hi
    have hi' := (mem_Icc.mp hi).2
    have hsmall : 2*k<2*t+1 := by
      have hge : 2*k+1 ≤ t+1 := by
        rw [hv,hv']; exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
      omega
    have hlt : 2^i*k<N := calc
      _ ≤ 2^(m+1)*k := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hi')
      _ = 2^m*(2*k) := by ring
      _ < 2^m*(2*t+1) := Nat.mul_lt_mul_of_pos_left hsmall (Nat.two_pow_pos _)
      _ = N := by rw [hu,hu']
    rw [ih _ hlt]

end OMA.Proof_mo_474865

namespace OMA.Proof_mo_474865
open Finset PowerSeries
open scoped PowerSeries
noncomputable section

abbrev PS := PowerSeries ℚ

/-- Coefficient in the exponential normalization. -/
def ec (n : ℕ) (A : PS) : ℚ := coeff n A * n.factorial

lemma ec_deriv (n : ℕ) (A : PS) : ec n (derivative ℚ A)=ec (n+1) A := by
  simp only [ec,coeff_derivative,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  ring

lemma ec_ext {A B : PS} (h : ∀ n, ec n A=ec n B) : A=B := by
  ext n
  exact (mul_right_cancel₀ (by positivity : (n.factorial:ℚ)≠0)) (h n)

def jet (c : ℤ) : PS := mk fun
  | 0 => 0
  | n+1 => (c:ℚ)^n/((n+1).factorial:ℚ)

@[simp] theorem jet_zero (c : ℤ) : constantCoeff (jet c)=0 := rfl

theorem ec_jet (c : ℤ) (n : ℕ) : ec (n+1) (jet c)=(c:ℚ)^n := by
  simp [ec,jet, Nat.factorial_ne_zero]

theorem jet_deriv (c : ℤ) : derivative ℚ (jet c)=1+C (c:ℚ)*jet c := by
  apply ec_ext
  intro n
  rw [ec_deriv,ec_jet]
  cases n with
  | zero => simp [ec,coeff_zero_eq_constantCoeff_apply]
  | succ n =>
    have e := ec_jet c n
    simp only [ec,map_add,coeff_one,if_neg (Nat.succ_ne_zero _),zero_add,coeff_C_mul] at *
    rw [mul_assoc,e,pow_succ']

theorem jet_deriv_exp (c : ℤ) : derivative ℚ (jet c)=rescale (c:ℚ) (exp ℚ) := by
  apply ec_ext
  intro n
  rw [ec_deriv,ec_jet]
  simp [ec,coeff_rescale,coeff_exp, Nat.factorial_ne_zero]

theorem jet_hasSubst (c : ℤ) : HasSubst (jet c) :=
  HasSubst.of_constantCoeff_zero' (jet_zero c)

theorem jet_column (c : ℤ) (n j : ℕ) :
    ec n ((jet c)^j) = (j.factorial:ℚ)*(secondRow c n j : ℚ) := by
  induction n generalizing j with
  | zero =>
    cases j <;> simp [ec,coeff_zero_eq_constantCoeff_apply,secondRow]
  | succ n ih =>
    cases j with
    | zero => simp [ec,secondRow,coeff_one]
    | succ j =>
      have hd : derivative ℚ (jet c^(j+1)) =
          C ((j+1:ℕ):ℚ) * (jet c^j+C (c:ℚ)*jet c^(j+1)) := by
        rw [derivative_pow,jet_deriv,Nat.add_sub_cancel,pow_succ]
        simp only [Nat.cast_add_one,map_add,map_one,map_natCast]
        ring
      rw [←ec_deriv,hd,second_next]
      have hj := ih j
      have hj' := ih (j+1)
      simp only [ec,coeff_C_mul,map_add] at *
      rw [Nat.factorial_succ j] at hj' ⊢
      push_cast at *
      linear_combination ((j:ℚ)+1)*hj + (((j:ℚ)+1)*(c:ℚ))*hj'

/-- Coefficients of substitution into a series with zero constant coefficient. -/
theorem ec_subst (c : ℤ) (A : PS) (n : ℕ) :
    ec n (A.subst (jet c)) = ∑ j ∈ range (n+1), ec j A * (secondRow c n j : ℚ) := by
  unfold ec
  rw [coeff_subst' (jet_hasSubst c)]
  have hb : Function.support (fun j => coeff j A • coeff n (jet c^j)) ⊆ (range (n+1) : Set ℕ) := by
    intro j hj
    by_contra h
    have lt : n<j := by change j∉range (n+1) at h; simp only [mem_range] at h; omega
    apply hj
    obtain ⟨p,ep⟩ := X_dvd_iff.mpr (jet_zero c)
    change coeff j A • coeff n (jet c^j)=0
    rw [ep,mul_pow,coeff_X_pow_mul',if_neg (by omega)]
    exact smul_zero _ 
  rw [finsum_eq_sum_of_support_subset _ hb,Finset.sum_mul]
  apply sum_congr rfl
  intro j _
  have e := jet_column c n j
  unfold ec at e
  simp only [smul_eq_mul]
  linear_combination coeff j A * e

end
end OMA.Proof_mo_474865

namespace OMA.Proof_mo_474865
open Finset PowerSeries
open scoped PowerSeries
noncomputable section

def momentSeries (q : ℕ) : PS := mk fun j => (initial q j : ℚ)/(j.factorial:ℚ)

lemma ec_moment (q j : ℕ) : ec j (momentSeries q) = (initial q j : ℚ) := by
  simp [ec,momentSeries,Nat.factorial_ne_zero]

def partialSumEGF (b : ℕ → ℤ) : PS :=
  mk fun
    | 0 => 1
    | n+1 => (↑((∑ k ∈ range (2^n), b k) : ℤ) : ℚ)/((n+1).factorial:ℚ)

def exponent (q : ℕ) : PS :=
  mk fun
    | 0 => 0
    | n+1 => (∑ k ∈ range (n+1),
        (k.factorial:ℚ) * (Nat.stirlingSecond n k:ℚ) * ((q:ℚ)-1)^(n-k))/((n+1).factorial:ℚ)

def generating (q : ℕ) : PS := (momentSeries q).subst (jet (1-(q:ℤ)))

theorem partial_eq (q : ℕ) {b : ℕ → ℤ} (hb : satisfiesRecurrence q b) :
    partialSumEGF b = generating q := by
  have he := recurrence_unique q hb (obeys q)
  subst b
  apply ec_ext
  intro n
  rw [generating,ec_subst]
  simp only [ec_moment]
  cases n with
  | zero => simp [ec,partialSumEGF,secondRow,initial]
  | succ n =>
    have h := (partial_sum (q:ℤ) n).trans (forward_transform (1-(q:ℤ)) (n+1) (initial q))
    have hh := congrArg (fun t : ℤ => (t:ℚ)) h
    push_cast at hh
    simp only [ec,partialSumEGF,coeff_mk]
    rw [div_mul_cancel₀ _ (by positivity)]
    simpa [mul_comm] using hh

lemma ec_euler (A : PS) (n : ℕ) :
    ec n (derivative ℚ A*X) = (n:ℚ)*ec n A := by
  cases n with
  | zero => simp [ec,coeff_zero_eq_constantCoeff_apply]
  | succ n =>
    rw [ec,coeff_succ_mul_X,coeff_derivative,ec,Nat.cast_add_one]
    ring

theorem moment_ode (q : ℕ) :
    (1-C (q:ℚ)*X)*derivative ℚ (momentSeries q)=momentSeries q := by
  have h : derivative ℚ (momentSeries q) = momentSeries q +
      C (q:ℚ)*(derivative ℚ (momentSeries q)*X) := by
    apply ec_ext
    intro n
    rw [ec_deriv,ec_moment,initial]
    have he := ec_euler (momentSeries q) n
    have hm := ec_moment q n
    simp only [ec,map_add,coeff_C_mul] at *
    push_cast
    linear_combination -(q:ℚ)*he - ((q:ℚ)*n+1)*hm
  linear_combination h

def geometric : PS := mk (fun _ => 1)

theorem geometric_identity : geometric*(1-X)=1 := by
  ext n
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff_apply,geometric]
  | succ n => rw [mul_sub,mul_one,map_sub,coeff_succ_mul_X]; simp [geometric,coeff_one]

lemma subst_const {g : PS} (hg : constantCoeff g=0) (A : PS) :
    constantCoeff (A.subst g) = constantCoeff A := by
  rw [←coeff_zero_eq_constantCoeff_apply,coeff_subst' (HasSubst.of_constantCoeff_zero' hg)]
  have h : Function.support (fun j => coeff j A • coeff 0 (g^j)) ⊆ ({0}:Finset ℕ) := by
    intro j hj
    by_contra hn
    have hne : j≠0 := by simpa using hn
    apply hj
    change coeff j A • coeff 0 (g^j)=0
    rw [coeff_zero_eq_constantCoeff_apply,map_pow,hg,zero_pow hne,smul_zero]
  rw [finsum_eq_sum_of_support_subset _ h]
  simp [coeff_zero_eq_constantCoeff_apply]

theorem exponent_deriv (q : ℕ) : derivative ℚ (exponent q) = geometric.subst (jet ((q:ℤ)-1)) := by
  apply ec_ext
  intro n
  rw [ec_deriv,ec_subst]
  simp only [ec,exponent,geometric,coeff_mk,one_mul,div_mul_cancel₀ _ (by positivity : ((n+1).factorial:ℚ)≠0)]
  apply sum_congr rfl
  intro j _
  simp [secondRow,mul_assoc]

theorem exponent_inverse (q : ℕ) :
    derivative ℚ (exponent q)*(1-jet ((q:ℤ)-1))=1 := by
  have h := congrArg (substAlgHom (R:=ℚ) (S:=ℚ) (jet_hasSubst ((q:ℤ)-1))) geometric_identity
  simpa only [map_mul,map_sub,map_one,coe_substAlgHom,subst_X (jet_hasSubst _),exponent_deriv] using h

end
end OMA.Proof_mo_474865

/-! # The two exponential generating functions in MathOverflow 474865 -/

namespace OMA.Proof_mo_474865
open Finset PowerSeries
open scoped PowerSeries
noncomputable section

lemma jet_pair (c : ℤ) : derivative ℚ (jet (-c))*derivative ℚ (jet c)=1 := by
  rw [jet_deriv_exp,jet_deriv_exp,exp_mul_exp_eq_exp_add]
  simp

lemma jet_opposite (c : ℤ) : jet (-c)*derivative ℚ (jet c)=jet c := by
  by_cases h : c=0
  · subst c; simp [jet_deriv]
  apply mul_left_cancel₀ (show (C (c:ℚ):PS)≠0 by
    have hq : (c:ℚ)≠0 := by exact_mod_cast h
    intro hz
    apply hq
    have z := congrArg (PowerSeries.constantCoeff (R:=ℚ)) hz
    simpa only [constantCoeff_C,map_zero] using z)
  have hp := jet_pair c
  rw [jet_deriv (-c)] at hp
  push_cast at hp
  rw [map_neg] at hp
  linear_combination (jet_deriv c) - hp

lemma ode_unique {f g z : PS} (init : constantCoeff f=constantCoeff g)
    (d₁ : derivative ℚ f=f*z) (d₂ : derivative ℚ g=g*z) : f=g := by
  ext n
  induction n using Nat.strong_induction_on with | _ n ih
  cases n with
  | zero => simpa [coeff_zero_eq_constantCoeff_apply] using init
  | succ n =>
    apply mul_right_cancel₀ (show (n:ℚ)+1≠0 by positivity)
    rw [←coeff_derivative,←coeff_derivative,d₁,d₂,coeff_mul,coeff_mul]
    apply sum_congr rfl
    rintro ⟨i,j⟩ hij
    have e := mem_antidiagonal.mp hij
    change i+j=n at e
    rw [ih i (by omega)]

theorem generating_deriv (q : ℕ) :
    (1-jet ((q:ℤ)-1))*derivative ℚ (generating q)=generating q := by
  let c : ℤ := 1-(q:ℤ)
  have hm := congrArg (substAlgHom (R:=ℚ) (S:=ℚ) (jet_hasSubst c)) (moment_ode q)
  simp only [map_mul,map_sub,map_one,coe_substAlgHom,subst_C,subst_X (jet_hasSubst c)] at hm
  change (1-C (q:ℚ)*jet c)*((derivative ℚ (momentSeries q)).subst (jet c))=generating q at hm
  have hc : (c:ℚ)=1-(q:ℚ) := by simp [c]
  have hg : derivative ℚ (generating q)=
      (derivative ℚ (momentSeries q)).subst (jet c)*derivative ℚ (jet c) :=
    derivative_subst (jet_hasSubst c)
  rw [hg,←hm,show (q:ℤ)-1= -c by dsimp [c]; ring]
  have hj := jet_deriv c
  rw [hc,map_sub,map_one] at hj
  linear_combination
    ((derivative ℚ (momentSeries q)).subst (jet c)) * (hj - jet_opposite c)

theorem general (q : ℕ) {b : ℕ → ℤ} (hb : satisfiesRecurrence q b) :
    partialSumEGF b=(exp ℚ).subst (exponent q) := by
  rw [partial_eq q hb]
  have hz : constantCoeff (exponent q)=0 := rfl
  apply ode_unique (z:=derivative ℚ (exponent q))
  · rw [generating,subst_const (jet_zero _) _,subst_const hz _,constantCoeff_exp]
    norm_num [momentSeries,initial,constantCoeff_mk]
  · have h := generating_deriv q
    have e := exponent_inverse q
    linear_combination derivative ℚ (exponent q)*h - derivative ℚ (generating q)*e
  · rw [derivative_subst (HasSubst.of_constantCoeff_zero' hz),derivative_exp]

lemma moment_square : (1-2*X)*(momentSeries 2)^2=1 := by
  apply ode_unique (z:=0)
  · norm_num [momentSeries,initial,constantCoeff_mk]
  · have h := moment_ode 2
    norm_num [map_ofNat] at h
    simp only [Derivation.leibniz,map_sub,derivative_X,Derivation.map_one_eq_zero,
      derivative_pow,smul_eq_mul,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_zero]
    have htwo : derivative ℚ (2:PS)=0 := (derivative ℚ).map_natCast 2
    rw [htwo]
    norm_num [map_ofNat]
    linear_combination 2*momentSeries 2*h
  · simp

theorem square {b : ℕ → ℤ} (hb : satisfiesRecurrence 2 b) :
    partialSumEGF b^2*(2-exp ℚ)=exp ℚ := by
  rw [partial_eq 2 hb]
  have hs := congrArg (substAlgHom (R:=ℚ) (S:=ℚ) (jet_hasSubst (-1))) moment_square
  simp only [map_mul,map_sub,map_one,map_ofNat,map_pow,coe_substAlgHom,subst_X (jet_hasSubst _)] at hs
  change (1-2*jet (-1))*(generating 2)^2=1 at hs
  have he := jet_pair 1
  rw [jet_deriv (-1),jet_deriv_exp 1] at he
  norm_num at he
  linear_combination (exp ℚ)*hs - 2*(generating 2)^2*he

/-- Both the square-root EGF and the positive-parameter exponential formula. -/
theorem solution :
    (∀ b, satisfiesRecurrence 2 b → partialSumEGF b ^ 2 * (2-exp ℚ)=exp ℚ) ∧
    ∀ q : ℕ, 0<q → (∃ b, satisfiesRecurrence q b) ∧
      ∀ b, satisfiesRecurrence q b → partialSumEGF b=(exp ℚ).subst (exponent q) :=
  ⟨fun _ hb => square hb, fun q _ => ⟨⟨sequence q,obeys q⟩, fun _ hb => general q hb⟩⟩

end
end OMA.Proof_mo_474865

theorem OMA.solution : type_of% @OMA.S_mo_474865.main := OMA.Proof_mo_474865.solution
