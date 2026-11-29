import OMAStatements.S_oeis_a113413
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic
import Mathlib.RingTheory.Polynomial.Pochhammer

/-! # Coefficients of the Riordan series (1+x)/(1−x)

The series P=1/(1−x) and Z=xP give H=(1+x)P=1+2Z.
The coefficient of degree m in P Zʲ is binomial(m,j). Thus P Hᵏ
enumerates the Delannoy sum used in the coordination array. The
coefficient of degree m+1 in Zʲ⁺¹ has the same binomial value.
-/

namespace Conjectures.Schulte
open Finset PowerSeries
open scoped PowerSeries
noncomputable section
abbrev S := ℚ⟦X⟧
def P : S := (invOneSubPow ℚ 1).val
def Z : S := X*P
def H : S := (1+X)*P

private theorem P_pow (j : ℕ) : P^j=(invOneSubPow ℚ j).val := by
  unfold P
  simp only [invOneSubPow_eq_inv_one_sub_pow,pow_one,Units.val_pow_eq_pow_val]

theorem H_eq : H=1+C (2:ℚ)*Z := by
  have u := (invOneSubPow ℚ 1).inv_val
  rw [invOneSubPow_inv_eq_one_sub_pow,pow_one] at u
  change (1-X)*P=1 at u
  unfold H Z
  rw [show (C (2:ℚ):S)=2 from map_ofNat C 2]
  linear_combination u

theorem coeff_basis (m j : ℕ) : coeff m (P*Z^j)=(m.choose j:ℚ) := by
  have eq : P*Z^j=P^(j+1)*X^j := by unfold Z; rw [mul_pow,pow_succ]; ring
  rw [eq,coeff_mul_X_pow',P_pow,invOneSubPow_val_succ_eq_mk_add_choose,coeff_mk]
  by_cases h : j ≤ m
  · rw [if_pos h,show j+(m-j)=m by omega]
  · rw [if_neg h,Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero]

private theorem power_expansion (k : ℕ) :
    H^k=∑ j∈range (k+1), C ((k.choose j:ℚ)*2^j)*Z^j := by
  rw [H_eq,add_comm,add_pow]
  apply sum_congr rfl
  intro j _
  simp [mul_pow,mul_comm,mul_left_comm]

def del (m k : ℕ) : ℕ := ∑ j∈range (k+1),m.choose j*k.choose j*2^j
theorem coeff_del (m k : ℕ) : coeff m (P*H^k)=(del m k:ℚ) := by
  rw [power_expansion,mul_sum,map_sum]
  unfold del
  push_cast
  apply sum_congr rfl
  intro j _
  rw [show P*(C ((k.choose j:ℚ)*2^j)*Z^j)=C ((k.choose j:ℚ)*2^j)*(P*Z^j) by ring,
    coeff_C_mul,coeff_basis]
  ring

theorem coeff_row (m k : ℕ) : coeff (m+1) (H^(k+1))=(del (m+1) k+del m k:ℕ) := by
  have eq : H^(k+1)=P*H^k+X*(P*H^k) := by
    calc _ = ((1+X)*P)*H^k := pow_succ' H k
         _ = _ := by ring
  rw [eq,map_add,coeff_succ_X_mul,coeff_del,coeff_del,Nat.cast_add]

theorem coeff_positive (m a : ℕ) :
    coeff (m+1) (H^a)=∑ j∈range a,(a.choose (j+1):ℚ)*2^(j+1)*m.choose j := by
  rw [power_expansion,map_sum,sum_range_succ']
  simp only [pow_zero,mul_one,Nat.choose_zero_right,Nat.cast_one,map_one,coeff_one,if_neg (by omega : m+1≠0),add_zero]
  apply sum_congr rfl
  intro j _
  have eq : Z^(j+1)=X*(P*Z^j) := by rw [pow_succ']; unfold Z; ring
  rw [coeff_C_mul,eq,coeff_succ_X_mul,coeff_basis]

end
end Conjectures.Schulte

/-! # Mittag-Leffler polynomials at nonnegative integers

The same binomial expansion evaluates the polynomial and gives its
exponential generating function at every nonnegative integer argument.
The factor from differentiating a coefficient exchanges the row index
with the argument.
-/

namespace Conjectures.Schulte
open Finset Polynomial
noncomputable section

def M (n : ℕ) : ℚ[X] :=
  if n = 0 then 1 else
    ∑ k ∈ Icc 1 n,
      C (((n - 1).factorial * k * 2 ^ k * n.choose k : ℕ) / (k.factorial : ℚ)) * descPochhammer ℚ k

theorem shift_Icc {R : Type*} [AddCommMonoid R] (a n : ℕ) (f : ℕ → R) :
    ∑ j∈Icc a (a+n),f j=∑ j∈range (n+1),f (a+j) := by
  have t : Icc a (a+n)=Ico a (a+n+1) := by ext i; simp
  rw [t,sum_Ico_eq_sum_range,show a+n+1-a=n+1 by omega]

theorem eval_M (k m : ℕ) : (M (k+1)).eval (m:ℚ) =
    ∑ j∈range (k+1),(k.factorial:ℚ)*(j+1)*2^(j+1)*(k+1).choose (j+1)*m.choose (j+1) := by
  unfold M
  simp only [Nat.add_one_ne_zero,if_false,Nat.add_sub_cancel,eval_finsetSum]
  rw [show k+1=1+k by omega,shift_Icc,show 1+k=k+1 by omega]
  apply sum_congr rfl
  intro j _
  rw [eval_mul,eval_C,descPochhammer_eval_eq_descFactorial,Nat.descFactorial_eq_factorial_mul_choose]
  simp only [show 1+j=j+1 by omega,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one]
  field_simp

theorem coeff_identity (k m : ℕ) : (M (k+1)).eval ((m+1:ℕ):ℚ)=
    k.factorial*((m+1:ℕ):ℚ)*PowerSeries.coeff (m+1) (H^(k+1)) := by
  rw [eval_M,coeff_positive,mul_sum]
  apply sum_congr rfl
  intro j _
  have h := congrArg (Nat.cast : ℕ → ℚ) (Nat.add_one_mul_choose_eq m j)
  push_cast at h ⊢
  linear_combination -(k.factorial:ℚ)*2^(j+1)*((k+1).choose (j+1):ℚ)*h

theorem sum_change_cutoff {R : Type*} [AddCommMonoid R] (a b : ℕ) (f : ℕ → R)
    (hf : ∀ j, a≤j ∨ b≤j → f j=0) :
    ∑ j∈range a,f j=∑ j∈range b,f j := by
  rcases le_total a b with h|h
  · exact sum_subset (range_mono h) fun j _ hj => hf j (Or.inl (by simpa using hj))
  · exact (sum_subset (range_mono h) fun j _ hj => hf j (Or.inr (by simpa using hj))).symm

theorem egf (n m : ℕ) : (M n).eval (m:ℚ)=n.factorial*PowerSeries.coeff n (H^m) := by
  cases n with
  | zero => simp [M,H,PowerSeries.coeff_zero_eq_constantCoeff,P,PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose]
  | succ k =>
    rw [eval_M,coeff_positive,mul_sum]
    rw [sum_change_cutoff (k+1) m _ (by
      intro j hj
      rcases hj with h|h
      · simp [Nat.choose_eq_zero_of_lt (show k+1<j+1 by omega)]
      · simp [Nat.choose_eq_zero_of_lt (show m<j+1 by omega)])]
    apply sum_congr rfl
    intro j _
    have h := congrArg (Nat.cast : ℕ → ℚ) (Nat.add_one_mul_choose_eq k j)
    rw [Nat.factorial_succ]
    push_cast at h ⊢
    linear_combination -(k.factorial:ℚ)*2^(j+1)*(m.choose (j+1):ℚ)*h

theorem M_degree (k : ℕ) : (M (k+1)).natDegree ≤ k+1 := by
  unfold M
  rw [if_neg (by omega)]
  apply natDegree_sum_le_of_forall_le
  intro j hj
  exact (natDegree_C_mul_le _ _).trans ((descPochhammer_natDegree ℚ j).le.trans (mem_Icc.mp hj).2)

theorem M_zero (k : ℕ) : (M (k+1)).coeff 0=0 := by
  rw [coeff_zero_eq_eval_zero]
  simpa only [Nat.cast_zero,Nat.choose_zero_succ,mul_zero,sum_const_zero] using eval_M k 0

theorem eval_shift (k : ℕ) (x : ℚ) : (M (k+1)).eval x =
    (∑ i∈Icc 2 (k+2),(M (k+1)).coeff (i-1)*x^(i-2))*x := by
  rw [show k+2=2+k by omega,shift_Icc,sum_mul,eval_eq_sum_range' (n:=k+1+1) (by have := M_degree k; omega),sum_range_succ',M_zero]
  simp only [zero_mul,add_zero]
  apply sum_congr rfl
  intro j _
  rw [show 2+j-1=j+1 by omega,show 2+j-2=j by omega,pow_succ]
  ring

end
end Conjectures.Schulte

/-! # Schulte's coordination triangle

The defining Riordan columns are powers of (1+x)/(1−x). The corresponding
Mittag-Leffler polynomials give these columns after division by the stated
factorial and the positive argument.
-/
namespace Conjectures.Schulte
open Finset Polynomial

/-- The Delannoy numbers D(n, k) = A008288(n, k), zero for n < k. -/
def D (n k : ℕ) : ℕ :=
  if k ≤ n then ∑ j ∈ Finset.range (n - k + 1), (n - k).choose j * k.choose j * 2 ^ j else 0

/-- A113413: T(n, k) = D(n, k) + D(n-1, k), with D(-1, k) = 0. -/
def T (n k : ℕ) : ℕ := D n k + if n = 0 then 0 else D (n - 1) k

/-- A137513 as a triangle with rows and columns indexed from 1. -/
noncomputable def A137513 (r c : ℕ) : ℚ := (M (r - 1)).coeff (c - 1)


theorem D_eq (k m : ℕ) : D (k+m) k=del m k := by
  unfold D del
  rw [if_pos (by omega),show k+m-k=m by omega]
  apply sum_change_cutoff
  intro j h
  rcases h with h|h
  · simp [Nat.choose_eq_zero_of_lt (show m<j by omega)]
  · simp [Nat.choose_eq_zero_of_lt (show k<j by omega)]

theorem actual_row (k m : ℕ) : (T (k+(m+1)) k:ℚ) =
    PowerSeries.coeff (m+1) (H^(k+1)) := by
  rw [coeff_row,T,if_neg (by omega),show k+(m+1)-1=k+m by omega,D_eq,D_eq]

theorem main (n k : ℕ) (h : k<n) :
    (T n k : ℚ) = (∑ i ∈ Icc 2 (k + 2), A137513 (k + 2) i * ((n - k : ℕ) : ℚ) ^ (i - 2)) /
      (k.factorial : ℚ) := by
  obtain ⟨m,rfl⟩ : ∃ m, n=k+(m+1) := ⟨n-k-1,by omega⟩
  rw [actual_row,show k+(m+1)-k=m+1 by omega]
  have he:=coeff_identity k m
  rw [eval_shift] at he
  unfold A137513
  rw [show k+2-1=k+1 by omega,eq_div_iff (by positivity)]
  apply mul_right_cancel₀ (b:=((m+1:ℕ):ℚ)) (by positivity)
  linear_combination -he

end Conjectures.Schulte

theorem OMA.solution : type_of% @OMA.S_oeis_a113413.main := by
  intro n k h
  exact Conjectures.Schulte.main n k h
