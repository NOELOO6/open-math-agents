import OMAStatements.S_mo_403711
import Mathlib

/-!
# Alternating binary subsequences and the DELTA triangle

Source: https://mathoverflow.net/questions/403711.
Statement formalization by @Aryan-Poonacha, PR #118525. Proof by @NOELOO6.
The Newton basis gives a symmetric weighted path formula for arbitrary real parameters.
-/

namespace OMA.S_mo_403711
open Polynomial Finset
noncomputable section

/-- Extend assigned values of the monomials to a linear map on polynomials. -/
def extend {M : Type*} [AddCommMonoid M] [Module ℝ M] (v : ℕ → M) : ℝ[X] →ₗ[ℝ] M :=
  Polynomial.lsum fun n => (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (v n)

lemma extend_mono {M : Type*} [AddCommMonoid M] [Module ℝ M] (v : ℕ → M)
    (n : ℕ) (r : ℝ) : extend v (monomial n r) = r • v n := by
  simp [extend, Polynomial.lsum, sum_monomial_index]

lemma extend_pow {M : Type*} [AddCommMonoid M] [Module ℝ M] (v : ℕ → M) (n : ℕ) :
    extend v (X^n) = v n := by rw [←monomial_one_right_eq_X_pow, extend_mono, one_smul]

def moment (a : ℕ → ℝ) (b : ℕ) : ℝ[X] →ₗ[ℝ] ℝ := extend (fun t => a (2^t*b))

@[simp] lemma moment_Cmul (a : ℕ → ℝ) (b : ℕ) (c : ℝ) (f : ℝ[X]) :
    moment a b (C c*f) = c*moment a b f := by
  rw [←smul_eq_C_mul, map_smul]; rfl

@[simp] lemma moment_pow (a : ℕ → ℝ) (b t : ℕ) :
    moment a b (X^t) = a (2^t*b) := extend_pow _ _

theorem moment_shift (a : ℕ → ℝ) (b : ℕ) (f : ℝ[X]) :
    moment a (2*b) f = moment a b (X*f) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp [mul_add, hf, hg]
  | monomial n c =>
    simp only [X_mul_monomial, moment, extend_mono]
    rw [show 2^n*(2*b) = 2^(n+1)*b by ring]

theorem moment_initial {a : ℕ → ℝ} (ha : a 0=1) (f : ℝ[X]) :
    moment a 0 f = f.eval 1 := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp [hf,hg]
  | monomial n c => simp [moment, extend_mono, ha]

def kernel (p q : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | n+1 => (C p+X)*kernel p q n + C q*X^(n+1)

def advance (p q : ℝ) : ℝ[X] →ₗ[ℝ] ℝ[X] :=
  extend (fun n => X*kernel p q n)

@[simp] lemma advance_Cmul (p q c : ℝ) (f : ℝ[X]) :
    advance p q (C c*f) = C c*advance p q f := by
  rw [←smul_eq_C_mul, map_smul, smul_eq_C_mul]

@[simp] lemma advance_one (p q : ℝ) : advance p q 1 = X := by
  simpa [advance,kernel] using (extend_pow (fun n => (X:ℝ[X])*kernel p q n) 0)

/-- The transfer operator is determined by this multiplication identity, even when p=0. -/
theorem advance_X (p q : ℝ) (f : ℝ[X]) :
    advance p q (X*f) = (C p+X)*advance p q f + C q*X^2*f := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp only [mul_add, map_add, hf, hg]; ring
  | monomial n c =>
    rw [X_mul_monomial]
    simp only [advance, extend_mono, smul_eq_C_mul, kernel]
    rw [←C_mul_X_pow_eq_monomial, pow_succ]
    ring

section
variable {a : ℕ → ℝ} {p q : ℝ}
variable (ho : ∀ n, a (2*n+1) = a n)
variable (he : ∀ i b, a (2^(i+1)*(2*b+1)) =
  p*a (2^i*(2*b+1))+q*a (2^(i+1)*b)+a (2^i*(4*b+1)))

include ho he

theorem odd_kernel (t b : ℕ) : a (2^t*(2*b+1)) = moment a b (kernel p q t) := by
  induction t generalizing b with
  | zero =>
    simpa only [pow_zero, one_mul, kernel] using (ho b).trans
      ((show moment a b 1 = a b by simpa using moment_pow a b 0).symm)
  | succ t ih =>
    rw [he, kernel, add_mul, map_add, map_add, moment_Cmul, moment_Cmul, moment_pow,
      ←moment_shift, ←ih, ←ih]
    rw [show 4*b+1 = 2*(2*b)+1 by ring]
    ring

theorem append_pair (b : ℕ) (f : ℝ[X]) :
    moment a (4*b+1) f = moment a b (advance p q f) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp [hf,hg]
  | monomial t c =>
    simp only [moment, advance, extend_mono]
    change c*a (2^t*(4*b+1)) = moment a b (c • (X*kernel p q t))
    rw [map_smul, ←moment_shift, ←odd_kernel ho he, show 4*b+1 = 2*(2*b)+1 by ring]
    rfl

end
end
end OMA.S_mo_403711

namespace OMA.S_mo_403711
open Polynomial
noncomputable section

def lambda (p : ℝ) (j : ℕ) : ℝ := 1+j*p

def basis (p : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | j+1 => (X-C (lambda p j))*basis p j

def upper (q : ℝ) (j : ℕ) : ℝ := 1+j*q

def diagWeight (p q : ℝ) (j : ℕ) : ℝ := 1+2*j*(p+q)+j*(2*(j:ℝ)-1)*p*q

def lower (p q : ℝ) (j : ℕ) : ℝ := j*(1+((j:ℝ)-1)*p)*(p+q+((j:ℝ)-1)*p*q)

lemma advance_factor (p q l : ℝ) (f : ℝ[X]) :
    advance p q ((X-C l)*f) =
      (X+C p-C l)*advance p q f + C q*X^2*f := by
  rw [sub_mul, map_sub, advance_X, advance_Cmul]
  ring

lemma newton_step (p q : ℝ) (j : ℕ) :
    advance p q (basis p (j+1)) = X*basis p (j+1) +
      ((j+1:ℕ):ℝ[X])*X*(C p+C q*X)*basis p j := by
  induction j with
  | zero =>
    conv_lhs => rw [basis, advance_factor]
    simp [basis,lambda]; ring
  | succ j ih =>
    conv_lhs => rw [basis, advance_factor, ih]
    simp only [basis, lambda, Nat.cast_succ, map_add, map_mul, map_one, map_natCast]
    ring

@[simp] lemma initial_basis (p : ℝ) (j : ℕ) :
    (basis p j).eval 1 = if j=0 then 1 else 0 := by
  induction j with
  | zero => simp [basis]
  | succ j ih => cases j <;> simp_all [basis,lambda]

lemma base_expansion (p q : ℝ) :
    advance p q (basis p 0) =
      C (upper q 0)*basis p 1 + C (diagWeight p q 0)*basis p 0 := by
  simp [basis,lambda,upper,diagWeight]

/-- Matrix of the binary recurrence in the Newton basis. -/
theorem newton_expansion (p q : ℝ) (j : ℕ) :
    advance p q (basis p (j+1)) =
      C (upper q (j+1))*basis p (j+2) + C (diagWeight p q (j+1))*basis p (j+1) +
        C (lower p q (j+1))*basis p j := by
  rw [newton_step]
  simp [basis, lambda, upper, diagWeight, lower]
  have hc : C (2:ℝ) = (2:ℝ[X]) := by
    rw [show (2:ℝ)=1+1 by norm_num,map_add,map_one] <;> norm_num
  simp only [hc]
  ring

end
end OMA.S_mo_403711

namespace OMA.S_mo_403711
open Polynomial Finset
noncomputable section

/-- Weight of a rise terminating at height h. The zero value handles the lower boundary. -/
def rise (p q : ℝ) (h : ℕ) : ℝ :=
  let j : ℝ := (h/2 : ℕ)
  if h%2=0 then j*(p+q+(j-1)*p*q) else (1+j*p)*(1+j*q)

lemma rise_even (p q : ℝ) (j : ℕ) : rise p q (2*j) =
    (j:ℝ)*(p+q+((j:ℝ)-1)*p*q) := by simp [rise]
lemma rise_odd (p q : ℝ) (j : ℕ) : rise p q (2*j+1) =
    (1+(j:ℝ)*p)*(1+(j:ℝ)*q) := by simp [rise, show (2*j+1)/2=j by omega]
@[simp] lemma rise_zero (p q : ℝ) : rise p q 0 = 0 := by simp [rise]
@[simp] lemma rise_one (p q : ℝ) : rise p q 1 = 1 := by simp [rise]

lemma rise_swap (p q : ℝ) (h : ℕ) : rise p q h = rise q p h := by
  simp only [rise]
  split_ifs <;> ring

/-- Weighted nonnegative walks of t unit steps from h to zero. -/
def paths (p q : ℝ) : ℕ → ℕ → ℝ
  | 0, h => if h=0 then 1 else 0
  | t+1, 0 => rise p q 1 * paths p q t 1
  | t+1, h+1 => paths p q t h + rise p q (h+2)*paths p q t (h+2)

lemma paths_swap (p q : ℝ) (t h : ℕ) : paths p q t h = paths q p t h := by
  induction t generalizing h with
  | zero => rfl
  | succ t ih => cases h <;> simp only [paths, rise_swap p q, ih]

lemma paths_short (p q : ℝ) (t h : ℕ) (ht : t<h) : paths p q t h = 0 := by
  induction t generalizing h with
  | zero => simp [paths, show h≠0 by omega]
  | succ t ih =>
    cases h with
    | zero => omega
    | succ h => simp [paths, ih h (by omega), ih (h+2) (by omega)]

lemma paths_down (p q : ℝ) (h : ℕ) : paths p q h h = 1 := by
  induction h with
  | zero => rfl
  | succ h ih => simp [paths, ih, paths_short p q h (h+2) (by omega)]

/-- The DELTA recursion groups walks by the height of their first rise. -/
theorem first_rise (p q : ℝ) (n h : ℕ) :
    paths p q (2*(n+1)+h) h =
      ∑ j ∈ range (h+1), rise p q (j+1)*paths p q (2*n+(j+1)) (j+1) := by
  induction h with
  | zero =>
    simp only [Nat.add_zero, Nat.zero_add, sum_range_one]
    rw [show 2*(n+1) = (2*n+1)+1 by omega, paths]
  | succ h ih =>
    rw [show 2*(n+1)+(h+1) = (2*(n+1)+h)+1 by omega, paths, ih,
      sum_range_succ (n:=h+1), show 2*(n+1)+h=2*n+(h+2) by omega]

lemma rise_two (q : ℝ) (j : ℕ) :
    rise 2 q (j+1) = ((j:ℝ)+1)*(1+(j:ℝ)*q/2) := by
  obtain ⟨k,rfl|rfl⟩ : ∃ k, j=2*k ∨ j=2*k+1 :=
    ⟨j/2,by omega⟩
  · rw [rise_odd]; push_cast; ring
  · rw [show 2*k+1+1=2*(k+1) by omega,rise_even]; push_cast; ring

lemma eval_weight (q : ℝ) (j : ℕ) : (weight j).eval (q-1) = rise 2 q (j+1) := by
  simp [weight,rise_two];ring

theorem delta_eval (q : ℝ) (n h : ℕ) : (row n h).eval (q-1) = paths 2 q (2*n+h) h := by
  induction n generalizing h with
  | zero => simp [row, paths_down]
  | succ n ih => simp only [row, eval_finset_sum, eval_mul, eval_weight, ih, first_rise]

end
end OMA.S_mo_403711

namespace OMA.S_mo_403711
open Polynomial Finset
noncomputable section

def alt : ℕ → ℕ
  | 0 => 0
  | n+1 => 4*alt n + 1

lemma alt_index (n : ℕ) : (4^n-1)/3 = alt n := by
  have h (k : ℕ) : 4^k = 3*alt k+1 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ,ih,alt];ring
  rw [h]; omega

def scale (p q : ℝ) : ℕ → ℝ
  | 0 => 1
  | j+1 => lower p q (j+1)*scale p q j

lemma diagonal_heights (p q : ℝ) (j : ℕ) :
    diagWeight p q j = rise p q (2*j)+rise p q (2*j+1) := by
  rw [rise_even,rise_odd]; unfold diagWeight;ring

lemma adjacent_heights (p q : ℝ) (j : ℕ) :
    upper q j * lower p q (j+1) = rise p q (2*j+1)*rise p q (2*j+2) := by
  rw [rise_odd, show 2*j+2=2*(j+1) by omega,rise_even]
  simp [upper,lower];ring

lemma weighted_scale (p q : ℝ) (j : ℕ) :
    upper q j*scale p q (j+1) =
      (rise p q (2*j+1)*rise p q (2*j+2))*scale p q j := by
  rw [scale,←mul_assoc,adjacent_heights]

lemma pair_ground (p q : ℝ) (n : ℕ) :
    paths p q (2*(n+1)) 0 = (rise p q 1)*paths p q (2*n) 0 +
      (rise p q 1*rise p q 2)*paths p q (2*n) 2 := by
  rw [show 2*(n+1)=2*n+1+1 by omega]
  simp only [paths];ring

lemma pair_above (p q : ℝ) (n j : ℕ) :
    paths p q (2*(n+1)) (2*(j+1)) = paths p q (2*n) (2*j) +
      (rise p q (2*(j+1))+rise p q (2*(j+1)+1))*paths p q (2*n) (2*(j+1)) +
      (rise p q (2*(j+1)+1)*rise p q (2*(j+1)+2))*paths p q (2*n) (2*(j+2)) := by
  rw [show 2*(n+1)=2*n+1+1 by omega,show 2*(j+1)=2*j+1+1 by omega,
    show 2*(j+2)=2*j+4 by omega]
  simp only [paths];ring

section
variable {a : ℕ → ℝ} {p q : ℝ} (h0 : a 0=1)
variable (ho : ∀ k, a (2*k+1) = a k)
variable (he : ∀ i b, a (2^(i+1)*(2*b+1)) =
  p*a (2^i*(2*b+1))+q*a (2^(i+1)*b)+a (2^i*(4*b+1)))

include h0 ho he

/-- Pairing steps in a Dyck path recovers the tridiagonal action of the binary map. -/
theorem transfer (n j : ℕ) :
    moment a (alt n) (basis p j) = scale p q j * paths p q (2*n) (2*j) := by
  induction n generalizing j with
  | zero =>
    rw [alt, moment_initial h0, initial_basis]
    cases j <;> simp [scale,paths]
  | succ n ih =>
    rw [alt, append_pair ho he]
    cases j with
    | zero =>
      rw [base_expansion,map_add,moment_Cmul,moment_Cmul,ih,ih]
      simp only [Nat.mul_zero, Nat.mul_one, pair_ground, scale, upper, diagWeight, lower,
        Nat.cast_one, Nat.cast_zero, rise_one, mul_one, one_mul, zero_mul, mul_zero,
        zero_add, add_zero, sub_self]
      have h := adjacent_heights p q 0
      simp [rise, upper, lower] at h ⊢
      ring
    | succ j =>
      rw [newton_expansion,map_add,map_add,moment_Cmul,moment_Cmul,moment_Cmul,ih,ih,ih,
        pair_above]
      rw [←mul_assoc (upper q (j+1)), weighted_scale, diagonal_heights]
      conv_lhs => rhs; rw [←mul_assoc, ←scale]
      ring

theorem subsequence_paths (n : ℕ) : a ((4^n-1)/3) = paths p q (2*n) 0 := by
  have h := transfer h0 ho he n 0
  have hu : moment a (alt n) (basis p 0) = a (alt n) := by
    change moment a (alt n) 1 = _
    simpa using moment_pow a (alt n) 0
  simpa only [alt_index, hu, scale, one_mul, Nat.mul_zero] using h

end

lemma row_degree (n h : ℕ) : (row n h).natDegree ≤ n := by
  induction n generalizing h with
  | zero => simp [row]
  | succ n ih =>
    rw [row]
    apply natDegree_sum_le_of_forall_le
    intro j _
    have hw : (weight j).natDegree ≤ 1 := by
      unfold weight
      apply natDegree_add_le_of_degree_le
      · exact (natDegree_C_mul_le ..).trans (by simp)
      · simp
    exact (natDegree_mul_le ..).trans (by have := ih (j+1); omega)

lemma triangle_value (q : ℝ) (n : ℕ) :
    paths 2 q (2*n) 0 = ∑ k ∈ range (n+1), (q-1)^(n-k)*T n k := by
  have hh := delta_eval q n 0
  rw [Nat.add_zero,eval_eq_sum_range' (show (row n 0).natDegree<n+1 by
    have := row_degree n 0; omega)] at hh
  rw [←hh]
  simp only [T]
  simpa [mul_comm] using (sum_range_reflect
    (fun i => (row n 0).coeff i*(q-1)^i) (n+1)).symm

/-- Both equalities of the proposed formula for every real q and every binary depth. -/
theorem complete (a : ℕ → ℝ → ℝ → ℝ)
    (h0 : ∀ p q, a 0 p q = 1)
    (ho : ∀ n p q, a (2*n+1) p q = a n p q)
    (he : ∀ i b p q, a (2^(i+1)*(2*b+1)) p q =
      p*a (2^i*(2*b+1)) p q + q*a (2^(i+1)*b) p q + a (2^i*(4*b+1)) p q)
    (n : ℕ) (q : ℝ) :
    let m := (4^n-1)/3
    a m 2 q = a m q 2 ∧ a m q 2 = ∑ k ∈ range (n+1), (q-1)^(n-k)*T n k := by
  have h (p q : ℝ) := subsequence_paths (a:=fun i => a i p q) (h0 p q)
    (fun k => ho k p q) (fun i b => he i b p q) n
  dsimp only
  rw [h 2 q,h q 2,←paths_swap 2 q]
  exact ⟨rfl,triangle_value q n⟩

end
end OMA.S_mo_403711

namespace OMA.S_mo_403711
open Polynomial Finset
noncomputable section

/-- The two DELTA inputs for arbitrary fixed p, written as the affine polynomial r_j X+s_j. -/
def generalWeight (p : ℝ) (j : ℕ) : ℝ[X] :=
  let k : ℝ := (j/2 : ℕ)
  if j%2=0 then C (k*(1+k*p))*X + C ((k+1)*(1+k*p))
  else C ((k+1)*(1+k*p))*X + C ((k+1)*(1+(k+1)*p))

lemma eval_general_weight (p q : ℝ) (j : ℕ) :
    (generalWeight p j).eval (q-1) = rise p q (j+1) := by
  obtain ⟨k,rfl|rfl⟩ : ∃ k, j=2*k ∨ j=2*k+1 := ⟨j/2,by omega⟩
  · rw [rise_odd];simp [generalWeight];ring
  · rw [show 2*k+1+1=2*(k+1) by omega,rise_even]
    simp [generalWeight, show (2*k+1)/2=k by omega];ring

def generalRow (p : ℝ) : ℕ → ℕ → ℝ[X]
  | 0, _ => 1
  | n+1,h => ∑ j ∈ range (h+1),generalWeight p j*generalRow p n (j+1)

lemma general_eval (p q : ℝ) (n h : ℕ) :
    (generalRow p n h).eval (q-1) = paths p q (2*n+h) h := by
  induction n generalizing h with
  | zero => simp [generalRow,paths_down]
  | succ n ih => simp only [generalRow,eval_finset_sum,eval_mul,eval_general_weight,ih,first_rise]

lemma general_degree (p : ℝ) (n h : ℕ) : (generalRow p n h).natDegree ≤ n := by
  induction n generalizing h with
  | zero => simp [generalRow]
  | succ n ih =>
    rw [generalRow]
    apply natDegree_sum_le_of_forall_le
    intro j _
    have hw : (generalWeight p j).natDegree ≤ 1 := by
      unfold generalWeight
      split <;> apply natDegree_add_le_of_degree_le
      all_goals first | exact (natDegree_C_mul_le ..).trans (by simp) | (rw [natDegree_C]; decide)
    exact (natDegree_mul_le ..).trans (by have := ih (j+1); omega)

/-- The explicit triangle generalization requested in the original question. -/
theorem general_triangle {a : ℕ → ℝ} {p q : ℝ} (h0 : a 0=1)
    (ho : ∀ k, a (2*k+1) = a k)
    (he : ∀ i b, a (2^(i+1)*(2*b+1)) =
      p*a (2^i*(2*b+1))+q*a (2^(i+1)*b)+a (2^i*(4*b+1)))
    (n : ℕ) : a ((4^n-1)/3) =
      ∑ k ∈ range (n+1), (q-1)^(n-k)*(generalRow p n 0).coeff (n-k) := by
  rw [subsequence_paths h0 ho he]
  have hh := general_eval p q n 0
  rw [Nat.add_zero,eval_eq_sum_range' (show (generalRow p n 0).natDegree < n+1 by
    have := general_degree p n 0; omega)] at hh
  rw [←hh]
  simpa [mul_comm] using (sum_range_reflect
    (fun i => (generalRow p n 0).coeff i*(q-1)^i) (n+1)).symm

end
end OMA.S_mo_403711

namespace OMA.S_mo_403711
open Finset
noncomputable section

def lowPower (n : ℕ) := 2^padicValNat 2 n

/-- The original parameterized sequence, defined by well-founded recursion on its index. -/
def sequence (n : ℕ) (p q : ℝ) : ℝ :=
  if n=0 then 1 else if n%2=1 then sequence (n/2) p q
  else p*sequence (n/2) p q + q*sequence (n/2-lowPower (n/2)) p q +
    sequence (n-lowPower (n/2)) p q
termination_by n
decreasing_by
  all_goals have hh : 0 < lowPower (n/2) := Nat.two_pow_pos _
  all_goals omega

@[simp] lemma sequence_zero (p q : ℝ) : sequence 0 p q = 1 := by rw [sequence];simp

lemma sequence_odd (n : ℕ) (p q : ℝ) : sequence (2*n+1) p q = sequence n p q := by
  rw [sequence]
  simp [show 2*n+1≠0 by omega,show (2*n+1)%2=1 by omega,show (2*n+1)/2=n by omega]

lemma sequence_even (i b : ℕ) (p q : ℝ) : sequence (2^(i+1)*(2*b+1)) p q =
    p*sequence (2^i*(2*b+1)) p q + q*sequence (2^(i+1)*b) p q + sequence (2^i*(4*b+1)) p q := by
  let t := 2^i*(2*b+1)
  have ht : 0<t := by dsimp [t]; positivity
  have hi : 2^(i+1)*(2*b+1) = 2*t := by dsimp [t];ring
  have hl : lowPower t = 2^i := by
    unfold lowPower t
    rw [padicValNat.mul (by positivity) (by positivity),padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd (by omega : ¬2 ∣ 2*b+1),Nat.add_zero]
  have ha : t-2^i=2^(i+1)*b := by
    dsimp [t]; rw [show 2^i*(2*b+1) = 2^(i+1)*b+2^i by ring, Nat.add_sub_cancel]
  have hb : 2*t-2^i=2^i*(4*b+1) := by
    dsimp [t]; rw [show 2*(2^i*(2*b+1)) = 2^i*(4*b+1)+2^i by ring, Nat.add_sub_cancel]
  rw [hi,sequence, if_neg (by omega),if_neg (by omega)]
  simp only [show 2*t/2=t by omega,hl,ha,hb]
  rfl

/-- The formula for the actual sequence, constructed above for every pair of real parameters. -/
theorem sequence_triangle (n : ℕ) (p q : ℝ) : sequence ((4^n-1)/3) p q =
    ∑ k ∈ range (n+1), (q-1)^(n-k)*(generalRow p n 0).coeff (n-k) :=
  general_triangle (a:=fun j => sequence j p q) (sequence_zero p q)
    (fun j => sequence_odd j p q) (fun i b => sequence_even i b p q) n

end
end OMA.S_mo_403711

theorem OMA.solution : type_of% @OMA.S_mo_403711.main := OMA.S_mo_403711.complete
