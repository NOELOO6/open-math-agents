import OMAStatements.S_mo_300511
import Mathlib

namespace Conjectures.SchurMoment
export OMA.S_mo_300511 (Extensions child euler tableauSchur letters multiplicity)
end Conjectures.SchurMoment

/-! Restriction of a Schur character to two letters and a cancellation-free second moment. -/
namespace Conjectures.SchurMoment
open Finset
noncomputable section

/-- Horizontal strips are indexed independently in the interlacing intervals. -/




lemma between {n : ℕ} (p : Fin (n+1) → ℕ) (hp : Antitone p) (c : Extensions p) (i : Fin n) :
    p i.succ ≤ child p c i ∧ child p c i ≤ p i.castSucc := by
  have lo := hp (Fin.castSucc_lt_succ (i:=i)).le
  have hi := (c i).isLt
  unfold child
  omega

/-- The exponent of x records the number of ones minus the number of twos.
All letters above two have weight one. -/
def branching {R : Type*} [AddCommMonoid R] (f : ℤ → R) :
    (r : ℕ) → (Fin (r+2) → ℕ) → R
  | 0,p => ∑ j ∈ range (p 0-p 1+1), f (2*(j:ℤ)-(p 0-p 1:ℕ))
  | r+1,p => ∑ c : Extensions p, branching f r (child p c)

/-- The two-row coefficient is d(d+1)(d+2)/6, where d is the row difference. -/
def evaluation : (r : ℕ) → (Fin (r+2) → ℕ) → ℚ
  | 0,p => let d : ℚ := (p 0 - p 1 : ℕ); d*(d+1)*(d+2)/6
  | r+1,p => ∑ c : Extensions p, evaluation r (child p c)

lemma square_sum (d : ℕ) :
    (∑ j ∈ range (d+1), (2*(j:ℚ)-d)^2) = (d:ℚ)*(d+1)*(d+2)/3 := by
  have hlin (n : ℕ) : (∑ j ∈ range (n+1), (j:ℚ)) = (n:ℚ)*(n+1)/2 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ,ih]; push_cast; ring
  have hsq (n : ℕ) : (∑ j ∈ range (n+1), (j:ℚ)^2) = (n:ℚ)*(n+1)*(2*n+1)/6 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ,ih]; push_cast; ring
  simp_rw [show ∀ j : ℕ, (2*(j:ℚ)-d)^2 = 4*(j:ℚ)^2 - (4*d)*j + (d:ℚ)^2 by intro j; ring]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,hlin,hsq]
  simp
  ring

theorem second_moment (r : ℕ) (p : Fin (r+2) → ℕ) :
    branching (fun z => (z:ℚ)^2) r p = 2 * evaluation r p := by
  induction r with
  | zero =>
    simp only [branching,evaluation,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast]
    rw [square_sum]
    ring
  | succ r ih =>
    rw [branching,evaluation,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => ih _)

end
end Conjectures.SchurMoment

/-! The character on two arbitrary variables and the remaining unit letters,
computed from ordinary semistandard tableaux by horizontal-strip branching. -/
namespace Conjectures.SchurMoment
open Finset
noncomputable section

def character {K : Type*} [CommSemiring K] (x y : K) :
    (r : ℕ) → (Fin (r+2) → ℕ) → K
  | 0,p => ∑ j ∈ range (p 0-p 1+1), x^(p 1+j) * y^(p 0-j)
  | r+1,p => ∑ c : Extensions p, character x y r (child p c)

lemma antitone_child {n : ℕ} {p : Fin (n+1) → ℕ} (hp : Antitone p) (c : Extensions p) :
    Antitone (child p c) := by
  intro i j hij
  rcases eq_or_lt_of_le hij with h|h
  · subst j; rfl
  · have hmid : i.succ ≤ j.castSucc := h
    exact (between p hp c j).2.trans ((hp hmid).trans (between p hp c i).1)

lemma character_powers (r : ℕ) (p : Fin (r+2) → ℕ) (hp : Antitone p) (x : ℝ) (hx : x≠0) :
    character x x⁻¹ r p = branching (fun z => x^z) r p := by
  induction r with
  | zero =>
    rw [character,branching]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have hp' : p 1 ≤ p 0 := hp (by decide : (0:Fin 2)≤1)
    have h : (2*(j:ℤ)-((p 0-p 1:ℕ):ℤ)) = ((p 1+j:ℕ):ℤ) - ((p 0-j:ℕ):ℤ) := by omega
    rw [h,zpow_sub₀ hx]
    simp only [zpow_natCast,div_eq_mul_inv,inv_pow]
  | succ r ih =>
    rw [character,branching]
    exact Finset.sum_congr rfl fun c _ => ih _ (antitone_child hp c)

lemma branch_scale (r : ℕ) (p : Fin (r+2) → ℕ) (c : ℝ) (f : ℤ → ℝ) :
    c * branching f r p = branching (fun z => c*f z) r p := by
  induction r with
  | zero => simp only [branching,Finset.mul_sum]
  | succ r ih => rw [branching,branching,Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => ih _)

lemma branch_deriv (r : ℕ) (p : Fin (r+2) → ℕ) (f : ℤ → ℝ → ℝ) (g : ℤ → ℝ) (x : ℝ)
    (h : ∀ z, HasDerivAt (f z) (g z) x) :
    HasDerivAt (fun t => branching (fun z => f z t) r p) (branching g r p) x := by
  induction r with
  | zero => simpa only [branching] using HasDerivAt.fun_sum (u:=range (p 0-p 1+1)) (fun j _ => h (2*(j:ℤ)-(p 0-p 1:ℕ)))
  | succ r ih =>
    simp only [branching]
    exact HasDerivAt.fun_sum (fun c _ => ih (child p c))

lemma branch_cast (r : ℕ) (p : Fin (r+2) → ℕ) (f : ℤ → ℚ) :
    ((branching f r p : ℚ):ℝ) = branching (fun z => (f z:ℝ)) r p := by
  induction r with
  | zero => simp [branching]
  | succ r ih => rw [branching,branching,Rat.cast_sum]; exact Finset.sum_congr rfl (fun _ _ => ih _)

end
end Conjectures.SchurMoment

/-! Evaluation of the actual second Euler derivative at the unit point. -/
namespace Conjectures.SchurMoment
open Finset Filter
open scoped Topology
noncomputable section



theorem evaluate_derivative (r : ℕ) (p : Fin (r+2) → ℕ) (hp : Antitone p) :
    euler (euler (fun t : ℝ => character t t⁻¹ r p)) 1 / 2 = (evaluation r p : ℝ) := by
  let f := fun t : ℝ => character t t⁻¹ r p
  have first (x : ℝ) (hx : x≠0) : euler f x = branching (fun z => (z:ℝ)*x^z) r p := by
    have near : f =ᶠ[𝓝 x] (fun t => branching (fun z => t^z) r p) := by
      filter_upwards [isOpen_ne.mem_nhds hx] with t ht
      exact character_powers r p hp t ht
    have hd := branch_deriv r p (fun z t => t^z) (fun z => (z:ℝ)*x^(z-1)) x
      (fun z => hasDerivAt_zpow z x (Or.inl hx))
    rw [euler,near.deriv_eq,hd.deriv,branch_scale]
    congr 1
    funext z
    have hh : x^(z-1)*x = x^z := by rw [← zpow_add_one₀ hx]; simp
    linear_combination (z:ℝ)*hh
  have near : euler f =ᶠ[𝓝 1] (fun t => branching (fun z => (z:ℝ)*t^z) r p) := by
    filter_upwards [isOpen_ne.mem_nhds (one_ne_zero : (1:ℝ)≠0)] with t ht
    exact first t ht
  have hd := branch_deriv r p (fun z t => (z:ℝ)*t^z) (fun z => (z:ℝ)^2) 1 (fun z => by
    simpa [pow_two] using (hasDerivAt_zpow z (1:ℝ) (Or.inl one_ne_zero)).const_mul (z:ℝ))
  change (1 * deriv (euler f) 1)/2 = _
  rw [near.deriv_eq,hd.deriv,one_mul]
  have hq := congrArg (fun q : ℚ => (q:ℝ)) (second_moment r p)
  rw [branch_cast] at hq
  push_cast at hq
  linarith

end
end Conjectures.SchurMoment

/-! Ordinary Schur polynomials on arbitrary alphabets from the full tableau branching rule. -/
namespace Conjectures.SchurMoment
open Finset
noncomputable section





lemma one_letter {K : Type*} [CommSemiring K] (x : Fin 1 → K) (p : Fin 1 → ℕ) :
    tableauSchur 1 x p = x 0 ^ p 0 := by
  simp [tableauSchur,Fin.sum_univ_one,Fin.last_zero]

lemma two_letter {K : Type*} [CommSemiring K] (x y : K) (p : Fin 2 → ℕ) (hp : Antitone p) :
    tableauSchur 2 ![x,y] p = character x y 0 p := by
  classical
  rw [tableauSchur,character]
  let e : Extensions p ≃ Fin (p 0-p 1+1) := Equiv.piUnique _
  rw [← Fin.sum_univ_eq_sum_range (fun j => x^(p 1+j) * y^(p 0-j))]
  apply Fintype.sum_equiv e
  intro c
  rw [one_letter,Fin.sum_univ_two,Fin.sum_univ_one]
  have hc := (c 0).isLt
  have h : p 1 ≤ p 0 := hp (by decide)
  change x ^ (p 1 + (c 0).val) * y ^ (p 0 + p 1 - (p 1 + (c 0).val)) =
    x ^ (p 1 + (c 0).val) * y ^ (p 0 - (c 0).val)
  congr 2 <;> omega

lemma specialize {K : Type*} [CommSemiring K] (x y : K) (r : ℕ) (p : Fin (r+2) → ℕ)
    (hp : Antitone p) : tableauSchur (r+2) (letters x y r) p = character x y r p := by
  induction r with
  | zero => exact two_letter x y p hp
  | succ r ih =>
    rw [tableauSchur,character]
    apply Finset.sum_congr rfl
    intro c _
    simpa only [letters,Fin.snoc_castSucc,Fin.snoc_last,one_pow,mul_one] using
      ih (child p c) (antitone_child hp c)

theorem schur_derivative (r : ℕ) (p : Fin (r+2) → ℕ) (hp : Antitone p) :
    euler (euler (fun x : ℝ => tableauSchur (r+2) (letters x x⁻¹ r) p)) 1 / 2 =
      (evaluation r p : ℝ) := by
  simp only [specialize _ _ _ _ hp]
  exact evaluate_derivative r p hp

end
end Conjectures.SchurMoment

/-! Positive finite sum, grouped by the difference of the two surviving row lengths. -/
namespace Conjectures.SchurMoment
open Finset
noncomputable section



lemma choose_three (d : ℕ) : ((d+2).choose 3 : ℚ) = d*(d+1)*(d+2)/6 := by
  have htwo (n : ℕ) : ((n+1).choose 2 : ℚ) = n*(n+1)/2 := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Nat.choose_succ_succ,Nat.cast_add,Nat.choose_one_right,ih]
      push_cast
      ring
  induction d with
  | zero => norm_num
  | succ d ih =>
    rw [Nat.choose_succ_succ,Nat.cast_add,ih,htwo (d+1)]
    push_cast
    ring

lemma weighted (r : ℕ) (p : Fin (r+2) → ℕ) (hp : Antitone p) (b : ℕ) (hb : p 0 ≤ b) :
    evaluation r p = ∑ d ∈ range (b+1), (multiplicity d r p : ℚ) * (d+2).choose 3 := by
  induction r with
  | zero =>
    have hm : p 0-p 1 ∈ range (b+1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single (p 0-p 1)]
    · simp [evaluation,multiplicity,choose_three]
    · intro j _ hj; simp [multiplicity,Ne.symm hj]
    · exact fun hh => (hh hm).elim
  | succ r ih =>
    rw [evaluation]
    simp only [multiplicity,Nat.cast_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro c _
    apply ih _ (antitone_child hp c)
    exact ((between p hp c 0).2).trans hb

theorem positive_formula (r : ℕ) (p : Fin (r+2) → ℕ) (hp : Antitone p) :
    euler (euler (fun x : ℝ => tableauSchur (r+2) (letters x x⁻¹ r) p)) 1 / 2 =
      ((∑ d ∈ range (p 0+1), multiplicity d r p * (d+2).choose 3 : ℕ):ℝ) := by
  rw [schur_derivative r p hp,weighted _ _ hp _ le_rfl]
  push_cast
  rfl

end
end Conjectures.SchurMoment
theorem OMA.solution : type_of% @OMA.S_mo_300511.main := Conjectures.SchurMoment.positive_formula
