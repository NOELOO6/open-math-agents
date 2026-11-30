import OMAReductions.R_mo_514678_R1
import Mathlib

namespace OMA.P_mo_514678_R1_H2
open OMA.R_mo_514678_R1

private noncomputable def sign (b : ℕ → ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => 1
  | i+2 => @ite ℤ (IsSquare (b (i+1)^2 - 4*b i*b (i+2))) (Classical.propDecidable _)
      (sign b i) (-sign b i)

private lemma unitSign (b : ℕ → ℤ) (i : ℕ) : sign b i = 1 ∨ sign b i = -1 := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rcases i with _ | i
    · simp [sign]
    rcases i with _ | i
    · simp [sign]
    have prev := ih i (by omega)
    rw [sign]
    split <;> omega

theorem main : H2 := by
  intro n b tests
  refine ⟨fun j => sign b j * b j, ?_, ?_⟩
  · intro i
    rcases unitSign b i with h|h <;> simp [h]
  · intro i hi
    change IsSquare ((sign b (i+1)*b (i+1))^2 -
      4*(sign b i*b i)*(sign b (i+2)*b (i+2)))
    have hu := unitSign b i
    have hv := unitSign b (i+1)
    have recur : sign b (i+2) =
        @ite ℤ (IsSquare (b (i+1)^2 - 4*b i*b (i+2))) (Classical.propDecidable _)
          (sign b i) (-sign b i) := by rw [sign]
    by_cases minus : IsSquare (b (i+1)^2 - 4*b i*b (i+2))
    · rw [recur, if_pos minus]
      convert minus using 1 <;> rcases hu with h|h <;> rcases hv with g|g <;> rw [h,g] <;> ring
    · have plus := (tests i hi).resolve_left minus
      rw [recur, if_neg minus]
      convert plus using 1 <;> rcases hu with h|h <;> rcases hv with g|g <;> rw [h,g] <;> ring
end OMA.P_mo_514678_R1_H2

theorem OMA.solution : OMA.R_mo_514678_R1.H2 := OMA.P_mo_514678_R1_H2.main
