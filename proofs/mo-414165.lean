import OMAStatements.S_mo_414165
import Mathlib

/-! Counterexample by @NOELOO6 to the ordinary Schur specialization identity. -/
namespace OMA.S_mo_414165

/-- At degree three the two sides at λ=(2) give 43 and 2. -/
theorem small_witness : leftCoeff [2] 3=43 ∧ rightCoeff [2] 3=2 := by decide

theorem disproof : ¬ (∀ lam, IsPartition lam → ∀ d, leftCoeff lam d=rightCoeff lam d) := by
  intro h
  have hp : IsPartition [2] := by simp [IsPartition]
  have e := h [2] hp 3
  rw [small_witness.1,small_witness.2] at e
  contradiction

/-- The three contributing shapes have substitution coefficients 1, 2 and -1. -/
theorem contributing_shapes :
    (partitionsWithin 3 3 3).filter (fun mu => contains mu [2]) = [[2],[2,1],[3]] ∧
    schurCoefficient [2] [2]=1 ∧ schurCoefficient [2] [3]=2 ∧
    schurCoefficient [2] [2,1]= -1 := by decide

/-- Multiplying the separately displayed skew-tableau version by 3! clears all
denominators. Each skew shape at this degree is empty or a single box. -/
theorem edited_witness :
    3 * inverseSchurCoeff [2] false 3 +
      (2:ℤ)^3 * inverseSchurCoeff [3] false 3 +
      (-1:ℤ)^3 * inverseSchurCoeff [2,1] false 3 = 39 ∧
    3 * inverseSchurCoeff [2] true 3 = 6 := by decide

end OMA.S_mo_414165

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_414165.main) := OMA.S_mo_414165.disproof
