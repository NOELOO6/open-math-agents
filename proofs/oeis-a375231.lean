import OMAStatements.S_oeis_a375231
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FinCases

/-! # Spezia's checkerboard permanent conjecture

At n=2 the two-by-two matrix consists entirely of ones, so its permanent
is 2. Both the displayed terms of A375231 and its even-index formula give
3. This witness is unaffected by the discrepancy at n=1 between the
displayed terms and the odd-index formula.
-/

namespace OMA.S_oeis_a375231
open Finset

theorem permanent_two : (checker 2).permanent=2 := by
  have entries (i j : Fin 2) : checker 2 i j=1 := by fin_cases i <;> fin_cases j <;> decide
  simp [Matrix.permanent,entries,Fintype.card_perm]

theorem witness : a 2=3 ∧ (checker 2).permanent=2 := ⟨by decide,permanent_two⟩

theorem disproof : ¬ ∀ n, a n=(checker n).permanent := by
  intro h
  have h2 := h 2
  rw [witness.1,witness.2] at h2
  contradiction

theorem disproof_of_second_term {s : ℕ → ℕ} (hs : s 2=3) :
    ¬ ∀ n, s n=(checker n).permanent := by
  intro h
  have h2 := h 2
  rw [hs,permanent_two] at h2
  contradiction

end OMA.S_oeis_a375231

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a375231.main) :=
  OMA.S_oeis_a375231.disproof
