import OMAStatements.S_oeis_a295089
import Mathlib.Tactic

open OMA.S_oeis_a295089 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a295089.main) := by
  intro h
  have count : a131649 5 = 18 := by decide +kernel
  have e := h 2 (by decide)
  change 17 = a131649 5 + 1 at e
  omega
