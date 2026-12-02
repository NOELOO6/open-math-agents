import OMAStatements.S_mo_260424

/-!
# Proof of `mo-260424`: Restriction can increase the absolute value of a normal functional

We prove `OMA.S_mo_260424.main` by exhibiting explicit `2 × 2` complex (in fact rational) matrices
`A = !![20, 78 / 5; 0, 4 / 5]` and `B = Cᴴ * C = !![16, 12; 12, 10]` where `C = !![4, 3; 0, 1]`.

## Proof outline
1. `B = Cᴴ * C` is positive semidefinite immediately via `Matrix.PosSemidef.one.conjTranspose_mul_mul_same C`.
2. Direct entrywise arithmetic gives `B * B = !![400, 312; 312, 244] = Aᴴ * A` (corresponding to
   `A = Q * B` for the rational orthogonal matrix `Q = (1 / 5) * !![4, 3; -3, 4]`).
3. At `i = 0`, `(B 0 0).re = 16 < 20 = ‖A 0 0‖`.
-/

namespace MO260424

open Matrix
open scoped ComplexOrder

/-- Explicit factor matrix `C` with `B = Cᴴ * C`. -/
def Cmat : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(4 : ℂ), 3; 0, 1]

/-- Positive semidefinite witness `B = Cᴴ * C = !![16, 12; 12, 10]`. -/
def Bmat : Matrix (Fin 2) (Fin 2) ℂ :=
  Cmatᴴ * Cmat

/-- Rational witness `A = !![20, 78 / 5; 0, 4 / 5]` satisfying `Aᴴ * A = B * B`. -/
noncomputable def Amat : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(20 : ℂ), 78 / 5; 0, 4 / 5]

lemma Bmat_eq : Bmat = !![(16 : ℂ), 12; 12, 10] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Bmat, Cmat, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat] <;> norm_num

lemma Bmat_posSemidef : Bmat.PosSemidef := by
  have h : (Cmatᴴ * (1 : Matrix (Fin 2) (Fin 2) ℂ) * Cmat).PosSemidef :=
    Matrix.PosSemidef.one.conjTranspose_mul_mul_same Cmat
  simpa only [Bmat, Matrix.mul_one] using h

lemma Bmat_sq_eq : Bmat * Bmat = Amatᴴ * Amat := by
  rw [Bmat_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Amat, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat] <;> norm_num

lemma diag_strict_lt : (Bmat 0 0).re < ‖Amat 0 0‖ := by
  rw [Bmat_eq]
  simp [Amat]
  norm_num

/-- Main proof of `OMA.S_mo_260424.main`. -/
theorem main_proof : type_of% @OMA.S_mo_260424.main :=
  ⟨Amat, Bmat, Bmat_posSemidef, Bmat_sq_eq, ⟨0, diag_strict_lt⟩⟩

end MO260424

theorem OMA.solution : type_of% @OMA.S_mo_260424.main :=
  MO260424.main_proof
