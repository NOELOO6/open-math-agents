import OMAStatements.S_mo_470654

/-!
# Proof of mo-470654

For Hermitian matrices `D` and `H` and any `z : ℂ` with `z.im ≠ 0`, the spectra of both `D`
and the Hermitian block matrix `M = Matrix.fromBlocks H E Eᴴ D` are contained in `ℝ`, so the
pencils `K = zI - D` and `P = zI - M = Matrix.fromBlocks (zI - H) (-E) (-Eᴴ) K` are units.
Applying the block Schur complement lemmas around the invertible lower-right block `K` yields
invertibility of `S = A - B * K⁻¹ * C`, the determinant identity `P.det = K.det * S.det`,
and the explicit block formula for `P⁻¹`.
-/

open Matrix OMA.S_mo_470654

private lemma isUnit_pencil_of_isHermitian {n : Type} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) :
    IsUnit (pencil z M) := by
  have hz_not : z ∉ spectrum ℂ M := by
    rw [hM.spectrum_eq_image_range]
    rintro ⟨r, -, hr⟩
    exact hz (by rw [← hr]; simp)
  have h_alg : algebraMap ℂ (Matrix n n ℂ) z = Matrix.scalar n z := by
    ext i j
    simp [Matrix.algebraMap_matrix_apply, Matrix.diagonal_apply]
  rw [spectrum.mem_iff, not_not, h_alg] at hz_not
  exact hz_not

theorem OMA.solution : type_of% @OMA.S_mo_470654.main := by
  intro I _ _ D H E hD hH z hz
  dsimp only
  let A := pencil z H
  let B := -E
  let C := -E.conjTranspose
  let K := pencil z D
  have hK_unit : IsUnit K := isUnit_pencil_of_isHermitian hD hz
  have hM_herm : (Matrix.fromBlocks H E E.conjTranspose D).IsHermitian :=
    Matrix.isHermitian_fromBlocks_iff.mpr
      ⟨hH, rfl, Matrix.conjTranspose_conjTranspose E, hD⟩
  have hP_eq : pencil z (Matrix.fromBlocks H E E.conjTranspose D) =
      Matrix.fromBlocks A B C K := by
    ext i j
    cases i <;> cases j <;>
      simp [A, B, C, K, pencil, Matrix.diagonal_apply]
  have hP_unit : IsUnit (Matrix.fromBlocks A B C K) := by
    rw [← hP_eq]
    exact isUnit_pencil_of_isHermitian hM_herm hz
  cases hK_unit.nonempty_invertible
  cases hP_unit.nonempty_invertible
  let := Matrix.invertibleOfFromBlocks₂₂Invertible A B C K
  have hS_unit : IsUnit (A - B * K⁻¹ * C) := by
    rw [← Matrix.invOf_eq_nonsing_inv K]
    exact isUnit_of_invertible (A - B * ⅟K * C)
  have hdet : (Matrix.fromBlocks A B C K).det = K.det * (A - B * K⁻¹ * C).det := by
    simpa [Matrix.invOf_eq_nonsing_inv K] using Matrix.det_fromBlocks₂₂ A B C K
  have hinv : (Matrix.fromBlocks A B C K)⁻¹ =
      Matrix.fromBlocks (A - B * K⁻¹ * C)⁻¹ (-((A - B * K⁻¹ * C)⁻¹ * B * K⁻¹))
        (-(K⁻¹ * C * (A - B * K⁻¹ * C)⁻¹))
        (K⁻¹ + K⁻¹ * C * (A - B * K⁻¹ * C)⁻¹ * B * K⁻¹) := by
    have h1 := Matrix.invOf_fromBlocks₂₂_eq A B C K
    rw [Matrix.invOf_eq_nonsing_inv (Matrix.fromBlocks A B C K),
      Matrix.invOf_eq_nonsing_inv (A - B * ⅟K * C),
      Matrix.invOf_eq_nonsing_inv K] at h1
    exact h1
  exact ⟨hK_unit, hS_unit, hdet, hinv⟩
