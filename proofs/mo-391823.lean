import OMAStatements.S_mo_391823
import Mathlib

namespace OMA.S_mo_391823
open Finset
noncomputable section

theorem nonsingular {n : ℕ} (Z : Module.Basis (Nat.Partition n) ℚ (Profile n)) :
    (rows Z).det ≠ 0 := by
  classical
  let e := Pi.basisFun ℚ (Nat.Partition n)
  have h : (e.toMatrix Z).det ≠ 0 := by
    rw [← e.det_apply]
    exact (e.isUnit_det Z).ne_zero
  have he : rows Z = (e.toMatrix Z).transpose := by
    ext i j
    exact (Pi.basisFun_repr ℚ (Nat.Partition n) (Z i) j).symm
  rwa [he, Matrix.det_transpose]

theorem row_coordinate {n : ℕ} (Z : Module.Basis (Nat.Partition n) ℚ (Profile n))
    (l : Nat.Partition n) (v : Profile n) :
    ((rows Z).updateRow l v).det = Z.repr v l * (rows Z).det := by
  classical
  have h := Matrix.det_updateRow_sum (rows Z) l (fun i => Z.repr v i)
  have hv : (∑ i, Z.repr v i • rows Z i) = v := Z.sum_repr v
  rwa [hv] at h

theorem formula {m d : ℕ} (Z : Module.Basis (Nat.Partition (m+d)) ℚ (Profile (m+d)))
    (f : Profile m) (V : Nat.Partition d → Profile d) (l : Nat.Partition (m+d)) (w : Profile d) :
    evaluation (skew Z f V l) w = ((rows Z).updateRow l (replacement f V w)).det / (rows Z).det := by
  classical
  rw [row_coordinate, mul_div_cancel_right₀ _ (nonsingular Z)]
  simp only [evaluation, skew, replacement, map_sum, map_smul, Finsupp.finsetSum_apply,
    Finsupp.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro t _
  ring

theorem certified {m d : ℕ} (Z : Module.Basis (Nat.Partition (m+d)) ℚ (Profile (m+d)))
    (f : Profile m) (V : Nat.Partition d → Profile d) (l : Nat.Partition (m+d)) :
    (rows Z).det ≠ 0 ∧
    (∀ w : Profile d, evaluation (skew Z f V l) w =
      ((rows Z).updateRow l (replacement f V w)).det / (rows Z).det) ∧
    (∀ t : Nat.Partition d, skew Z f V l t =
      ((rows Z).updateRow l (replacement f V (unitWeight t))).det / (rows Z).det) ∧
    (∀ N : ℕ, evaluation (skew Z f V l) (ones N) =
      ((rows Z).updateRow l (replacement f V (ones N))).det / (rows Z).det) := by
  refine ⟨nonsingular Z, formula Z f V l, ?_, fun N => formula Z f V l (ones N)⟩
  intro t
  simpa [evaluation, unitWeight] using formula Z f V l (unitWeight t)

end
end OMA.S_mo_391823

theorem OMA.solution : type_of% @OMA.S_mo_391823.main := @OMA.S_mo_391823.certified
