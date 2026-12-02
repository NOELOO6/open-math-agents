import OMAStatements.S_mo_231738

/-!
# Proof of `mo-231738`: Counterexample to rank-one convergence of the `p = 1` projection iteration

We prove `OMA.S_mo_231738.main` by exhibiting `n = 2`, `N = 4`, and the four spanning,
nonzero, pairwise distinct, non-pairwise-orthogonal vectors
`v 0 = (1, 0)`, `v 1 = (0, 1)`, `v 2 = (1, 1)`, `v 3 = (1, -1)` in `ℝ²`.

For these four vectors, `initial 2 = (1 / 2) • 1` is an exact fixed point of `step v`, so the
iterates are constant and converge only to `initial 2`, which fails idempotence
(`(initial 2 * initial 2) 0 0 = 1 / 4 ≠ 1 / 2 = initial 2 0 0`).
-/

namespace MO231738

open Filter OMA.S_mo_231738
open scoped Matrix Topology

/-- Four spanning nonzero vectors in `ℝ²` forming a tight frame of rank `2`. -/
def vec : Fin 4 → Fin 2 → ℝ
  | 0 => ![1, 0]
  | 1 => ![0, 1]
  | 2 => ![1, 1]
  | 3 => ![1, -1]

lemma vec_injective : Function.Injective vec := by
  intro a b h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  fin_cases a <;> fin_cases b <;> dsimp [vec] at h0 h1 <;> first | rfl | linarith

lemma vec_ne_zero : ∀ a : Fin 4, vec a ≠ 0 := by
  intro a h
  fin_cases a
  · have h0 := congrFun h 0; simp [vec] at h0
  · have h1 := congrFun h 1; simp [vec] at h1
  · have h0 := congrFun h 0; simp [vec] at h0
  · have h0 := congrFun h 0; simp [vec] at h0

lemma vec_span_top : Submodule.span ℝ (Set.range vec) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have h0 : vec 0 ∈ Submodule.span ℝ (Set.range vec) := Submodule.subset_span ⟨0, rfl⟩
  have h1 : vec 1 ∈ Submodule.span ℝ (Set.range vec) := Submodule.subset_span ⟨1, rfl⟩
  have hx : x = x 0 • vec 0 + x 1 • vec 1 := by
    funext i
    fin_cases i <;> simp [vec]
  rw [hx]
  exact Submodule.add_mem _ (Submodule.smul_mem _ (x 0) h0) (Submodule.smul_mem _ (x 1) h1)

lemma vec_not_pairwise_orth : ¬ Pairwise (fun a b : Fin 4 => vec a ⬝ᵥ vec b = 0) := by
  intro h
  have h02 : vec 0 ⬝ᵥ vec 2 = 0 := h (by decide : (0 : Fin 4) ≠ 2)
  have hval : vec 0 ⬝ᵥ vec 2 = 1 := by
    simp [vec, dotProduct, Fin.sum_univ_two]
  linarith

lemma step_initial : step vec (initial 2) = initial 2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [step, initial, vec, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two,
      Matrix.one_apply, Matrix.smul_apply]; try norm_num)

lemma step_iterate (k : ℕ) : (step vec)^[k] (initial 2) = initial 2 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, step_initial]

/-- Main proof of `OMA.S_mo_231738.main`. -/
theorem main_proof : type_of% @OMA.S_mo_231738.main := by
  intro hall
  obtain ⟨L, -, hLidem, -, hLtend⟩ :=
    hall 2 4 (by decide) (by decide) vec vec_injective vec_ne_zero vec_span_top
      vec_not_pairwise_orth
  have hconst : Tendsto (fun k : ℕ => (step vec)^[k] (initial 2)) atTop (𝓝 (initial 2)) := by
    have heq : (fun k : ℕ => (step vec)^[k] (initial 2)) = fun _ => initial 2 :=
      funext step_iterate
    rw [heq]
    exact tendsto_const_nhds
  have hLeq : L = initial 2 := tendsto_nhds_unique hLtend hconst
  rw [hLeq] at hLidem
  have h00 := congrFun (congrFun hLidem 0) 0
  simp [initial, Matrix.mul_apply, Matrix.one_apply, Matrix.smul_apply] at h00

end MO231738

theorem OMA.solution : type_of% @OMA.S_mo_231738.main :=
  MO231738.main_proof
