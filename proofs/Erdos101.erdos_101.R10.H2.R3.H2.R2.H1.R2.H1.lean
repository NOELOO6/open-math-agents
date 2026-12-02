import OMAReductions.R_Erdos101_erdos_101_R10_H2_R3_H2_R2_H1_R2
import Mathlib

/-!
# Proof of `Erdos101.erdos_101.R10.H2.R3.H2.R2.H1.R2.H1`

A generic direction `t : ℝ` separates any finite stereographic image from the
punctured unit sphere `S^2 \ {(0, 0, 1)}`.
-/

-- Credit: @NOELOO6

namespace OMA_Proof_Erdos101_R10_R2_H1

private noncomputable def sx (u : Fin 3 → ℝ) : ℝ := u 0 / (1 - u 2)
private noncomputable def sy (u : Fin 3 → ℝ) : ℝ := u 1 / (1 - u 2)

private lemma stereo_inj {u v : Fin 3 → ℝ}
    (hu : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 ∧ u 2 < 1)
    (hv : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 ∧ v 2 < 1)
    (hx : sx u = sx v) (hy : sy u = sy v) : u = v := by
  have ha : (0 : ℝ) < 1 - u 2 := sub_pos.mpr hu.2
  have hb : (0 : ℝ) < 1 - v 2 := sub_pos.mpr hv.2
  have hsu : sx u ^ 2 + sy u ^ 2 = 2 / (1 - u 2) - 1 := by
    dsimp only [sx, sy]
    field_simp [ha.ne']
    nlinarith [hu.1]
  have hsv : sx v ^ 2 + sy v ^ 2 = 2 / (1 - v 2) - 1 := by
    dsimp only [sx, sy]
    field_simp [hb.ne']
    nlinarith [hv.1]
  have hdiv : 2 / (1 - u 2) = 2 / (1 - v 2) := by
    rw [hx, hy] at hsu
    linarith
  have h2 : u 2 = v 2 := by
    have hmul : 2 * (1 - v 2) = 2 * (1 - u 2) := by
      have := congrArg (fun z => z * ((1 - u 2) * (1 - v 2))) hdiv
      field_simp [ha.ne', hb.ne'] at this
      linarith
    linarith
  have h0 : u 0 = v 0 := by
    dsimp only [sx] at hx
    rw [h2] at hx
    exact (div_left_inj' hb.ne').mp hx
  have h1 : u 1 = v 1 := by
    dsimp only [sy] at hy
    rw [h2] at hy
    exact (div_left_inj' hb.ne').mp hy
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private theorem main_proved :
    OMA.R_Erdos101_erdos_101_R10_H2_R3_H2_R2_H1_R2.H1 := by
  classical
  intro U hU
  let bad : Finset ℝ :=
    (U ×ˢ U).image (fun p => -(sx p.1 - sx p.2) / (sy p.1 - sy p.2))
  have ⟨t, ht⟩ : ∃ t : ℝ, t ∉ bad := by
    by_cases hne : bad.Nonempty
    · refine ⟨bad.max' hne + 1, fun hmem => ?_⟩
      linarith [Finset.le_max' bad _ hmem]
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact ⟨0, by simp [hne]⟩
  refine ⟨t, ?_⟩
  intro u hu v hv heq
  have hu' : u ∈ U := hu
  have hv' : v ∈ U := hv
  have hrew_u : (u 0 + t * u 1) / (1 - u 2) = sx u + t * sy u := by
    dsimp only [sx, sy]
    rw [add_div, mul_div_assoc]
  have hrew_v : (v 0 + t * v 1) / (1 - v 2) = sx v + t * sy v := by
    dsimp only [sx, sy]
    rw [add_div, mul_div_assoc]
  dsimp only at heq
  rw [hrew_u, hrew_v] at heq
  by_cases hsy : sy u = sy v
  · have hsx : sx u = sx v := by rw [hsy] at heq; linarith
    exact stereo_inj (hU u hu') (hU v hv') hsx hsy
  · exfalso
    have hne_y : sy u - sy v ≠ 0 := sub_ne_zero.mpr hsy
    have ht_eq : -(sx u - sx v) / (sy u - sy v) = t := by
      rw [div_eq_iff hne_y]
      linarith
    exact ht (Finset.mem_image.mpr ⟨(u, v), Finset.mem_product.mpr ⟨hu', hv'⟩, ht_eq⟩)

end OMA_Proof_Erdos101_R10_R2_H1

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R10_H2_R3_H2_R2_H1_R2.H1 :=
  OMA_Proof_Erdos101_R10_R2_H1.main_proved
