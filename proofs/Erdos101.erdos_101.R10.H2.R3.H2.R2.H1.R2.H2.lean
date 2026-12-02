import OMAReductions.R_Erdos101_erdos_101_R10_H2_R3_H2_R2_H1_R2
import Mathlib

/-!
# Proof of `Erdos101.erdos_101.R10.H2.R3.H2.R2.H1.R2.H2`

Two distinct projected points on `S^2 \ {(0, 0, 1)}` uniquely determine a
signed unit normal and offset.
-/

-- Credit: @NOELOO6

namespace OMA_Proof_Erdos101_R10_R2_H2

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

private lemma inc_div {n u : Fin 3 → ℝ} (hu : u 2 < 1)
    (hinc : n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0) :
    n 0 * sx u + n 1 * sy u + n 2 = 0 := by
  have ha : (0 : ℝ) < 1 - u 2 := sub_pos.mpr hu
  dsimp only [sx, sy]
  have := congrArg (fun z => z / (1 - u 2)) hinc
  field_simp [ha.ne'] at this ⊢
  linarith

private theorem main_proved :
    OMA.R_Erdos101_erdos_101_R10_H2_R3_H2_R2_H1_R2.H2 := by
  intro U C hU hC inc n hn m hm u hu v hv huv hnu hnv hmu hmv
  have hnu' := inc_div (hU u hu).2 hnu
  have hnv' := inc_div (hU v hv).2 hnv
  have hmu' := inc_div (hU u hu).2 hmu
  have hmv' := inc_div (hU v hv).2 hmv
  set dx : ℝ := sx u - sx v
  set dy : ℝ := sy u - sy v
  have hnd : n 0 * dx + n 1 * dy = 0 := by dsimp only [dx, dy]; linarith
  have hmd : m 0 * dx + m 1 * dy = 0 := by dsimp only [dx, dy]; linarith
  have hd_ne : dx ≠ 0 ∨ dy ≠ 0 := by
    by_contra hboth
    push_neg at hboth
    exact huv (stereo_inj (hU u hu) (hU v hv) (sub_eq_zero.mp hboth.1) (sub_eq_zero.mp hboth.2))
  have hdet : n 0 * m 1 - n 1 * m 0 = 0 := by
    have h1 : (n 0 * m 1 - n 1 * m 0) * dx = 0 := by
      have : (n 0 * m 1 - n 1 * m 0) * dx =
          m 1 * (n 0 * dx + n 1 * dy) - n 1 * (m 0 * dx + m 1 * dy) := by ring
      rw [this, hnd, hmd]; ring
    have h2 : (n 0 * m 1 - n 1 * m 0) * dy = 0 := by
      have : (n 0 * m 1 - n 1 * m 0) * dy =
          n 0 * (m 0 * dx + m 1 * dy) - m 0 * (n 0 * dx + n 1 * dy) := by ring
      rw [this, hnd, hmd]; ring
    rcases hd_ne with hdx | hdy
    · exact (mul_eq_zero.mp h1).resolve_right hdx
    · exact (mul_eq_zero.mp h2).resolve_right hdy
  have hdot_sq : (n 0 * m 0 + n 1 * m 1) ^ 2 = 1 := by
    have hlag : (n 0 * m 0 + n 1 * m 1) ^ 2 + (n 0 * m 1 - n 1 * m 0) ^ 2 =
        (n 0 ^ 2 + n 1 ^ 2) * (m 0 ^ 2 + m 1 ^ 2) := by ring
    rw [hdet, (hC n hn).1, (hC m hm).1] at hlag
    linarith
  have hdot_cases : n 0 * m 0 + n 1 * m 1 = 1 ∨ n 0 * m 0 + n 1 * m 1 = -1 := by
    have : (n 0 * m 0 + n 1 * m 1 - 1) * (n 0 * m 0 + n 1 * m 1 + 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h2
    · left; linarith
    · right; linarith
  have h01 : n 0 = m 0 ∧ n 1 = m 1 := by
    rcases hdot_cases with hpos | hneg
    · have hsum : (n 0 - m 0) ^ 2 + (n 1 - m 1) ^ 2 = 0 := by
        linear_combination (hC n hn).1 + (hC m hm).1 - 2 * hpos
      have h0sq : (n 0 - m 0) ^ 2 = 0 := by
        linarith [sq_nonneg (n 0 - m 0), sq_nonneg (n 1 - m 1)]
      have h1sq : (n 1 - m 1) ^ 2 = 0 := by
        linarith [sq_nonneg (n 0 - m 0), sq_nonneg (n 1 - m 1)]
      exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp h0sq), sub_eq_zero.mp (sq_eq_zero_iff.mp h1sq)⟩
    · exfalso
      have hsum : (n 0 + m 0) ^ 2 + (n 1 + m 1) ^ 2 = 0 := by
        linear_combination (hC n hn).1 + (hC m hm).1 + 2 * hneg
      have h0sq : (n 0 + m 0) ^ 2 = 0 := by
        linarith [sq_nonneg (n 0 + m 0), sq_nonneg (n 1 + m 1)]
      have h1sq : (n 1 + m 1) ^ 2 = 0 := by
        linarith [sq_nonneg (n 0 + m 0), sq_nonneg (n 1 + m 1)]
      have hn0 : n 0 = -m 0 := eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp h0sq)
      have hn1 : n 1 = -m 1 := eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp h1sq)
      rcases (hC n hn).2 with hn0p | ⟨hn0z, hn1p⟩ <;>
      rcases (hC m hm).2 with hm0p | ⟨hm0z, hm1p⟩ <;> linarith
  have h2 : n 2 = m 2 := by
    rw [h01.1, h01.2] at hnu'
    linarith
  funext i
  fin_cases i
  · exact h01.1
  · exact h01.2
  · exact h2

end OMA_Proof_Erdos101_R10_R2_H2

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R10_H2_R3_H2_R2_H1_R2.H2 :=
  OMA_Proof_Erdos101_R10_R2_H2.main_proved
