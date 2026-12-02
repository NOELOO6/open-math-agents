import OMAReductions.R_Erdos101_erdos_101_R10_H2_R3_H2_R2_H2_R2
import Mathlib

/-!
# Proof of `Erdos101.erdos_101.R10.H2.R3.H2.R2.H2.R2.H1`

Each four-point line separated by three strict cuts has a unique pair of
outer-strip endpoints, and distinct projected points determine at most one
normalized line, yielding at least `D.card` distinct endpoint pairs.
-/

-- Credit: @NOELOO6

namespace OMA_Proof_Erdos101_R10_R2_H2_R2_H1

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

private lemma line_unique {n m u v : Fin 3 → ℝ}
    (hu : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 ∧ u 2 < 1)
    (hv : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 ∧ v 2 < 1)
    (hn : n 0 ^ 2 + n 1 ^ 2 = 1 ∧ (0 < n 0 ∨ (n 0 = 0 ∧ 0 < n 1)))
    (hm : m 0 ^ 2 + m 1 ^ 2 = 1 ∧ (0 < m 0 ∨ (m 0 = 0 ∧ 0 < m 1)))
    (huv : u ≠ v)
    (hnu : n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)
    (hnv : n 0 * v 0 + n 1 * v 1 + n 2 * (1 - v 2) = 0)
    (hmu : m 0 * u 0 + m 1 * u 1 + m 2 * (1 - u 2) = 0)
    (hmv : m 0 * v 0 + m 1 * v 1 + m 2 * (1 - v 2) = 0) : n = m := by
  have hnu' := inc_div hu.2 hnu
  have hnv' := inc_div hv.2 hnv
  have hmu' := inc_div hu.2 hmu
  have hmv' := inc_div hv.2 hmv
  set dx : ℝ := sx u - sx v
  set dy : ℝ := sy u - sy v
  have hnd : n 0 * dx + n 1 * dy = 0 := by dsimp only [dx, dy]; linarith
  have hmd : m 0 * dx + m 1 * dy = 0 := by dsimp only [dx, dy]; linarith
  have hd_ne : dx ≠ 0 ∨ dy ≠ 0 := by
    by_contra hboth
    push Not at hboth
    exact huv (stereo_inj hu hv (sub_eq_zero.mp hboth.1) (sub_eq_zero.mp hboth.2))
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
    rw [hdet, hn.1, hm.1] at hlag
    linarith
  have hdot_cases : n 0 * m 0 + n 1 * m 1 = 1 ∨ n 0 * m 0 + n 1 * m 1 = -1 := by
    have : (n 0 * m 0 + n 1 * m 1 - 1) * (n 0 * m 0 + n 1 * m 1 + 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h2
    · left; linarith
    · right; linarith
  have h01 : n 0 = m 0 ∧ n 1 = m 1 := by
    rcases hdot_cases with hpos | hneg
    · have hsum : (n 0 - m 0) ^ 2 + (n 1 - m 1) ^ 2 = 0 := by
        linear_combination hn.1 + hm.1 - 2 * hpos
      have h0sq : (n 0 - m 0) ^ 2 = 0 := by
        linarith [sq_nonneg (n 0 - m 0), sq_nonneg (n 1 - m 1)]
      have h1sq : (n 1 - m 1) ^ 2 = 0 := by
        linarith [sq_nonneg (n 0 - m 0), sq_nonneg (n 1 - m 1)]
      exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp h0sq), sub_eq_zero.mp (sq_eq_zero_iff.mp h1sq)⟩
    · exfalso
      have hsum : (n 0 + m 0) ^ 2 + (n 1 + m 1) ^ 2 = 0 := by
        linear_combination hn.1 + hm.1 + 2 * hneg
      have h0sq : (n 0 + m 0) ^ 2 = 0 := by
        linarith [sq_nonneg (n 0 + m 0), sq_nonneg (n 1 + m 1)]
      have h1sq : (n 1 + m 1) ^ 2 = 0 := by
        linarith [sq_nonneg (n 0 + m 0), sq_nonneg (n 1 + m 1)]
      have hn0 : n 0 = -m 0 := eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp h0sq)
      have hn1 : n 1 = -m 1 := eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp h1sq)
      rcases hn.2 with hn0p | ⟨hn0z, hn1p⟩ <;>
      rcases hm.2 with hm0p | ⟨hm0z, hm1p⟩ <;> linarith
  have h2 : n 2 = m 2 := by
    rw [h01.1, h01.2] at hnu'
    linarith
  funext i
  fin_cases i
  · exact h01.1
  · exact h01.2
  · exact h2

private theorem main_proved :
    OMA.R_Erdos101_erdos_101_R10_H2_R3_H2_R2_H2_R2.H1 := by
  classical
  intro U D hU _hcap hD t cut hmono hcut
  let height : (Fin 3 → ℝ) → ℝ := fun u => (u 0 + t * u 1) / (1 - u 2)
  have hex : ∀ n : Fin 3 → ℝ, n ∈ D →
      ∃ e : (Fin 3 → ℝ) × (Fin 3 → ℝ),
        e.1 ∈ U ∧ e.2 ∈ U ∧ height e.1 < cut 0 ∧ cut 2 ≤ height e.2 ∧
        n 0 * e.1 0 + n 1 * e.1 1 + n 2 * (1 - e.1 2) = 0 ∧
        n 0 * e.2 0 + n 1 * e.2 1 + n 2 * (1 - e.2 2) = 0 := by
    intro n hn
    have hlow_card : (U.filter (fun u =>
        n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0 ∧ height u < cut 0)).card = 1 :=
      hcut n hn 0
    obtain ⟨u₁, hu₁⟩ := Finset.card_pos.mp (by omega : 0 < (U.filter (fun u =>
        n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0 ∧ height u < cut 0)).card)
    obtain ⟨hu₁U, hnu₁, hhu₁⟩ := Finset.mem_filter.mp hu₁
    let S4 := U.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)
    let S3 := U.filter (fun u =>
        n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0 ∧ height u < cut 2)
    have hS3_sub : S3 ⊆ S4 := fun u hu =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2.1⟩
    have hS4_card : S4.card = 4 := (hD n hn).2
    have hS3_card : S3.card = 3 := hcut n hn 2
    have hdiff_pos : 0 < (S4 \ S3).card := by
      have := Finset.card_sdiff_add_card_eq_card hS3_sub
      omega
    obtain ⟨u₂, hu₂⟩ := Finset.card_pos.mp hdiff_pos
    obtain ⟨hu₂4, hu₂3⟩ := Finset.mem_sdiff.mp hu₂
    obtain ⟨hu₂U, hnu₂⟩ := Finset.mem_filter.mp hu₂4
    have hhu₂ : cut 2 ≤ height u₂ := by
      by_contra hlt
      push Not at hlt
      exact hu₂3 (Finset.mem_filter.mpr ⟨hu₂U, hnu₂, hlt⟩)
    exact ⟨(u₁, u₂), hu₁U, hu₂U, hhu₁, hhu₂, hnu₁, hnu₂⟩
  let f : (Fin 3 → ℝ) → (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
    fun n => if h : n ∈ D then Classical.choose (hex n h) else (0, 0)
  have hf_spec : ∀ n (hn : n ∈ D),
      (f n).1 ∈ U ∧ (f n).2 ∈ U ∧ height (f n).1 < cut 0 ∧ cut 2 ≤ height (f n).2 ∧
      n 0 * (f n).1 0 + n 1 * (f n).1 1 + n 2 * (1 - (f n).1 2) = 0 ∧
      n 0 * (f n).2 0 + n 1 * (f n).2 1 + n 2 * (1 - (f n).2 2) = 0 := by
    intro n hn
    simp only [f, dif_pos hn]
    exact Classical.choose_spec (hex n hn)
  have hf_inj : Set.InjOn f ↑D := by
    intro n hn m hm heq
    have hn' : n ∈ D := hn
    have hm' : m ∈ D := hm
    have hsn := hf_spec n hn'
    have hsm := hf_spec m hm'
    rw [heq] at hsn
    have hcut02 : cut 0 < cut 2 := hmono (by decide : (0 : Fin 3) < 2)
    have hne : (f m).1 ≠ (f m).2 := by
      intro hsame
      rw [hsame] at hsm
      linarith
    exact line_unique (hU _ hsm.1) (hU _ hsm.2.1) (hD n hn').1 (hD m hm').1 hne
      hsn.2.2.2.2.1 hsn.2.2.2.2.2 hsm.2.2.2.2.1 hsm.2.2.2.2.2
  refine ⟨D.image f, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp he
    have hsn := hf_spec n hn
    exact Finset.mem_product.mpr ⟨hsn.1, hsn.2.1⟩
  · rw [Finset.card_image_of_injOn hf_inj]
  · intro e he
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp he
    have hsn := hf_spec n hn
    exact ⟨n, hn, hsn.2.2.1, hsn.2.2.2.1, hsn.2.2.2.2.1, hsn.2.2.2.2.2⟩

end OMA_Proof_Erdos101_R10_R2_H2_R2_H1

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R10_H2_R3_H2_R2_H2_R2.H1 :=
  OMA_Proof_Erdos101_R10_R2_H2_R2_H1.main_proved
