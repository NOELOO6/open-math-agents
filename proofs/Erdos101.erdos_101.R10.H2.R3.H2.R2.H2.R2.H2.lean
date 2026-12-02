import OMAReductions.R_Erdos101_erdos_101_R10_H2_R3_H2_R2_H2_R2
import Mathlib

/-!
# Proof of `Erdos101.erdos_101.R10.H2.R3.H2.R2.H2.R2.H2`

Bipartite four-cycle supersaturation (with repeated vertices allowed) via two
applications of Cauchy-Schwarz, giving `δ^4 * |U|^4` four-tuples.
-/

-- Credit: @NOELOO6

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R10_H2_R3_H2_R2_H2_R2.H2 := by
  classical
  intro δ hδ
  refine ⟨δ ^ 4, pow_pos hδ 4, ?_⟩
  intro U E hEU hE
  by_cases hU0 : U.card = 0
  · simp [hU0]
  have hN_pos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hU0)
  let deg : (Fin 3 → ℝ) → ℕ := fun y => (U.filter (fun x => (x, y) ∈ E)).card
  let codeg : (Fin 3 → ℝ) × (Fin 3 → ℝ) → ℕ :=
    fun p => (U.filter (fun y => (p.1, y) ∈ E ∧ (p.2, y) ∈ E)).card
  have hsum_deg : ∑ y ∈ U, deg y = E.card := by
    have h1 : ∑ y ∈ U, deg y = ∑ y ∈ U, ∑ x ∈ U, if (x, y) ∈ E then 1 else 0 :=
      Finset.sum_congr rfl fun y _ => Finset.card_filter _ _
    rw [h1, Finset.sum_comm, ← Finset.sum_product']
    rw [← Finset.card_filter]
    congr 1
    ext p
    simp only [Finset.mem_filter, and_iff_right_iff_imp]
    exact fun hp => hEU hp
  have hsum_codeg : ∑ p ∈ U ×ˢ U, codeg p = ∑ y ∈ U, (deg y) ^ 2 := by
    have h1 : ∑ p ∈ U ×ˢ U, codeg p =
        ∑ x₁ ∈ U, ∑ x₂ ∈ U, ∑ y ∈ U, if (x₁, y) ∈ E ∧ (x₂, y) ∈ E then 1 else 0 := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => ?_
      exact Finset.card_filter _ _
    rw [h1]
    have hswap1 :
        (∑ x₁ ∈ U, ∑ x₂ ∈ U, ∑ y ∈ U, if (x₁, y) ∈ E ∧ (x₂, y) ∈ E then 1 else 0) =
        ∑ y ∈ U, ∑ x₁ ∈ U, ∑ x₂ ∈ U, if (x₁, y) ∈ E ∧ (x₂, y) ∈ E then 1 else 0 := by
      calc
        ∑ x₁ ∈ U, ∑ x₂ ∈ U, ∑ y ∈ U, (if (x₁, y) ∈ E ∧ (x₂, y) ∈ E then 1 else 0)
            = ∑ x₁ ∈ U, ∑ y ∈ U, ∑ x₂ ∈ U, (if (x₁, y) ∈ E ∧ (x₂, y) ∈ E then 1 else 0) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ y ∈ U, ∑ x₁ ∈ U, ∑ x₂ ∈ U, (if (x₁, y) ∈ E ∧ (x₂, y) ∈ E then 1 else 0) :=
              Finset.sum_comm
    rw [hswap1]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hprod :
        (∑ x₁ ∈ U, ∑ x₂ ∈ U, if (x₁, y) ∈ E ∧ (x₂, y) ∈ E then 1 else 0) =
        (∑ x₁ ∈ U, if (x₁, y) ∈ E then 1 else 0) * (∑ x₂ ∈ U, if (x₂, y) ∈ E then 1 else 0) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x₂ _ => ?_
      by_cases h1 : (x₁, y) ∈ E <;> by_cases h2 : (x₂, y) ∈ E <;> simp [h1, h2]
    rw [hprod, ← Finset.card_filter, sq]
  have hcount :
      (((U ×ˢ U) ×ˢ (U ×ˢ U)).filter (fun q =>
        (q.1.1, q.2.1) ∈ E ∧ (q.1.1, q.2.2) ∈ E ∧
        (q.1.2, q.2.1) ∈ E ∧ (q.1.2, q.2.2) ∈ E)).card =
      ∑ p ∈ U ×ˢ U, (codeg p) ^ 2 := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_product]
    have hprod :
        (∑ y₁ ∈ U, ∑ y₂ ∈ U,
          if (p.1, y₁) ∈ E ∧ (p.1, y₂) ∈ E ∧ (p.2, y₁) ∈ E ∧ (p.2, y₂) ∈ E then 1 else 0) =
        (∑ y₁ ∈ U, if (p.1, y₁) ∈ E ∧ (p.2, y₁) ∈ E then 1 else 0) *
        (∑ y₂ ∈ U, if (p.1, y₂) ∈ E ∧ (p.2, y₂) ∈ E then 1 else 0) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y₂ _ => ?_
      by_cases h1 : (p.1, y₁) ∈ E <;> by_cases h2 : (p.1, y₂) ∈ E <;>
      by_cases h3 : (p.2, y₁) ∈ E <;> by_cases h4 : (p.2, y₂) ∈ E <;>
      simp [h1, h2, h3, h4]
    rw [hprod, ← Finset.card_filter, sq]
  rw [hcount]
  have hcs1 : (∑ y ∈ U, (deg y : ℝ)) ^ 2 ≤ (U.card : ℝ) * ∑ y ∈ U, (deg y : ℝ) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hsum_degR : ∑ y ∈ U, (deg y : ℝ) = (E.card : ℝ) := by exact_mod_cast hsum_deg
  have hsum_sq_ge : δ ^ 2 * (U.card : ℝ) ^ 3 ≤ ∑ y ∈ U, (deg y : ℝ) ^ 2 := by
    have hsq : (δ * (U.card : ℝ) ^ 2) ^ 2 ≤ (∑ y ∈ U, (deg y : ℝ)) ^ 2 := by
      rw [hsum_degR]
      exact pow_le_pow_left₀ (by positivity) hE 2
    nlinarith
  have hcs2 :
      (∑ p ∈ U ×ˢ U, (codeg p : ℝ)) ^ 2 ≤
        ((U ×ˢ U).card : ℝ) * ∑ p ∈ U ×ˢ U, (codeg p : ℝ) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hsum_codegR : ∑ p ∈ U ×ˢ U, (codeg p : ℝ) = ∑ y ∈ U, (deg y : ℝ) ^ 2 := by
    exact_mod_cast hsum_codeg
  have hcard_prod : ((U ×ˢ U).card : ℝ) = (U.card : ℝ) ^ 2 := by
    rw [Finset.card_product, Nat.cast_mul, sq]
  rw [hsum_codegR, hcard_prod] at hcs2
  have hsq2 : (δ ^ 2 * (U.card : ℝ) ^ 3) ^ 2 ≤ (∑ y ∈ U, (deg y : ℝ) ^ 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hsum_sq_ge 2
  have hfinal : δ ^ 4 * (U.card : ℝ) ^ 4 ≤ ∑ p ∈ U ×ˢ U, (codeg p : ℝ) ^ 2 := by
    have hN2_pos : (0 : ℝ) < (U.card : ℝ) ^ 2 := sq_pos_of_pos hN_pos
    nlinarith
  exact_mod_cast hfinal
