import OMAReductions.R_Erdos101_erdos_101_R10_H2_R1_H3_R1_H3_R2
import Mathlib

/-!
# Proof of `Erdos101.erdos_101.R10.H2.R1.H3.R1.H3.R2.H1`

Iterative minimum-degree core peeling on four-block transversal line families:
pruning any vertex with fewer than `(η / 8) * |P|` incident transversal lines
one at a time removes at most `(η / 8) * |P| * ∑_i |Q i| ≤ (η / 2) * |P|^2`
lines, preserving at least `(η / 2) * |P|^2` transversal lines.
-/

-- Credit: @NOELOO6

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R10_H2_R1_H3_R1_H3_R2.H1 := by
  classical
  intro η hη P Q D hQP _hQord hDcard hDcross
  have hpeel : ∀ (m : ℕ) (Q0 : Fin 4 → Finset (ℝ × ℝ)) (D0 : Finset (ℝ × ℝ)),
      (∑ i : Fin 4, (Q0 i).card) = m →
      (∀ i, Q0 i ⊆ Q i) → D0 ⊆ D →
      (∀ l ∈ D0, ∀ i : Fin 4, ∃ v ∈ Q0 i, v.2 = l.1 * v.1 + l.2) →
      (η / 2) * (P.card : ℝ) ^ 2 + (η / 8) * (P.card : ℝ) * (m : ℝ) ≤ (D0.card : ℝ) →
      ∃ (Q' : Fin 4 → Finset (ℝ × ℝ)) (D' : Finset (ℝ × ℝ)),
        (∀ i, Q' i ⊆ Q i) ∧ D' ⊆ D ∧
        (η / 2) * (P.card : ℝ) ^ 2 ≤ (D'.card : ℝ) ∧
        (∀ l ∈ D', ∀ i : Fin 4, ∃ v ∈ Q' i, v.2 = l.1 * v.1 + l.2) ∧
        (∀ i : Fin 4, ∀ v ∈ Q' i,
          (η / 8) * (P.card : ℝ) ≤ ((D'.filter (fun l => v.2 = l.1 * v.1 + l.2)).card : ℝ)) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro Q0 D0 hm hQ0sub hD0sub hD0cross hinv
      by_cases hgood : ∀ i : Fin 4, ∀ v ∈ Q0 i,
          (η / 8) * (P.card : ℝ) ≤ ((D0.filter (fun l => v.2 = l.1 * v.1 + l.2)).card : ℝ)
      · refine ⟨Q0, D0, hQ0sub, hD0sub, ?_, hD0cross, hgood⟩
        have hnonneg : 0 ≤ (η / 8) * (P.card : ℝ) * (m : ℝ) := by positivity
        linarith
      · push_neg at hgood
        obtain ⟨i0, v0, hv0, hdeg_lt⟩ := hgood
        let Q1 : Fin 4 → Finset (ℝ × ℝ) :=
          fun i => if i = i0 then (Q0 i0).erase v0 else Q0 i
        let D1 : Finset (ℝ × ℝ) :=
          D0.filter (fun l => ∀ i : Fin 4, ∃ v ∈ Q1 i, v.2 = l.1 * v.1 + l.2)
        have hQ1_sub_Q0 : ∀ i, Q1 i ⊆ Q0 i := by
          intro i
          dsimp only [Q1]
          split_ifs with hi
          · subst hi; exact Finset.erase_subset v0 (Q0 i)
          · exact Finset.Subset.refl _
        have hsum_Q1 : (∑ i : Fin 4, (Q1 i).card) + 1 = m := by
          rw [← hm]
          have h0 : ∑ i : Fin 4, (Q0 i).card =
              (Q0 i0).card + ∑ i ∈ Finset.univ.erase i0, (Q0 i).card :=
            (Finset.add_sum_erase Finset.univ (fun i => (Q0 i).card) (Finset.mem_univ i0)).symm
          have h1 : ∑ i : Fin 4, (Q1 i).card =
              (Q1 i0).card + ∑ i ∈ Finset.univ.erase i0, (Q1 i).card :=
            (Finset.add_sum_erase Finset.univ (fun i => (Q1 i).card) (Finset.mem_univ i0)).symm
          have hrest : ∑ i ∈ Finset.univ.erase i0, (Q1 i).card =
              ∑ i ∈ Finset.univ.erase i0, (Q0 i).card := by
            refine Finset.sum_congr rfl fun i hi => ?_
            have hne : i ≠ i0 := (Finset.mem_erase.mp hi).1
            simp [Q1, hne]
          have herase : (Q1 i0).card + 1 = (Q0 i0).card := by
            simp only [Q1, ↓reduceIte]
            exact Finset.card_erase_add_one hv0
          rw [h0, h1, hrest]
          omega
        have hloss_sub : D0 \ D1 ⊆ D0.filter (fun l => v0.2 = l.1 * v0.1 + l.2) := by
          intro l hl
          obtain ⟨hlD0, hlnotD1⟩ := Finset.mem_sdiff.mp hl
          refine Finset.mem_filter.mpr ⟨hlD0, ?_⟩
          have hnotall : ¬ ∀ i : Fin 4, ∃ v ∈ Q1 i, v.2 = l.1 * v.1 + l.2 :=
            fun hall => hlnotD1 (Finset.mem_filter.mpr ⟨hlD0, hall⟩)
          push_neg at hnotall
          obtain ⟨i, hi_none⟩ := hnotall
          obtain ⟨v, hvQ0, hvl⟩ := hD0cross l hlD0 i
          by_cases hii0 : i = i0
          · subst hii0
            by_cases hvv0 : v = v0
            · rwa [← hvv0]
            · exfalso
              have hvQ1 : v ∈ Q1 i := by
                simp only [Q1, ↓reduceIte]
                exact Finset.mem_erase.mpr ⟨hvv0, hvQ0⟩
              exact hi_none v hvQ1 hvl
          · exfalso
            have hvQ1 : v ∈ Q1 i := by simp [Q1, hii0, hvQ0]
            exact hi_none v hvQ1 hvl
        have hD1_sub_D0 : D1 ⊆ D0 := Finset.filter_subset _ _
        have hD0_le : D0.card ≤ D1.card + (D0.filter (fun l => v0.2 = l.1 * v0.1 + l.2)).card := by
          have hadd := Finset.card_sdiff_add_card_eq_card hD1_sub_D0
          have hle := Finset.card_le_card hloss_sub
          omega
        have hD0_leR : (D0.card : ℝ) ≤
            (D1.card : ℝ) + ((D0.filter (fun l => v0.2 = l.1 * v0.1 + l.2)).card : ℝ) := by
          exact_mod_cast hD0_le
        have hm1_cast : ((∑ i : Fin 4, (Q1 i).card : ℕ) : ℝ) + 1 = (m : ℝ) := by
          exact_mod_cast hsum_Q1
        have hinv1 : (η / 2) * (P.card : ℝ) ^ 2 +
            (η / 8) * (P.card : ℝ) * ((∑ i : Fin 4, (Q1 i).card : ℕ) : ℝ) ≤ (D1.card : ℝ) := by
          nlinarith
        exact ih (∑ i : Fin 4, (Q1 i).card) (by omega) Q1 D1 rfl
          (fun i => (hQ1_sub_Q0 i).trans (hQ0sub i))
          (hD1_sub_D0.trans hD0sub)
          (fun l hl => (Finset.mem_filter.mp hl).2)
          hinv1
  have hsum_le : ∑ i : Fin 4, (Q i).card ≤ 4 * P.card := by
    calc
      ∑ i : Fin 4, (Q i).card ≤ ∑ _i : Fin 4, P.card :=
        Finset.sum_le_sum fun i _ => Finset.card_le_card (hQP i)
      _ = 4 * P.card := by simp
  have hsum_leR : ((∑ i : Fin 4, (Q i).card : ℕ) : ℝ) ≤ 4 * (P.card : ℝ) := by
    exact_mod_cast hsum_le
  have hinit : (η / 2) * (P.card : ℝ) ^ 2 +
      (η / 8) * (P.card : ℝ) * ((∑ i : Fin 4, (Q i).card : ℕ) : ℝ) ≤ (D.card : ℝ) := by
    have hmul : (η / 8) * (P.card : ℝ) * ((∑ i : Fin 4, (Q i).card : ℕ) : ℝ) ≤
        (η / 8) * (P.card : ℝ) * (4 * (P.card : ℝ)) :=
      mul_le_mul_of_nonneg_left hsum_leR (by positivity)
    nlinarith
  exact hpeel (∑ i : Fin 4, (Q i).card) Q D rfl (fun _ => Finset.Subset.refl _)
    (Finset.Subset.refl _) hDcross hinit
