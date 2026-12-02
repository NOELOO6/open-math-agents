import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H2_R3_H2_R2_H1_R1
import Mathlib

/-!
# Proof of `Erdos1052.erdos_1052.R4.H1.R1.H2.R3.H2.R2.H1.R1.H1`

Greedy minimum-right-endpoint transversal theorem for finite families of closed
integer intervals.
-/

-- Credit: @NOELOO6

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H2_R3_H2_R2_H1_R1.H1 := by
  classical
  intro F
  induction hcard : F.card using Nat.strong_induction_on generalizing F with
  | h n ih =>
    intro hle
    by_cases hne : F.Nonempty
    · obtain ⟨e0, he0, hmin⟩ := Finset.exists_min_image F Prod.snd hne
      let F' : Finset (ℕ × ℕ) := F.filter (fun e => e0.2 < e.1)
      have hF'_sub : F' ⊆ F := Finset.filter_subset _ _
      have he0_not : e0 ∉ F' := by
        simp only [F', Finset.mem_filter, not_and]
        intro _
        have := hle e0 he0
        omega
      have hF'_lt : F'.card < n := by
        rw [← hcard]
        exact Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨hF'_sub, fun heq => he0_not (heq ▸ he0)⟩)
      obtain ⟨D', hD'_sub, T', hdisj', hcard', hhit'⟩ :=
        ih F'.card hF'_lt F' rfl (fun e he => hle e (hF'_sub he))
      have he0_not_D' : e0 ∉ D' := fun h => he0_not (hD'_sub h)
      refine ⟨insert e0 D', ?_, insert e0.2 T', ?_, ?_, ?_⟩
      · intro e he
        rcases Finset.mem_insert.mp he with rfl | he'
        · exact he0
        · exact hF'_sub (hD'_sub he')
      · intro e he f hf hef
        rcases Finset.mem_insert.mp he with rfl | he' <;>
        rcases Finset.mem_insert.mp hf with rfl | hf'
        · exact absurd rfl hef
        · left; exact (Finset.mem_filter.mp (hD'_sub hf')).2
        · right; exact (Finset.mem_filter.mp (hD'_sub he')).2
        · exact hdisj' e he' f hf' hef
      · rw [Finset.card_insert_of_notMem he0_not_D']
        exact le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right hcard' 1)
      · intro e he
        by_cases hgt : e0.2 < e.1
        · obtain ⟨t, ht, h1, h2⟩ := hhit' e (Finset.mem_filter.mpr ⟨he, hgt⟩)
          exact ⟨t, Finset.mem_insert_of_mem ht, h1, h2⟩
        · exact ⟨e0.2, Finset.mem_insert_self _ _, by omega, hmin e he⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨∅, Finset.Subset.refl _, ∅, by simp, by simp, by simp⟩
