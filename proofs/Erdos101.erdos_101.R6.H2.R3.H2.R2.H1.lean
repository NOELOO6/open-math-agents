import OMAReductions.R_Erdos101_erdos_101_R6_H2_R3_H2_R2
import Mathlib

/-!
# Proof of `Erdos101.erdos_101.R6.H2.R3.H2.R2.H1`

Greedy `1/5`-matching extraction for finite families `B` with two maps `f1, f2`
whose fibers have cardinality at most `3`.
-/

-- Credit: @NOELOO6

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R6_H2_R3_H2_R2.H1 := by
  classical
  intro B
  induction hcard : B.card using Nat.strong_induction_on generalizing B with
  | h n ih =>
    intro f1 f2 hf1 hf2
    by_cases hne : B.Nonempty
    · obtain ⟨b, hb⟩ := hne
      let K1 : Finset (EuclideanSpace ℝ (Fin 2)) := B.filter (fun x => f1 x = f1 b)
      let K2 : Finset (EuclideanSpace ℝ (Fin 2)) := B.filter (fun x => f2 x = f2 b)
      let K : Finset (EuclideanSpace ℝ (Fin 2)) := K1 ∪ K2
      have hbK1 : b ∈ K1 := Finset.mem_filter.mpr ⟨hb, rfl⟩
      have hbK2 : b ∈ K2 := Finset.mem_filter.mpr ⟨hb, rfl⟩
      have hbInter : b ∈ K1 ∩ K2 := Finset.mem_inter.mpr ⟨hbK1, hbK2⟩
      have hInter_pos : 1 ≤ (K1 ∩ K2).card := Finset.card_pos.mpr ⟨b, hbInter⟩
      have hK_card : K.card ≤ 5 := by
        have hu := Finset.card_union_add_card_inter K1 K2
        have h1 : K1.card ≤ 3 := hf1 (f1 b)
        have h2 : K2.card ≤ 3 := hf2 (f2 b)
        dsimp only [K]
        omega
      have hK_sub : K ⊆ B := by
        intro x hx
        rcases Finset.mem_union.mp hx with h1 | h2
        · exact (Finset.mem_filter.mp h1).1
        · exact (Finset.mem_filter.mp h2).1
      let B' : Finset (EuclideanSpace ℝ (Fin 2)) := B \ K
      have hbK : b ∈ K := Finset.mem_union_left K2 hbK1
      have hB'_add : B'.card + K.card = B.card := Finset.card_sdiff_add_card_eq_card hK_sub
      have hK_pos : 0 < K.card := Finset.card_pos.mpr ⟨b, hbK⟩
      have hB'_lt : B'.card < n := by omega
      have hf1' : ∀ q, (B'.filter (fun x => f1 x = q)).card ≤ 3 := fun q =>
        le_trans (Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)) (hf1 q)
      have hf2' : ∀ q, (B'.filter (fun x => f2 x = q)).card ≤ 3 := fun q =>
        le_trans (Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)) (hf2 q)
      obtain ⟨M', hM'_sub, hM'_card, hinj1', hinj2'⟩ := ih B'.card hB'_lt B' rfl f1 f2 hf1' hf2'
      have hb_not_M' : b ∉ M' := fun h => (Finset.mem_sdiff.mp (hM'_sub h)).2 hbK
      refine ⟨insert b M', ?_, ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hb
        · exact (Finset.mem_sdiff.mp (hM'_sub hx')).1
      · rw [Finset.card_insert_of_notMem hb_not_M']
        omega
      · intro x hx y hy heq
        have hx' : x = b ∨ x ∈ M' := Finset.mem_insert.mp hx
        have hy' : y = b ∨ y ∈ M' := Finset.mem_insert.mp hy
        rcases hx' with rfl | hxM <;> rcases hy' with rfl | hyM
        · rfl
        · exfalso
          have hyS := Finset.mem_sdiff.mp (hM'_sub hyM)
          exact hyS.2 (Finset.mem_union_left K2 (Finset.mem_filter.mpr ⟨hyS.1, heq.symm⟩))
        · exfalso
          have hxS := Finset.mem_sdiff.mp (hM'_sub hxM)
          exact hxS.2 (Finset.mem_union_left K2 (Finset.mem_filter.mpr ⟨hxS.1, heq⟩))
        · exact hinj1' hxM hyM heq
      · intro x hx y hy heq
        have hx' : x = b ∨ x ∈ M' := Finset.mem_insert.mp hx
        have hy' : y = b ∨ y ∈ M' := Finset.mem_insert.mp hy
        rcases hx' with rfl | hxM <;> rcases hy' with rfl | hyM
        · rfl
        · exfalso
          have hyS := Finset.mem_sdiff.mp (hM'_sub hyM)
          exact hyS.2 (Finset.mem_union_right K1 (Finset.mem_filter.mpr ⟨hyS.1, heq.symm⟩))
        · exfalso
          have hxS := Finset.mem_sdiff.mp (hM'_sub hxM)
          exact hxS.2 (Finset.mem_union_right K1 (Finset.mem_filter.mpr ⟨hxS.1, heq⟩))
        · exact hinj2' hxM hyM heq
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨∅, Finset.Subset.refl _, by simp [← hcard], by simp, by simp⟩
