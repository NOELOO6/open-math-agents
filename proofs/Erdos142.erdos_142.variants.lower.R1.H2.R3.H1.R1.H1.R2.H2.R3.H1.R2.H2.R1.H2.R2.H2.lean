import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2_H2_R1_H2_R2

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2_H2_R1_H2_R2.H2 := by
  intro N A hN6 hA
  refine ⟨fun r hr => by omega, ?_⟩
  set q := N / 3
  have hsub :
      A ⊆ (Finset.range 3).biUnion
            (fun r => ((Finset.range q).filter (fun i => r + i * 3 ∈ A)).image (fun i => r + i * 3)) ∪
          Finset.Ico (3 * q) N := by
    intro x hx
    have hxN : x < N := Finset.mem_range.mp (hA hx)
    by_cases hlt : x < 3 * q
    · apply Finset.mem_union_left
      refine Finset.mem_biUnion.mpr ⟨x % 3, Finset.mem_range.mpr (by omega), ?_⟩
      refine Finset.mem_image.mpr ⟨x / 3, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, ?_⟩
      · have hdecomp : x % 3 + x / 3 * 3 = x := by omega
        simpa [hdecomp] using hx
      · omega
    · apply Finset.mem_union_right
      exact Finset.mem_Ico.mpr ⟨by omega, hxN⟩
  have hcard := Finset.card_le_card hsub
  have hunion := Finset.card_union_le
    ((Finset.range 3).biUnion
      (fun r => ((Finset.range q).filter (fun i => r + i * 3 ∈ A)).image (fun i => r + i * 3)))
    (Finset.Ico (3 * q) N)
  have hbi :
      ((Finset.range 3).biUnion
        (fun r => ((Finset.range q).filter (fun i => r + i * 3 ∈ A)).image (fun i => r + i * 3))).card ≤
      ∑ r ∈ Finset.range 3, ((Finset.range q).filter (fun i => r + i * 3 ∈ A)).card := by
    calc
      ((Finset.range 3).biUnion
        (fun r => ((Finset.range q).filter (fun i => r + i * 3 ∈ A)).image (fun i => r + i * 3))).card ≤
          ∑ r ∈ Finset.range 3,
            (((Finset.range q).filter (fun i => r + i * 3 ∈ A)).image (fun i => r + i * 3)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ r ∈ Finset.range 3, ((Finset.range q).filter (fun i => r + i * 3 ∈ A)).card :=
        Finset.sum_le_sum (fun r _ => Finset.card_image_le)
  have hrem : (Finset.Ico (3 * q) N).card ≤ 2 := by
    rw [Nat.card_Ico]
    omega
  omega
