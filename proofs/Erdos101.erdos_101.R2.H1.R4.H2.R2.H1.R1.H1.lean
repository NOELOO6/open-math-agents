import OMAReductions.R_Erdos101_erdos_101_R2_H1_R4_H2_R2_H1_R1

/-!
# Proof of `Erdos101.erdos_101.R2.H1.R4.H2.R2.H1.R1.H1`: Cauchy–Schwarz fibre-collision inequality

We prove `OMA.R_Erdos101_erdos_101_R2_H1_R4_H2_R2_H1_R1.H1`: for any finite set `T' : Finset α`
and map `f : α → β`,
`(|T'| : ℝ) ^ 2 ≤ (|T'.image f| : ℝ) * (|{(e₁, e₂) ∈ T'.offDiag | f e₁ = f e₂}| + |T'|)`.

## Proof outline
1. Partition `T'` into fibres `fib y = T'.filter (fun e => f e = y)` for `y ∈ S := T'.image f`,
   giving `|T'| = ∑ y ∈ S, |fib y|`.
2. Count all fibre-colliding ordered pairs `P = (T' ×ˢ T').filter (fun p => f p.1 = f p.2)` in two
   ways:
   - Splitting into off-diagonal and diagonal pairs gives
     `|P| = |(T'.offDiag.filter (fun p => f p.1 = f p.2))| + |T'|`.
   - Partitioning by common image `y ∈ S` gives `|P| = ∑ y ∈ S, |fib y| ^ 2`.
3. Expanding `0 ≤ ∑ y ∈ S, ∑ z ∈ S, (|fib y| - |fib z|) ^ 2` over `ℝ` yields the Cauchy–Schwarz
   inequality `(∑ y ∈ S, |fib y|) ^ 2 ≤ |S| * ∑ y ∈ S, |fib y| ^ 2`, completing the proof.
-/

namespace Erdos101FibreCauchySchwarz

open Finset
open scoped BigOperators

/-- Main proof of `OMA.R_Erdos101_erdos_101_R2_H1_R4_H2_R2_H1_R1.H1`. -/
theorem main_proof : OMA.R_Erdos101_erdos_101_R2_H1_R4_H2_R2_H1_R1.H1 := by
  intro α β _ _ T' f
  let S : Finset β := T'.image f
  let fib : β → Finset α := fun y => T'.filter (fun e => f e = y)
  have hsum_nat : T'.card = ∑ y ∈ S, (fib y).card :=
    Finset.card_eq_sum_card_fiberwise (fun e he => Finset.mem_image_of_mem f he)
  let P : Finset (α × α) := (T' ×ˢ T').filter (fun p => f p.1 = f p.2)
  let off : Finset (α × α) := T'.offDiag.filter (fun p => f p.1 = f p.2)
  let diagSet : Finset (α × α) := T'.image (fun e => (e, e))
  have hP_union : P = off ∪ diagSet := by
    ext ⟨a, b⟩
    simp only [P, off, diagSet, mem_filter, mem_product, mem_union, mem_offDiag, mem_image,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨ha, hb⟩, hfab⟩
      by_cases hab : a = b
      · exact Or.inr ⟨a, ha, rfl, hab⟩
      · exact Or.inl ⟨⟨ha, hb, hab⟩, hfab⟩
    · rintro (⟨⟨ha, hb, _⟩, hfab⟩ | ⟨e, he, rfl, rfl⟩)
      · exact ⟨⟨ha, hb⟩, hfab⟩
      · exact ⟨⟨he, he⟩, rfl⟩
  have hP_disj : Disjoint off diagSet := by
    refine Finset.disjoint_left.mpr fun p hp_off hp_diag => ?_
    have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp (Finset.mem_filter.mp hp_off).1).2.2
    obtain ⟨e, _, heq⟩ := Finset.mem_image.mp hp_diag
    rw [← heq] at hne
    exact hne rfl
  have hdiag_card : diagSet.card = T'.card :=
    Finset.card_image_of_injective T' (fun _ _ h => (Prod.mk.inj h).1)
  have hP_card_1 : P.card = off.card + T'.card := by
    rw [hP_union, Finset.card_union_of_disjoint hP_disj, hdiag_card]
  have hP_biUnion : P = S.biUnion (fun y => fib y ×ˢ fib y) := by
    ext ⟨a, b⟩
    simp only [P, S, fib, mem_filter, mem_product, mem_biUnion, mem_image]
    constructor
    · rintro ⟨⟨ha, hb⟩, hfab⟩
      exact ⟨f a, ⟨a, ha, rfl⟩, ⟨ha, rfl⟩, ⟨hb, hfab.symm⟩⟩
    · rintro ⟨y, _, ⟨ha, hfa⟩, ⟨hb, hfb⟩⟩
      exact ⟨⟨ha, hb⟩, hfa.trans hfb.symm⟩
  have hfib_disj : (S : Set β).PairwiseDisjoint (fun y => fib y ×ˢ fib y) := by
    intro y₁ _ y₂ _ hne
    refine Finset.disjoint_left.mpr fun p hp₁ hp₂ => ?_
    have h1 : f p.1 = y₁ := (Finset.mem_filter.mp (Finset.mem_product.mp hp₁).1).2
    have h2 : f p.1 = y₂ := (Finset.mem_filter.mp (Finset.mem_product.mp hp₂).1).2
    exact hne (h1.symm.trans h2)
  have hP_card_2 : P.card = ∑ y ∈ S, (fib y).card ^ 2 := by
    rw [hP_biUnion, Finset.card_biUnion hfib_disj]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.card_product, sq]
  have hsq_nat : ∑ y ∈ S, (fib y).card ^ 2 = off.card + T'.card := hP_card_2.symm.trans hP_card_1
  let g : β → ℝ := fun y => ((fib y).card : ℝ)
  have hsum_r : (T'.card : ℝ) = ∑ y ∈ S, g y := by
    dsimp only [g]
    exact_mod_cast hsum_nat
  have hsq_r : ∑ y ∈ S, g y ^ 2 = (off.card : ℝ) + (T'.card : ℝ) := by
    dsimp only [g]
    exact_mod_cast hsq_nat
  have hcs_nonneg : (0 : ℝ) ≤ ∑ y ∈ S, ∑ z ∈ S, (g y - g z) ^ 2 :=
    Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun z _ => sq_nonneg _
  have hcs_expand :
      ∑ y ∈ S, ∑ z ∈ S, (g y - g z) ^ 2 =
        2 * (S.card : ℝ) * (∑ y ∈ S, g y ^ 2) - 2 * (∑ y ∈ S, g y) ^ 2 := by
    have hinner : ∀ y ∈ S,
        ∑ z ∈ S, (g y - g z) ^ 2 =
          (S.card : ℝ) * g y ^ 2 - 2 * g y * (∑ z ∈ S, g z) + ∑ z ∈ S, g z ^ 2 := by
      intro y _
      calc
        ∑ z ∈ S, (g y - g z) ^ 2 = ∑ z ∈ S, (g y ^ 2 - 2 * g y * g z + g z ^ 2) :=
          Finset.sum_congr rfl fun z _ => by ring
        _ = (∑ _z ∈ S, g y ^ 2) - (∑ z ∈ S, 2 * g y * g z) + ∑ z ∈ S, g z ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = (S.card : ℝ) * g y ^ 2 - 2 * g y * (∑ z ∈ S, g z) + ∑ z ∈ S, g z ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    calc
      ∑ y ∈ S, ∑ z ∈ S, (g y - g z) ^ 2 =
          ∑ y ∈ S, ((S.card : ℝ) * g y ^ 2 - 2 * g y * (∑ z ∈ S, g z) + ∑ z ∈ S, g z ^ 2) :=
        Finset.sum_congr rfl hinner
      _ = (∑ y ∈ S, (S.card : ℝ) * g y ^ 2) -
            (∑ y ∈ S, 2 * g y * (∑ z ∈ S, g z)) +
            (∑ _y ∈ S, ∑ z ∈ S, g z ^ 2) := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = (S.card : ℝ) * (∑ y ∈ S, g y ^ 2) -
            (2 * (∑ y ∈ S, g y)) * (∑ z ∈ S, g z) +
            (S.card : ℝ) * (∑ z ∈ S, g z ^ 2) := by
        rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      _ = 2 * (S.card : ℝ) * (∑ y ∈ S, g y ^ 2) - 2 * (∑ y ∈ S, g y) ^ 2 := by ring
  change (T'.card : ℝ) ^ 2 ≤ (S.card : ℝ) * ((off.card : ℝ) + (T'.card : ℝ))
  rw [← hsq_r, hsum_r]
  linarith

end Erdos101FibreCauchySchwarz

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R4_H2_R2_H1_R1.H1 :=
  Erdos101FibreCauchySchwarz.main_proof
