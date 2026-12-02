import OMAReductions.R_Erdos101_erdos_101_R6_H2_R5_H2_R2
import Mathlib

/-!
# Proof of `Erdos101.erdos_101.R6.H2.R5.H2.R2.H1`

Cauchy-Schwarz focal-neighborhood extraction in a dense bipartite graph
`E ⊆ AL ×ˢ AR`: double-counting two-paths through `AR` yields a left vertex
`a0 ∈ AL` whose neighborhood `N0 ⊆ AR` has size at least `2 * δ * n` and
receives at least `4 * δ^2 * n * |AL|` edges of `E`.
-/

-- Credit: @NOELOO6

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R6_H2_R5_H2_R2.H1 := by
  classical
  intro δ hδ n hn AL AR E hEsub hAR_le hAL_ge hdegL
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hAL_pos : (0 : ℝ) < (AL.card : ℝ) := lt_of_lt_of_le (by positivity) hAL_ge
  have hAL_ne : AL.Nonempty := Finset.card_pos.mp (by exact_mod_cast hAL_pos)
  let Nof : EuclideanSpace ℝ (Fin 2) → Finset (EuclideanSpace ℝ (Fin 2)) :=
    fun a => AR.filter (fun b => (a, b) ∈ E)
  have hN_card : ∀ a ∈ AL, (Nof a).card = (E.filter (fun e => e.1 = a)).card := by
    intro a _
    have himg : (Nof a).image (fun b => (a, b)) = E.filter (fun e => e.1 = a) := by
      ext ⟨x, y⟩
      simp only [Nof, Finset.mem_image, Finset.mem_filter, Prod.mk.injEq]
      constructor
      · rintro ⟨b, ⟨_, hab⟩, rfl, rfl⟩
        exact ⟨hab, rfl⟩
      · rintro ⟨hxy, rfl⟩
        exact ⟨y, ⟨(Finset.mem_product.mp (hEsub hxy)).2, hxy⟩, rfl, rfl⟩
    have hinj : Function.Injective (fun b : EuclideanSpace ℝ (Fin 2) => (a, b)) :=
      fun _ _ h => congrArg Prod.snd h
    rw [← himg, Finset.card_image_of_injective _ hinj]
  let degR : EuclideanSpace ℝ (Fin 2) → ℕ := fun b => (E.filter (fun e => e.2 = b)).card
  have hdegR_eq : ∀ b ∈ AR, degR b = (AL.filter (fun a => (a, b) ∈ E)).card := by
    intro b _
    have himg : (AL.filter (fun a => (a, b) ∈ E)).image (fun a => (a, b)) =
        E.filter (fun e => e.2 = b) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_image, Finset.mem_filter, Prod.mk.injEq]
      constructor
      · rintro ⟨a, ⟨_, hab⟩, rfl, rfl⟩
        exact ⟨hab, rfl⟩
      · rintro ⟨hxy, rfl⟩
        exact ⟨x, ⟨(Finset.mem_product.mp (hEsub hxy)).1, hxy⟩, rfl, rfl⟩
    have hinj : Function.Injective (fun a : EuclideanSpace ℝ (Fin 2) => (a, b)) :=
      fun _ _ h => congrArg Prod.fst h
    dsimp only [degR]
    rw [← himg, Finset.card_image_of_injective _ hinj]
  have hrec_eq : ∀ a ∈ AL, (E.filter (fun e => e.2 ∈ Nof a)).card = ∑ b ∈ Nof a, degR b := by
    intro a _
    have hdisj : Set.PairwiseDisjoint (Nof a : Set (EuclideanSpace ℝ (Fin 2)))
        (fun b => E.filter (fun e => e.2 = b)) := by
      intro b₁ _ b₂ _ hne
      refine Finset.disjoint_left.mpr fun e h1 h2 => ?_
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hunion : (Nof a).biUnion (fun b => E.filter (fun e => e.2 = b)) =
        E.filter (fun e => e.2 ∈ Nof a) := by
      ext e
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun ⟨b, hb, he, h2⟩ => ⟨he, h2 ▸ hb⟩, fun ⟨he, h2⟩ => ⟨e.2, h2, he, rfl⟩⟩
    exact (congrArg Finset.card hunion.symm).trans (Finset.card_biUnion hdisj)
  have hsum_rec : ∑ a ∈ AL, (E.filter (fun e => e.2 ∈ Nof a)).card = ∑ b ∈ AR, (degR b) ^ 2 := by
    rw [Finset.sum_congr rfl hrec_eq]
    have h1 : ∀ a ∈ AL, ∑ b ∈ Nof a, degR b = ∑ b ∈ AR, if (a, b) ∈ E then degR b else 0 := by
      intro a _
      dsimp only [Nof]
      rw [Finset.sum_filter]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, ← hdegR_eq b hb, sq]
  have hsum_degR : ∑ b ∈ AR, degR b = E.card := by
    have hdisj : Set.PairwiseDisjoint (AR : Set (EuclideanSpace ℝ (Fin 2)))
        (fun b => E.filter (fun e => e.2 = b)) := by
      intro b₁ _ b₂ _ hne
      refine Finset.disjoint_left.mpr fun e h1 h2 => ?_
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hunion : AR.biUnion (fun b => E.filter (fun e => e.2 = b)) = E := by
      ext e
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun ⟨_, _, he, _⟩ => he,
        fun he => ⟨e.2, (Finset.mem_product.mp (hEsub he)).2, he, rfl⟩⟩
    exact (Finset.card_biUnion hdisj).symm.trans (congrArg Finset.card hunion)
  have hsum_degL : ∑ a ∈ AL, (E.filter (fun e => e.1 = a)).card = E.card := by
    have hdisj : Set.PairwiseDisjoint (AL : Set (EuclideanSpace ℝ (Fin 2)))
        (fun a => E.filter (fun e => e.1 = a)) := by
      intro a₁ _ a₂ _ hne
      refine Finset.disjoint_left.mpr fun e h1 h2 => ?_
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hunion : AL.biUnion (fun a => E.filter (fun e => e.1 = a)) = E := by
      ext e
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun ⟨_, _, he, _⟩ => he,
        fun he => ⟨e.1, (Finset.mem_product.mp (hEsub he)).1, he, rfl⟩⟩
    exact (Finset.card_biUnion hdisj).symm.trans (congrArg Finset.card hunion)
  have hE_ge : 2 * δ * (n : ℝ) * (AL.card : ℝ) ≤ (E.card : ℝ) := by
    have hsum := Finset.sum_le_sum hdegL
    rw [Finset.sum_const, nsmul_eq_mul, ← Nat.cast_sum, hsum_degL] at hsum
    linarith
  have hcs : (∑ b ∈ AR, (degR b : ℝ)) ^ 2 ≤ (AR.card : ℝ) * ∑ b ∈ AR, (degR b : ℝ) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hsum_degRR : ∑ b ∈ AR, (degR b : ℝ) = (E.card : ℝ) := by exact_mod_cast hsum_degR
  have hsum_recR : ∑ a ∈ AL, ((E.filter (fun e => e.2 ∈ Nof a)).card : ℝ) =
      ∑ b ∈ AR, (degR b : ℝ) ^ 2 := by exact_mod_cast hsum_rec
  have hAR_leR : (AR.card : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hAR_le
  have hsum_sq_ge : 4 * δ ^ 2 * (n : ℝ) * (AL.card : ℝ) ^ 2 ≤
      ∑ a ∈ AL, ((E.filter (fun e => e.2 ∈ Nof a)).card : ℝ) := by
    have hsq : (2 * δ * (n : ℝ) * (AL.card : ℝ)) ^ 2 ≤ (E.card : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hE_ge 2
    have hmul : (AR.card : ℝ) * ∑ b ∈ AR, (degR b : ℝ) ^ 2 ≤
        (n : ℝ) * ∑ b ∈ AR, (degR b : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hAR_leR (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [hsum_degRR] at hcs
    rw [hsum_recR]
    nlinarith
  obtain ⟨a0, ha0, hmax⟩ :=
    Finset.exists_max_image AL (fun a => (E.filter (fun e => e.2 ∈ Nof a)).card) hAL_ne
  refine ⟨a0, ha0, ?_, ?_⟩
  · have := hN_card a0 ha0
    have hdeg := hdegL a0 ha0
    exact_mod_cast (by
      have hc : ((Nof a0).card : ℝ) = ((E.filter (fun e => e.1 = a0)).card : ℝ) := by
        exact_mod_cast this
      linarith : 2 * δ * (n : ℝ) ≤ ((Nof a0).card : ℝ))
  · have hsum_le :
        ∑ a ∈ AL, ((E.filter (fun e => e.2 ∈ Nof a)).card : ℝ) ≤
          (AL.card : ℝ) * ((E.filter (fun e => e.2 ∈ Nof a0)).card : ℝ) := by
      calc
        ∑ a ∈ AL, ((E.filter (fun e => e.2 ∈ Nof a)).card : ℝ)
            ≤ ∑ _a ∈ AL, ((E.filter (fun e => e.2 ∈ Nof a0)).card : ℝ) :=
              Finset.sum_le_sum fun a ha => Nat.cast_le.mpr (hmax a ha)
        _ = (AL.card : ℝ) * ((E.filter (fun e => e.2 ∈ Nof a0)).card : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul]
    nlinarith
