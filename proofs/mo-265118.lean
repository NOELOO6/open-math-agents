import OMAStatements.S_mo_265118

/-!
# Proof of mo-265118

Characterizes when a standard basis vector `Pi.single i 1 : Fin n → ZMod 2` is a
nonempty coordinatewise product of words in a binary linear code `C`.
-/

open scoped BigOperators

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · left; rfl
  · right; rfl

theorem OMA.solution : type_of% @OMA.S_mo_265118.main := by
  intro n C i
  classical
  constructor
  · rintro ⟨T, hTne, hprod⟩
    have hprod_at : ∀ j : Fin n, (∏ c ∈ T, c.val j) = (Pi.single i (1 : ZMod 2) : Fin n → ZMod 2) j := by
      intro j
      simpa [Finset.prod_apply] using congrFun hprod j
    have hall_one : ∀ c ∈ T, c.val i = 1 := by
      intro c hc
      rcases zmod2_eq_zero_or_one (c.val i) with h0 | h1
      · have hpi := hprod_at i
        rw [Pi.single_eq_same] at hpi
        have hz : (∏ d ∈ T, d.val i) = 0 := Finset.prod_eq_zero hc h0
        rw [hz] at hpi
        exact absurd hpi (by decide)
      · exact h1
    constructor
    · obtain ⟨c, hc⟩ := hTne
      exact ⟨c, hall_one c hc⟩
    · intro j hji
      have hpj := hprod_at j
      rw [Pi.single_eq_of_ne hji] at hpj
      rw [Finset.prod_eq_zero_iff] at hpj
      obtain ⟨c, hcT, hcj⟩ := hpj
      refine ⟨c, ?_⟩
      rw [hall_one c hcT, hcj]
      decide
  · rintro ⟨⟨c₀, hc₀⟩, hsep⟩
    have hex : ∀ j : Fin n, ∃ d : C, d.val i = 1 ∧ (j ≠ i → d.val j = 0) := by
      intro j
      by_cases hji : j = i
      · exact ⟨c₀, hc₀, fun h => absurd hji h⟩
      · obtain ⟨c, hcsep⟩ := hsep j hji
        rcases zmod2_eq_zero_or_one (c.val i) with hci0 | hci1
        · rcases zmod2_eq_zero_or_one (c₀.val j) with hc0j0 | hc0j1
          · exact ⟨c₀, hc₀, fun _ => hc0j0⟩
          · rcases zmod2_eq_zero_or_one (c.val j) with hcj0 | hcj1
            · exact absurd (hci0.trans hcj0.symm) hcsep
            · refine ⟨c₀ + c, ?_, fun _ => ?_⟩
              · show c₀.val i + c.val i = 1
                rw [hc₀, hci0]
                decide
              · show c₀.val j + c.val j = 0
                rw [hc0j1, hcj1]
                decide
        · rcases zmod2_eq_zero_or_one (c.val j) with hcj0 | hcj1
          · exact ⟨c, hci1, fun _ => hcj0⟩
          · exact absurd (hci1.trans hcj1.symm) hcsep
    choose f hf1 hf0 using hex
    let T : Finset C := Finset.univ.image f
    refine ⟨T, ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩, ?_⟩
    funext j
    by_cases hji : j = i
    · subst hji
      rw [Pi.single_eq_same]
      apply Finset.prod_eq_one
      intro c hc
      rcases Finset.mem_image.mp hc with ⟨k, -, rfl⟩
      exact hf1 k
    · rw [Pi.single_eq_of_ne hji]
      exact Finset.prod_eq_zero (Finset.mem_image_of_mem f (Finset.mem_univ j)) (hf0 j hji)
