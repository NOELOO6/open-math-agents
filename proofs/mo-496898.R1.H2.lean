import OMAReductions.R_mo_496898_R1

/-! The factorial residues modulo p lie in zero together with the residues of 2!, ..., (p-1)!. Their number is at most p-1. -/

theorem OMA.solution : OMA.R_mo_496898_R1.H2 := by
  intro p hp
  let f (n : ℕ) := (n+2).factorial % p
  let S := (Finset.range (p-2)).image f
  have hS : S.card ≤ p-2 := Finset.card_image_le.trans_eq (Finset.card_range _)
  have hR : (insert 0 S).card < (Finset.range p).card := by
    rw [Finset.card_range]
    have h := Finset.card_insert_le 0 S
    have two := hp.two_le
    omega
  obtain ⟨c,hc,miss⟩ := Finset.exists_mem_notMem_of_card_lt_card hR
  refine ⟨⟨c, Finset.mem_range.mp hc⟩, ?_⟩
  intro n eq
  apply miss
  change f n = c at eq
  rw [←eq]
  by_cases hn : n < p-2
  · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨n,Finset.mem_range.mpr hn,rfl⟩)
  · have div : p ∣ (n+2).factorial := Nat.dvd_factorial hp.pos (by omega)
    have z : f n = 0 := Nat.mod_eq_zero_of_dvd div
    rw [z]
    exact Finset.mem_insert_self _ _
