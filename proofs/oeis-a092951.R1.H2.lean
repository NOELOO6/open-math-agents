import OMAReductions.R_oeis_a092951_R1

theorem OMA.solution : OMA.R_oeis_a092951_R1.H2 := by
  intro s ⟨p, hps, hp⟩ hzero
  have hmem : p ∈ s.filter Nat.Prime := Finset.mem_filter.mpr ⟨hps, hp⟩
  have hle : p ≤ (s.filter Nat.Prime).sup id := Finset.le_sup (f := id) hmem
  have h2 : 2 ≤ p := hp.two_le
  omega
