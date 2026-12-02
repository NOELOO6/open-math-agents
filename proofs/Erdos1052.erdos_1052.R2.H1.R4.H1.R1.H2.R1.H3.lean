import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R4_H1_R1_H2_R1

/-!
# Proof of `Erdos1052.erdos_1052.R2.H1.R4.H1.R1.H2.R1.H3`

Given a prime bound `P` and exponent bound function `A : ℕ → ℕ`, any product
`∏ q ∈ E, q ^ f q` over primes `q ≤ P` with `f q ≤ A q` is bounded above by
`∏ q ∈ Finset.Icc 1 P, q ^ A q`.
-/

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H1_R1_H2_R1.H3 := by
  intro P A
  refine ⟨∏ q ∈ Finset.Icc 1 P, q ^ A q, ?_⟩
  intro E f hE
  have hsub : E ⊆ Finset.Icc 1 P := by
    intro q hq
    obtain ⟨hp, hle, _⟩ := hE q hq
    exact Finset.mem_Icc.mpr ⟨hp.one_le, hle⟩
  calc
    ∏ q ∈ E, q ^ f q ≤ ∏ q ∈ E, q ^ A q := by
      refine Finset.prod_le_prod' fun q hq => ?_
      obtain ⟨hp, _, hf⟩ := hE q hq
      exact Nat.pow_le_pow_right hp.pos hf
    _ ≤ ∏ q ∈ Finset.Icc 1 P, q ^ A q := by
      refine Finset.prod_le_prod_of_subset_of_one_le' hsub fun q hq _ => ?_
      have h1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
      exact Nat.one_le_pow _ _ (by omega)
