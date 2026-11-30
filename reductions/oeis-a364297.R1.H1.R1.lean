import OMAReductions.R_oeis_a364297_R1

namespace OMA.R_oeis_a364297_R1_H1_R1
open OMA.S_oeis_a364297

/-- The remaining odd composite inputs with at least two distinct prime factors. -/
def H1 : Prop := ∀ n : ℕ, Odd n → ¬ n.Prime →
  (¬ ∃ p e : ℕ, p.Prime ∧ Odd p ∧ 2 ≤ e ∧ n = p^e) →
  (¬ ∃ x e : ℕ, 0 < x ∧ e ∈ ([2, 3, 7, 11, 19, 23, 29, 37, 41, 43, 47, 53, 73, 113, 151, 163, 173, 179, 181] : List ℕ) ∧ n = x^e) →
  a n ≠ b n

/-- The normalized equality fails at perfect powers for all nineteen exponents. -/
def H2 : Prop := ∀ x e : ℕ, 0 < x → e ∈ ([2, 3, 7, 11, 19, 23, 29, 37, 41, 43, 47, 53, 73, 113, 151, 163, 173, 179, 181] : List ℕ) → a (x^e) ≠ b (x^e)

theorem main : H1 → H2 → OMA.R_oeis_a364297_R1.H1 := by
  intro residual powers n odd composite mixed
  by_cases power : ∃ x e : ℕ, 0 < x ∧ e ∈ ([2, 3, 7, 11, 19, 23, 29, 37, 41, 43, 47, 53, 73, 113, 151, 163, 173, 179, 181] : List ℕ) ∧ n = x^e
  · obtain ⟨x, e, hx, he, rfl⟩ := power
    exact powers x e hx he
  · exact residual n odd composite mixed power

end OMA.R_oeis_a364297_R1_H1_R1
