import OMAReductions.R_oeis_a163511_R2

namespace OMA.R_oeis_a163511_R2_H1_R2
open OMA.S_oeis_a163511

/-- The unresolved part after the palindrome case at exponent five. -/
def H1 : Prop := ∀ p u j y : ℕ, p.Prime → 5 ≤ p → 3 ≤ u → Odd u →
    (∀ s w : ℕ, 2 ≤ s → u+1 ≠ 2^s*(2^(p-1)*w+1)) →
    (∀ s : ℕ, 2 ≤ s → u ≠ 2^s+1) →
    (∀ s v : ℕ, 1 ≤ s → Odd v → u = 2^s*v+1 → p ∣ s-1) →
    (p ≠ 5 ∨ (Nat.digits 2 u).reverse ≠ Nat.digits 2 u) →
    a ((2^j*u)^p) ≠ y^p

/-- All positive palindromic bases and their dyadic multiples at exponent five. -/
def H2 : Prop := ∀ x j y : ℕ, 0 < x → (Nat.digits 2 x).reverse = Nat.digits 2 x →
    a ((2^j*x)^5) ≠ y^5

theorem main : H1 → H2 → OMA.R_oeis_a163511_R2.H1 := by
  classical
  intro remaining palindromes p u j y hp h5 hu ho hm hf hg
  by_cases h : p = 5 ∧ (Nat.digits 2 u).reverse = Nat.digits 2 u
  · obtain ⟨rfl, hrev⟩ := h
    exact palindromes u j y (by omega) hrev
  · apply remaining p u j y hp h5 hu ho hm hf hg
    by_cases ep : p = 5
    · exact Or.inr (fun e => h ⟨ep, e⟩)
    · exact Or.inl ep
end OMA.R_oeis_a163511_R2_H1_R2
