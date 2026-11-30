import OMAStatements.S_oeis_a163511
import Mathlib

namespace OMA.R_oeis_a163511_R1
open OMA.S_oeis_a163511

/-- Prime exponents for which the listed modular obstructions give no conclusion. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → ¬ (p ∈ ([2, 3, 7, 11, 19, 23, 29, 37, 41, 43, 47, 53, 73, 113, 151, 163, 173, 179, 181] : List ℕ)) →
  ∀ n x : ℕ, 0 < n → 0 < x → a (n^p) ≠ x^p

/-- The prime-exponent cases established by the binary-language and residue certificates. -/
def H2 : Prop := ∀ p : ℕ, (p ∈ ([2, 3, 7, 11, 19, 23, 29, 37, 41, 43, 47, 53, 73, 113, 151, 163, 173, 179, 181] : List ℕ)) →
  ∀ n x : ℕ, 0 < n → 0 < x → a (n^p) ≠ x^p

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a163511.main := by
  intro remaining certified n k x hn hk hx h
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (by omega : k ≠ 1)
  obtain ⟨s,hs⟩ := hd
  have decomp (v : ℕ) : (v^s)^p = v^k := by rw [← pow_mul, Nat.mul_comm s p, ← hs]
  have conflict : a ((n^s)^p) = (x^s)^p := by rw [decomp n, decomp x]; exact h
  by_cases listed : (p ∈ ([2, 3, 7, 11, 19, 23, 29, 37, 41, 43, 47, 53, 73, 113, 151, 163, 173, 179, 181] : List ℕ))
  · exact certified p listed (n^s) (x^s) (by positivity) (by positivity) conflict
  · exact remaining p hp listed (n^s) (x^s) (by positivity) (by positivity) conflict

end OMA.R_oeis_a163511_R1
