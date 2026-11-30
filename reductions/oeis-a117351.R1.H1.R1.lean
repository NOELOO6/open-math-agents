import OMAReductions.R_oeis_a117351_R1
import Mathlib
/-!
A counterexample to A117351 would yield a strictly convex sequence of primes
asymptotic to n squared, hence a counterexample to Erdős–Graham problem 455.
The proof constructs that sequence; whether any such sequence exists is open.
The underlying existence argument credits i-kacba's LeftToSolve note 649034.
-/
namespace OMA.R_oeis_a117351_R1_H1_R1
open OMA.S_oeis_a117351

/-- Special case of Erdős 455: no strictly convex sequence of primes is asymptotic to n². -/
def H1 : Prop := ¬(∃ q : ℕ → ℕ, StrictMono q ∧
    (∀ n, (q n).Prime ∧ q (n + 1) - q n < q (n + 2) - q (n + 1)) ∧
    ∀ k : ℕ, ∃ L, ∀ n ≥ L, k * n^2 ≤ (k + 1) * q n ∧ k * q n ≤ (k + 1) * n^2)

/-- An omission in this specific array would produce exactly such a prime sequence. -/
def H2 : Prop := ∀ A : ℕ → ℕ → ℕ,
    (∀ r c, IsLeast {m | Eligible A r c m} (A r c)) →
    (∃ m : ℕ, 0 < m ∧ ∀ r c, A r c ≠ m) →
    ∃ q : ℕ → ℕ, StrictMono q ∧
    (∀ n, (q n).Prime ∧ q (n + 1) - q n < q (n + 2) - q (n + 1)) ∧
    ∀ k : ℕ, ∃ L, ∀ n ≥ L, k * n^2 ≤ (k + 1) * q n ∧ k * q n ≤ (k + 1) * n^2

theorem main : H1 → H2 → OMA.R_oeis_a117351_R1.H1 := by
  intro excludes obstruction A greedy _ m hm _
  by_contra! absent
  exact excludes (obstruction A greedy ⟨m,hm,absent⟩)
end OMA.R_oeis_a117351_R1_H1_R1
