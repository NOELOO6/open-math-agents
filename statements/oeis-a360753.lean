import Mathlib

/-!
# The two matrix products and the column generating function in A360753
Source: https://oeis.org/A360753 (Werner Schulte). All three formulas were previously
proved by Sela Fried: https://oeis.org/A360657/a360657.pdf .
Deleting the distinguished zeroth row and column gives the two positive-index blocks.
Their row and column indices are each decreased by one. The blocks for A354794 and
A360657 are specified by their independent finite-difference sums. Inverses are
defined by forward substitution. Columns use exponential generating functions.
-/

namespace OMA.S_oeis_a360753

open Polynomial Finset

noncomputable def product (A B : ℕ → ℕ → ℚ) (n k : ℕ) :=
  ∑ j ∈ range (n+1),A n j * B j k

def laguerre (n k : ℕ) : ℚ := if n=k then 1 else if n=k+1 then -(n:ℚ) else 0

def cayley (n k : ℕ) : ℚ := if n=k then 1 else
  -(n.choose k:ℚ)*((n:ℚ)-k-1)^(n-k-1)

abbrev Series := PowerSeries ℚ

noncomputable def column (A : ℕ → ℕ → ℚ) (k : ℕ) : Series :=
  PowerSeries.mk (fun n => A n k/n.factorial)

noncomputable def raw (a : ℚ) (n k : ℕ) : ℚ :=
  (∑ j∈range (k+1),(-1:ℚ)^j*(k.choose j:ℚ)*((n:ℚ)+a-j)^n)/(k.factorial:ℚ)

def invTable (A : ℕ → ℕ → ℚ) (n k : ℕ) : ℚ :=
  (if n=k then 1 else 0) - ∑ j∈range n,
    if hj : j<n then A n j*invTable A j k else 0
termination_by n

theorem main :
    (∀ n k, product (raw 0) (invTable (raw 1)) n k = cayley n k) ∧
    (∀ n k, product (invTable (raw 1)) (raw 0) n k = laguerre n k) ∧
    (∀ k, column (invTable (raw 1)) k = (1-PowerSeries.X)*column (invTable (raw 0)) k) := by
  sorry

end OMA.S_oeis_a360753
