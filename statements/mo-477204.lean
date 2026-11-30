import Mathlib

namespace OMA.S_mo_477204
open Finset PowerSeries
open scoped PowerSeries.WithPiTopology
noncomputable section

def euler : PowerSeries ℤ := ∏' k : ℕ, (1 - X ^ (k+1))
def numerator (n : ℕ) : ℤ :=
  coeff n (X * (euler^2 * expand 11 (by decide) (euler^2)))

def curve (x y : ℕ) : ℤ := (x:ℤ)^3 - (x:ℤ)^2 - (y:ℤ)^2 - y

def totientInverse (k : ℕ) : ℤ :=
  ∑ d ∈ k.divisors, ArithmeticFunction.moebius d * (d : ℤ)

def originalSum (n : ℕ) : ℚ :=
  ((∑ y ∈ Icc 1 n, ∑ x ∈ Icc 1 n, totientInverse (Int.gcd (curve x y) (n:ℤ)) : ℤ) : ℚ) / n

theorem main : (numerator 361 = -19 ∧ originalSum 361 = 0 ∧
    ¬ ∃ r : ℚ, r * originalSum 361 = numerator 361) ∧
    ∀ a : ℕ, originalSum (19^(a+1)) = 0 := by
  sorry

end
end OMA.S_mo_477204
