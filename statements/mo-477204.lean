import Mathlib

/-! Divisor and point-count formulas for the exact Möbius-weighted double sum in MathOverflow 477204. -/
namespace OMA.S_mo_477204
open Finset
noncomputable section

def curve (x y : ℕ) : ℤ := (x:ℤ)^3 - (x:ℤ)^2 - (y:ℤ)^2 - y

def totientInverse (k : ℕ) : ℤ :=
  ∑ d ∈ k.divisors, ArithmeticFunction.moebius d * (d : ℤ)

def originalSum (n : ℕ) : ℚ :=
  ((∑ y ∈ Icc 1 n, ∑ x ∈ Icc 1 n, totientInverse (Int.gcd (curve x y) (n:ℤ)) : ℤ) : ℚ) / n

def hit (d x y : ℕ) : ℤ := if (d:ℤ) ∣ curve (1+x) (1+y) then 1 else 0

def affineCount (d : ℕ) : ℤ := ∑ y ∈ range d, ∑ x ∈ range d, hit d x y

def integralValue (n : ℕ) : ℤ :=
  ∑ d ∈ n.divisors, ArithmeticFunction.moebius d * ((n/d:ℕ):ℤ) * affineCount d

def majorant (n : ℕ) : ℕ := ∑ d ∈ n.divisors, n*d

def repairedDen (A : ℕ → ℤ) (n : ℕ) : ℕ :=
  if originalSum n = 0 then 1 else ((A n:ℚ) / originalSum n).den

theorem main :
    (∀ n : ℕ, n ≠ 0 → originalSum n = (integralValue n : ℚ)) ∧
    (∀ p : ℕ, Nat.Prime p → ∀ a : ℕ, originalSum (p^(a+1)) =
      (p:ℚ)^a * (p-(affineCount p:ℚ))) ∧
    (∀ p : ℕ, Nat.Prime p → ∀ a : ℕ, |originalSum (p^(a+1))| ≤ (p:ℚ)^(a+1)) ∧
    (∀ A : ℕ → ℤ, ∀ n : ℕ, n ≠ 0 → repairedDen A n ≤ majorant n) ∧
    (∀ A : ℕ → ℤ, ∀ s : ℂ, 3 < s.re → LSeriesSummable (fun n : ℕ => (repairedDen A n : ℂ)) s) := by
  sorry

end
end OMA.S_mo_477204
