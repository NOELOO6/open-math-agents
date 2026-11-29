import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Square roots whose convergent denominators start with Fibonacci numbers
Source: https://oeis.org/A309666 (Dresden, 2019; conjectures by Barker)
Related period formula: https://oeis.org/A071296
Credit: @NOELOO6

The continued fraction of a nonsquare begins with integer part floor(sqrt m).
For its fractional part x the next digit is floor(1/x); the next fractional
part is the fractional part of 1/x. The convergent denominators begin at
1 and satisfy the usual two-step continuant recurrence. For n positive,
the sequence takes the least nonsquare radicand with the requested n
denominators, as in the source program. Index zero has coefficient zero.
The theorem states an explicit minimum and both of Barker's predictions,
with the generating function written after clearing its unit denominator.
-/

namespace OMA.S_oeis_a309666
open PowerSeries
open scoped PowerSeries

noncomputable def digit (x : ℝ) : ℤ := ⌊x⁻¹⌋
noncomputable def shift (x : ℝ) : ℝ := Int.fract x⁻¹
noncomputable def digitAt (x : ℝ) (k : ℕ) : ℤ := digit (shift^[k] x)

noncomputable def den (x : ℝ) : ℕ → ℤ
  | 0 => 1
  | 1 => digitAt x 0
  | k+2 => digitAt x (k+1)*den x (k+1)+den x k

def hasDenominators (n : ℕ) (x : ℝ) := ∀ i < n,den x i=(Nat.fib (i+1):ℤ)

noncomputable def fracRoot (m : ℕ) : ℝ := Real.sqrt m-(m.sqrt:ℝ)

def selected (p q : ℕ) : ℕ × ℕ := if q%2=1 then (p,q) else (q,p+q)
def radicand (u v : ℕ) := ((v+1)/2)^2+u+1
def candidate (k : ℕ) := let z:=selected (Nat.fib k) (Nat.fib (k+1)); radicand z.1 z.2
def eligible (n m : ℕ) := ¬IsSquare m ∧ hasDenominators n (fracRoot m)
noncomputable def sequence (n : ℕ) := if n=0 then 0 else sInf {m : ℕ | eligible n m}

theorem main : (∀ k : ℕ, sequence (k+1)=candidate k) ∧
    (∀ n : ℕ, 16 < n → (sequence n:ℤ)=(sequence (n-1):ℤ)+21*sequence (n-3)-21*sequence (n-4)-50*sequence (n-6)+50*sequence (n-7)-86*sequence (n-9)+86*sequence (n-10)-13*sequence (n-12)+13*sequence (n-13)+sequence (n-15)-sequence (n-16)) ∧
    (1-X)*(1+X)*(1-3*X+X^2)*(1-X+X^2)*(1-X-X^2)*(1+X+2*X^2-X^3+X^4)*(1+3*X+8*X^2+3*X^3+X^4)*PowerSeries.mk (fun n => (sequence n:ℤ))=
    (X*(2+X+4*X^2-42*X^3-15*X^4-39*X^5+100*X^6+X^7-61*X^8+172*X^9+31*X^10-17*X^11+26*X^12-2*X^13+X^14-2*X^15) : ℤ⟦X⟧) := by
  sorry

end OMA.S_oeis_a309666
