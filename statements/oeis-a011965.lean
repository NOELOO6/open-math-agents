import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Combinatorics.Enumerative.Bell
import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.Tactic

/-!
# Kurkov's two binary recurrences for Bell differences and a factorial logarithm
Source: https://oeis.org/A011965 and https://oeis.org/A141154
Credit: @NOELOO6

The low part is 2 raised to the 2-adic valuation. For n>0, removing
its lowest binary one and everything to the right gives A025480(n−1).
The statement includes the original equations for that companion and
for b. The logarithmic coefficient uses the formal logarithm of the
factorial series in the definition of A141154.
-/
namespace OMA.S_oeis_a011965
open Finset PowerSeries
open scoped PowerSeries
def low (n : ℕ) := 2^(padicValNat 2 n)
def tail (n : ℕ) := n/(2*low n)
def ruler (n : ℕ) := tail (n+1)

def b (m : ℕ) : ℕ :=
  if m≤1 then 1 else
    let n := m/2
    if m%2=1 then b n+b (tail n)
    else b (n-low n)+b (m-low n)+b (tail n)
termination_by m
decreasing_by
  all_goals have hlo : 0<low (m/2) := by unfold low; positivity
  all_goals have ht : tail (m/2)≤m/2 := Nat.div_le_self _ _
  all_goals omega


noncomputable def F : ℚ⟦X⟧ := PowerSeries.mk fun n => match n with
  | 0 => 1
  | j+1 => (j.factorial:ℚ)

theorem main : (∀ n, ruler (2*n)=n ∧ ruler (2*n+1)=ruler n) ∧
    b 0=1 ∧ b 1=1 ∧
    (∀ n, 0<n → b (2*n+1)=b n+b (ruler (n-1)) ∧
      b (2*n)=b (n-low n)+b (2*n-low n)+b (ruler (n-1))) ∧
    (∀ n, (∑ k∈range (2^n),(b k:ℤ))=((n+2).bell:ℤ)-2*(n+1).bell+n.bell) ∧
    (∀ n : ℕ, (n+1:ℚ)*coeff (n+1) (logOf F)=(b ((4^n-1)/3):ℚ)) := by
  sorry

end OMA.S_oeis_a011965
