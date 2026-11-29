import Mathlib

/-!
# Spanning trees in the multigraph cube of a cycle (OEIS A331905)
Source: https://oeis.org/A331905. Prior proof: https://oeis.org/A331905/a331905_1.pdf .
A005822 is specified by its independent rational generating function.
Each nonroot vertex chooses one of six labelled edge ends, including coincident
neighbors when the modulus is small. An assignment is a rooted spanning tree
exactly when iteration of the parent map from every vertex reaches root zero.
The root has a single dummy choice. Forgetting the orientation toward this
fixed root gives the ordinary undirected spanning tree.
-/
namespace OMA.S_oeis_a331905
open Finset PowerSeries

abbrev Series := PowerSeries ℤ
noncomputable def den : Series := X^8-4*X^6-X^4-4*X^2+1
noncomputable def num : Series := X*(1-X^2)*(X^4+X^3-X^2+X+1)

variable {V : Type*}
open Function in
def Reaches (r : V) (p : V → V) (i : V) : Prop := ∃ n : ℕ,p^[n] i=r

section
variable {N : ℕ} [NeZero N]
def allowed (i : ZMod N) : Finset (Fin 6) := if i=0 then {0} else univ

def offset (d : Fin 6) : ZMod N := ![1,-1,2,-2,3,-3] d
def parent (d : ZMod N → Fin 6) (i : ZMod N) := i+offset (d i)

open Classical in
noncomputable def trees (N : ℕ) [NeZero N] : ℕ :=
  ((Fintype.piFinset (allowed (N:=N))).filter fun d => ∀ i,Reaches 0 (parent d) i).card
end

theorem main :
    (∃ c : ℕ → ℤ, PowerSeries.mk c * den = num) ∧
    ∀ (c : ℕ → ℤ), PowerSeries.mk c * den = num → ∀ (N : ℕ) [NeZero N],
      (trees N : ℤ) = (N.gcd 2 : ℤ)*N*(c N)^2 := by
  sorry

end OMA.S_oeis_a331905
