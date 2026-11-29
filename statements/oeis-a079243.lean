import Mathlib.NumberTheory.Divisors
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Divisors count the isomorphism classes in OEIS A079243
Source: https://oeis.org/A079243
Andrew Howroyd (January 2022), on Christian van den Bosch's sequence
Credit: @NOELOO6

Anti-commutativity means that only equal operands commute. Classes
identify two good operation tables exactly when a permutation of the
underlying set carries the first multiplication to the second.
-/

namespace OMA.S_oeis_a079243
noncomputable section

abbrev Op (X : Type) := X → X → X

structure Good {X : Type} (f : Op X) : Prop where
  assoc : ∀ x y z, f (f x y) z = f x (f y z)
  anti : ∀ x y, f x y = f y x → x = y
  noncomm : ¬ ∀ x y, f x y = f y x
  nonantiassoc : ¬ ∀ x y z, f (f x y) z ≠ f x (f y z)

def Isomorphic {X Y : Type} (f : Op X) (g : Op Y) : Prop :=
  ∃ e : X ≃ Y, ∀ x y, e (f x y) = g (e x) (e y)

def isoSetoid (n : ℕ) : Setoid {f : Op (Fin n) // Good f} where
  r f g := Isomorphic f.1 g.1
  iseqv := {
    refl := fun _ => ⟨Equiv.refl _, fun _ _ => rfl⟩
    symm := by
      rintro _ _ ⟨e,h⟩
      exact ⟨e.symm, fun x y => e.injective (by simp [h])⟩
    trans := by
      rintro _ _ _ ⟨e,h⟩ ⟨d,k⟩
      exact ⟨e.trans d, fun x y => by simp [h,k]⟩ }

def Classes (n : ℕ) := Quotient (isoSetoid n)

theorem main : (∀ n : ℕ, 1 < n → Nat.card (Classes n) = n.divisors.card) ∧
    (∀ n : ℕ, n ≤ 1 → Nat.card (Classes n) = 0) := by
  sorry

end
end OMA.S_oeis_a079243
