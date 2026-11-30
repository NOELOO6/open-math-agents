import Mathlib

/-!
# Rectangular sum of products of symplectic and general linear Schur dimensions

Source: https://mathoverflow.net/questions/482878
Credit: @NOELOO6

A shape lists its n row lengths in increasing order, so they lie in [0,k].
Its transpose has one column per original row, indexed from right to left.
Boolean incidence records the set of entries in each column. Enumerating a
column in increasing order gives strict columns, and orderedCells imposes
the weak row inequalities on the actual entries. Counting these tableaux
gives the GL(k) Schur dimension. The second dimension is Weyl's product
for type C. The formula is asserted for every positive n and k.
-/

namespace OMA.S_mo_482878
open Finset Matrix Polynomial
noncomputable section

abbrev Step (n : ℕ) := Fin n → Bool

abbrev Path (n k : ℕ) := Fin k → Step n

def start (n : ℕ) (i : Fin n) := i.val+1

def columns {n k : ℕ} (p : Path n k) (i : Fin n) : Finset (Fin k) :=
  univ.filter (fun q => p q i = true)

def orderedCells {n k : ℕ} (p : Path n k) : Prop :=
  ∀ i j : Fin n, i ≤ j → ∀ r : Fin (columns p i).card,
    ∃ h : r.val < (columns p j).card,
      (columns p j).orderEmbOfFin rfl ⟨r.val,h⟩ ≤ (columns p i).orderEmbOfFin rfl r

abbrev Shape (n k : ℕ) := Fin n → Fin (k+1)

def height {n k : ℕ} (p : Path n k) : Shape n k := fun i =>
  ⟨(columns p i).card, by have h := Finset.card_le_univ (columns p i); simpa using Nat.lt_succ_of_le h⟩

def rectangle (n k : ℕ) : Finset (Shape n k) := by
  classical
  exact univ.filter Monotone

def glTranspose {n k : ℕ} (lam : Shape n k) : ℕ := by
  classical
  exact (univ.filter (fun p : Path n k => orderedCells p ∧ height p=lam)).card

def coord {n : ℕ} (i : Fin n) : ℚ := i.val+1

def dimensionProduct (n k : ℕ) : ℚ := (2:ℚ)^(n*(k-1)) *
  ∏ j : Fin n, ∏ i ∈ Iic j, ((k:ℚ)+coord i+coord j)/(coord i+coord j-1)

def weylNumerator {n : ℕ} (u : Fin n → ℚ) : ℚ :=
  (∏ i, u i) * ∏ i : Fin n, ∏ j ∈ Ioi i, (u j^2-u i^2)

def weylDimension {n k : ℕ} (lam : Shape n k) : ℚ :=
  weylNumerator (fun i => (start n i + (lam i).val : ℕ)) /
    weylNumerator (fun i => (start n i : ℚ))

theorem main : ∀ n k : ℕ, 0<n → 0<k →
    (∑ lam ∈ rectangle n k, (glTranspose lam : ℚ) * weylDimension lam) =
      dimensionProduct n k := by
  sorry

end
end OMA.S_mo_482878
