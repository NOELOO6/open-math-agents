import Mathlib

/-!
# A395348. Black queens in a square spiral

Source: https://oeis.org/A395348
Credit: @NOELOO6
The game definitions below follow @julianibarz's formalization of the
red-queen companion A395349. Black takes the first move of each round.
Every move uses the least unoccupied cell safe from all opposing queens.
Rahid Zaman conjectured the recurrence for the black cells for n ≥ 2.
-/

namespace OMA.S_oeis_a395348

/-- Coordinates of cell `n` on the square spiral starting at `0 = (0, 0)` and winding
counterclockwise starting East: `1 = (1, 0)`, `2 = (1, 1)`, ..., `9 = (2, -1)`. -/
def spiral (n : ℕ) : ℤ × ℤ :=
  if n = 0 then (0, 0)
  else
    let k : ℕ := (Nat.sqrt n + 1) / 2
    let r : ℕ := n - (2 * k - 1) ^ 2
    let ki : ℤ := k
    let ri : ℤ := r
    if r < 2 * k then (ki, ri - ki + 1)
    else if r < 4 * k then (3 * ki - 1 - ri, ki)
    else if r < 6 * k then (-ki, 5 * ki - 1 - ri)
    else (ri - 7 * ki + 1, -ki)

/-- Two cells on the integer grid attack each other as queens iff they share a row,
column, or diagonal. -/
def queenAttacks (p q : ℤ × ℤ) : Prop :=
  p.1 = q.1 ∨ p.2 = q.2 ∨ p.1 - p.2 = q.1 - q.2 ∨ p.1 + p.2 = q.1 + q.2

instance : DecidableRel queenAttacks := fun p q =>
  inferInstanceAs (Decidable (p.1 = q.1 ∨ p.2 = q.2 ∨ p.1 - p.2 = q.1 - q.2 ∨ p.1 + p.2 = q.1 + q.2))

/-- Board state recording the sets of cells occupied by Black and Red queens. -/
structure GameState where
  black : Finset ℕ
  red : Finset ℕ

open Classical in
/-- Smallest cell not in `occupied` and not attacked by any queen in `enemy`. -/
noncomputable def nextCell (occupied enemy : Finset ℕ) : ℕ :=
  if h : ∃ c : ℕ, c ∉ occupied ∧ ∀ e ∈ enemy, ¬ queenAttacks (spiral c) (spiral e) then
    Nat.find h
  else 0

/-- Black places a queen at the smallest unoccupied cell not attacked by any existing Red queen. -/
noncomputable def blackMove (s : GameState) : ℕ :=
  nextCell (s.black ∪ s.red) s.red

/-- Board state after Black's move from `s`. -/
noncomputable def afterBlack (s : GameState) : GameState :=
  ⟨insert (blackMove s) s.black, s.red⟩

/-- Red places a queen at the smallest unoccupied cell not attacked by any existing Black queen. -/
noncomputable def redMove (s : GameState) : ℕ :=
  nextCell (s.black ∪ s.red) s.black

/-- Board state after Red's move from `s`. -/
noncomputable def afterRed (s : GameState) : GameState :=
  ⟨s.black, insert (redMove s) s.red⟩

/-- Board state after `n` complete rounds (Black moves, then Red moves). -/
noncomputable def state : ℕ → GameState
  | 0 => ⟨∅, ∅⟩
  | n + 1 => afterRed (afterBlack (state n))

/-- Spiral index of the black queen played in round n (zero-based). -/
noncomputable def a (n : ℕ) : ℕ := blackMove (state n)

theorem main : ∀ n : ℕ, 2 ≤ n → a (n + 4) = a n + 8 * n + 34 := by
  sorry

end OMA.S_oeis_a395348
