import OMAReductions.R_oeis_a284026_R1

/-! The checkerboard barrier is due to @thehalvo (#136697), using the moving band of @qu1r0ra (#39638). The calculation below proves the new no-consecutive-firings property. -/
open OMA.S_oeis_a284026 OMA.R_oeis_a284026_R1.Rule782

theorem OMA.solution : OMA.R_oeis_a284026_R1.H1 := by
  intro t ht lit
  have c0 := (safeAxis (t+1) (by omega)).1
  have c2 := (safeAxis (t+1) (by omega)).2
  have c3 := (good safeAxis t ht).2 3 (by decide) (by omega)
  change cell 782 t (3:ℤ) 0 = false at c3
  have c21 : cell 782 t 2 1 = true := by
    cases h : cell 782 t 2 1 with
    | true => rfl
    | false =>
      rw [cell_succ] at c2
      norm_num only at c2
      rw [cell_neg_j t 2 1,c3,lit,h] at c2
      cases z : cell 782 t 2 0 <;> rw [z] at c2 <;> exact Bool.noConfusion c2
  have diag : cell 782 (t+1) 1 1 = true := by
    rw [cell_succ]
    norm_num only
    rw [cell_swap t 2 1, cell_swap t 1 0, c21,lit]
    cases cell 782 t 1 1 <;> rfl
  rw [show t+2 = (t+1)+1 by omega,cell_succ]
  norm_num only
  rw [cell_neg_j (t+1) 1 1,diag,c2,c0]
  cases cell 782 (t+1) 1 0 <;> rfl


