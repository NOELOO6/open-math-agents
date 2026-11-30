import OMAStatements.S_oeis_a309573

/- The twelve labels on the circle of radius 165 give a counterexample.
The certificate checks the individual runs of the registered square spiral. -/
namespace Spiral309573

open OMA.S_oeis_a309573

private theorem moves_succ (r : ℕ) :
    moves (r+1) = moves r ++ List.replicate (r/2+1) (dir r) := by
  simp [moves, List.range_succ, List.flatMap_append]

private theorem extends_moves (r s : ℕ) (h : r ≤ s) :
    ∃ t, moves s = moves r ++ t := by
  induction s, h using Nat.le_induction with
  | base => exact ⟨[], by simp⟩
  | succ s _ ih =>
    obtain ⟨t, ht⟩ := ih
    exact ⟨t ++ List.replicate (s/2+1) (dir s), by rw [moves_succ, ht, List.append_assoc]⟩

private theorem enough_moves (r : ℕ) : r ≤ (moves r).length := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [moves_succ, List.length_append, List.length_replicate]
    omega

private theorem pos_on_walk (k r : ℕ) (hk : k ≤ (moves r).length) :
    pos k = ((moves r).take k).sum := by
  unfold pos
  rcases le_total r (2*k+2) with h | h
  · obtain ⟨t,ht⟩ := extends_moves _ _ h
    rw [ht, List.take_append_of_le_length hk]
  · obtain ⟨t,ht⟩ := extends_moves _ _ h
    have len := enough_moves (2*k+2)
    rw [ht, List.take_append_of_le_length (by omega : k ≤ (moves (2*k+2)).length)]

private structure Walk where
  point : ℤ × ℤ
  label : ℕ
  total : ℕ
  deriving DecidableEq

private def weight (n k : ℕ) (z : ℤ × ℤ) : ℕ :=
  if z.1^2+z.2^2=(n : ℤ)^2 then k else 0

private def advance (n : ℕ) (s : Walk) (v : ℤ × ℤ) : Walk :=
  ⟨s.point+v,s.label+1,s.total+weight n s.label s.point⟩

private theorem fold_score (n : ℕ) (l : List (ℤ × ℤ)) (s : Walk) :
    (l.foldl (advance n) s).total =
      s.total + ∑ i ∈ Finset.range l.length, weight n (s.label+i) (s.point+(l.take i).sum) := by
  induction l generalizing s with
  | nil => simp
  | cons v l ih =>
    simp [ih, advance, Finset.sum_range_succ', add_comm, add_left_comm, add_assoc]

/-- The state immediately before run r. The list supplies candidate circle hits.
Its correctness is checked on every run independently below. -/
private def expected (r : ℕ) : Walk :=
  let half := r/2
  let quarter : ℤ := (r/4 : ℕ)
  let label := if r%2=0 then half*(half+1) else (half+1)^2
  let point : ℤ × ℤ := match r%4 with
    | 0 => (-quarter, quarter)
    | 1 => (quarter+1, quarter)
    | 2 => (quarter+1, -quarter-1)
    | _ => (-quarter-1, -quarter-1)
  let hits : List ℕ := [69201,69399,69465,69663,69729,69927,69993,70191,
    108405,108735,109065,109395]
  ⟨point,label,(hits.filter (· < label)).sum⟩

private def correctRun (r : ℕ) : Bool :=
  decide ((List.replicate (r/2+1) (dir r)).foldl (advance 165) (expected r) = expected (r+1))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3600000 in
private theorem run_block (b : Fin 21) :
    (List.range 32).all (fun i => correctRun (32*b.val+i)) = true := by
  fin_cases b <;> decide

private theorem run_certificate (r : ℕ) (hr : r < 661) : correctRun r = true := by
  have block : r/32 < 21 := by omega
  have h := List.all_eq_true.mp (run_block ⟨r/32,block⟩) (r%32)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  change correctRun (32*(r/32)+r%32) = true at h
  rwa [show 32*(r/32)+r%32=r by omega] at h

private theorem checked_prefix (r : ℕ) (hr : r ≤ 661) :
    (moves r).foldl (advance 165) (expected 0) = expected r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [moves_succ, List.foldl_append, ih (by omega)]
    have h := run_certificate r (by omega)
    exact of_decide_eq_true h

private theorem length_pairs (t : ℕ) : (moves (2*t)).length = t*(t+1) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [show 2*(t+1)=2*t+1+1 by omega, moves_succ, List.length_append, List.length_replicate,
      moves_succ, List.length_append, List.length_replicate, ih]
    have h : (2*t+1)/2=t := by omega
    rw [h, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    ring

private def origin : Walk := ⟨0,0,0⟩

private theorem circle_eval (n r : ℕ) (len : (2*n+1)^2 = (moves r).length) :
    a n = ((moves r).foldl (advance n) origin).total := by
  rw [fold_score, a, Finset.sum_filter, len]
  simp only [origin, zero_add]
  apply Finset.sum_congr rfl
  intro k hk
  rw [pos_on_walk k r (Finset.mem_range.mp hk).le]
  rfl

private theorem circle_sum : a 165 = 993168 := by
  have len : (2*165+1)^2 = (moves 661).length := by
    change _ = (moves (2*330+1)).length
    rw [moves_succ, List.length_append, List.length_replicate, length_pairs]
    decide
  calc
    a 165 = ((moves 661).foldl (advance 165) origin).total := circle_eval _ _ len
    _ = (expected 661).total := congrArg Walk.total (checked_prefix 661 le_rfl)
    _ = 993168 := by decide

end Spiral309573

set_option maxRecDepth 4000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a309573.main) := by
  intro h
  have ev : (876 : ℕ).factorization 2 = 2 := by
    rw [show (876 : ℕ) = 2^2*219 by decide, Nat.factorization_mul (by decide) (by decide),
      Finsupp.add_apply, Nat.factorization_pow_self Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬2 ∣ 219)]
    all_goals decide
  have witness : OMA.S_oeis_a309573.A277699 876 = 993168 := by
    rw [OMA.S_oeis_a309573.A277699, OMA.S_oeis_a309573.A065621, ev]
    decide
  have different : OMA.S_oeis_a309573.A277699 165 = 52601 := by
    rw [OMA.S_oeis_a309573.A277699, OMA.S_oeis_a309573.A065621,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬2 ∣ 165)]
    decide
  have equality := (h 165 (by decide)).mp ⟨876, by decide, witness.trans Spiral309573.circle_sum.symm⟩
  rw [Spiral309573.circle_sum, different] at equality
  norm_num at equality
