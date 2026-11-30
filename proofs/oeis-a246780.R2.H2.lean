import OMAReductions.R_oeis_a246780_R2

/-! Certify the sixteenth record, all its preceding minima, and the first 31 floors by exact integer power comparisons. -/

namespace PrimeRecordPrefix
open OMA.S_oeis_a246780

lemma val_of_powers (n p v : ℕ) (hn : 0 < n) (hp : p.Prime) (hc : Nat.count Nat.Prime p=n-1)
    (lo : (p+v)^n ≤ p^(n+1)) (hi : p^(n+1) < (p+v+1)^n) : b n=v := by
  have hp0 : (0:ℝ)<p := Nat.cast_pos.mpr hp.pos
  have hn0 : (0:ℝ)<n := Nat.cast_pos.mpr hn
  have hroot : ((p:ℝ)^(1+1/(n:ℝ)))^n = (p:ℝ)^(n+1) := by
    rw [← Real.rpow_natCast ((p:ℝ)^(1+1/(n:ℝ))) n,← Real.rpow_mul hp0.le,
      add_mul,one_mul,one_div_mul_cancel hn0.ne',← Nat.cast_add_one,Real.rpow_natCast]
  have flo : ⌊(p:ℝ)^(1+1/(n:ℝ))⌋₊=p+v := by
    apply (Nat.floor_eq_iff (Real.rpow_nonneg hp0.le _)).2
    constructor
    · by_contra! h
      have hlt := pow_lt_pow_left₀ h (Real.rpow_nonneg hp0.le _) hn.ne'
      rw [hroot] at hlt
      exact (not_lt_of_ge lo) (by exact_mod_cast hlt)
    · by_contra! h
      have hle := pow_le_pow_left₀ (show 0 ≤ ((p+v:ℕ):ℝ)+1 by positivity) h n
      rw [hroot] at hle
      exact (not_le_of_gt hi) (by exact_mod_cast hle)
  unfold b
  rw [← hc,Nat.nth_count hp,flo]
  omega

def vals : List ℕ := [0, 2, 2, 3, 4, 6, 6, 8, 8, 9, 11, 11, 12, 13, 13, 13, 14, 15, 15, 16, 16, 16, 17, 17, 18, 19, 19, 19, 19, 19, 19, 21]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma table (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ 31) : b n=vals.getD n 0 := by
  interval_cases n
  · change b 1=2
    exact val_of_powers 1 2 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  · change b 2=2
    exact val_of_powers 2 3 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  · change b 3=3
    exact val_of_powers 3 5 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  · change b 4=4
    exact val_of_powers 4 7 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  · change b 5=6
    exact val_of_powers 5 11 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  · change b 6=6
    exact val_of_powers 6 13 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  · change b 7=8
    exact val_of_powers 7 17 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  · change b 8=8
    exact val_of_powers 8 19 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  · change b 9=9
    exact val_of_powers 9 23 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  · change b 10=11
    exact val_of_powers 10 29 11 (by decide) (by decide) (by decide) (by decide) (by decide)
  · change b 11=11
    exact val_of_powers 11 31 11 (by decide) (by decide) (by decide) (by decide) (by decide)
  · change b 12=12
    exact val_of_powers 12 37 12 (by decide) (by decide) (by decide) (by decide) (by decide)
  · change b 13=13
    exact val_of_powers 13 41 13 (by decide) (by decide) (by decide) (by decide) (by decide)
  · change b 14=13
    exact val_of_powers 14 43 13 (by decide) (by decide) (by decide) (by decide) (by decide)
  · change b 15=13
    exact val_of_powers 15 47 13 (by decide) (by decide) (by decide) (by decide) (by decide)
  · change b 16=14
    exact val_of_powers 16 53 14 (by decide) (by decide) (by decide) (by decide) (by decide)
  · change b 17=15
    exact val_of_powers 17 59 15 (by decide) (by decide) (by decide) (by decide) (by decide)
  · change b 18=15
    exact val_of_powers 18 61 15 (by decide) (by decide) (by decide) (by decide) (by decide)
  · change b 19=16
    exact val_of_powers 19 67 16 (by decide) (by decide) (by decide) (by decide) (by decide)
  · change b 20=16
    exact val_of_powers 20 71 16 (by decide) (by decide) (by decide) (by decide) (by decide)
  · change b 21=16
    exact val_of_powers 21 73 16 (by decide) (by decide) (by decide) (by decide) (by decide)
  · change b 22=17
    exact val_of_powers 22 79 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · change b 23=17
    exact val_of_powers 23 83 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · change b 24=18
    exact val_of_powers 24 89 18 (by decide) (by decide) (by decide) (by decide) (by decide)
  · change b 25=19
    exact val_of_powers 25 97 19 (by decide) (by decide) (by decide) (by decide) (by decide)
  · change b 26=19
    exact val_of_powers 26 101 19 (by decide) (by decide) (by decide) (by decide) (by decide)
  · change b 27=19
    exact val_of_powers 27 103 19 (by decide) (by decide) (by decide) (by decide) (by decide)
  · change b 28=19
    exact val_of_powers 28 107 19 (by decide) (by decide) (by decide) (by decide) (by decide)
  · change b 29=19
    exact val_of_powers 29 109 19 (by decide) (by decide) (by decide) (by decide) (by decide)
  · change b 30=19
    exact val_of_powers 30 113 19 (by decide) (by decide) (by decide) (by decide) (by decide)
  · change b 31=21
    exact val_of_powers 31 127 21 (by decide) (by decide) (by decide) (by decide) (by decide)

lemma next_table (v j k w : ℕ) (hj : 1 ≤ j) (hjk : j<k) (hk : k≤31)
    (valj : vals.getD j 0=v) (valk : vals.getD k 0=w) (hvw : v<w)
    (hfirst : ∀ i : ℕ, i < j → 1 ≤ i → vals.getD i 0 ≠ v)
    (hwait : ∀ i : ℕ, i < k → j < i → vals.getD i 0 ≤ v) : nextVal v=w := by
  have atj := (table j hj (by omega)).trans valj
  have atk := (table k (by omega) hk).trans valk
  have low : firstPos v ≤ j := Nat.sInf_le (show j ∈ {i : ℕ | 1 ≤ i ∧ b i = v} from ⟨hj,atj⟩)
  have firstpos : firstPos v=j := by
    have m : 1 ≤ firstPos v ∧ b (firstPos v)=v :=
      Nat.sInf_mem (show Set.Nonempty {i : ℕ | 1 ≤ i ∧ b i = v} from ⟨j,hj,atj⟩)
    by_contra ne
    exact hfirst _ (by omega) m.1 ((table _ m.1 (by omega)).symm.trans m.2)
  unfold nextVal
  rw [firstpos]
  let S := {i : ℕ | j < i ∧ v < b i}
  have memk : k ∈ S := ⟨hjk,by rwa [atk]⟩
  have leq : sInf S ≤ k := Nat.sInf_le memk
  have hx : j<sInf S ∧ v<b (sInf S) := Nat.sInf_mem ⟨k,memk⟩
  have eq : sInf S=k := by
    by_contra ne
    have t := table (sInf S) (by omega) (by omega)
    have h := hwait (sInf S) (by omega) hx.1
    omega
  change b (sInf S)=w
  rwa [eq]

theorem initial : OMA.R_oeis_a246780_R2.H2 := by
  constructor
  · change seq 15=21
    have hb : b 1=2 := table 1 (by decide) (by decide)
    have h2 : nextVal 2=3 := next_table 2 1 3 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h3 : nextVal 3=4 := next_table 3 3 4 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h4 : nextVal 4=6 := next_table 4 4 5 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h6 : nextVal 6=8 := next_table 6 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h8 : nextVal 8=9 := next_table 8 7 9 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h9 : nextVal 9=11 := next_table 9 9 10 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h11 : nextVal 11=12 := next_table 11 10 12 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h12 : nextVal 12=13 := next_table 12 12 13 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h13 : nextVal 13=14 := next_table 13 13 16 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h14 : nextVal 14=15 := next_table 14 16 17 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h15 : nextVal 15=16 := next_table 15 17 19 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h16 : nextVal 16=17 := next_table 16 19 22 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h17 : nextVal 17=18 := next_table 17 22 24 18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h18 : nextVal 18=19 := next_table 18 24 25 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h19 : nextVal 19=21 := next_table 19 25 31 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [seq,hb,h2,h3,h4,h6,h8,h9,h11,h12,h13,h14,h15,h16,h17,h18,h19]
  · refine ⟨table 31 (by decide) (by decide),?_⟩
    intro i hi hi'
    rw [table i hi (by omega)]
    have bound : ∀ i < 31, vals.getD i 0 ≤ 20 := by decide
    exact bound i hi'

end PrimeRecordPrefix

theorem OMA.solution : OMA.R_oeis_a246780_R2.H2 := PrimeRecordPrefix.initial
