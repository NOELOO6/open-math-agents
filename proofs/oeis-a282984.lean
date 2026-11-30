import OMAStatements.S_oeis_a282984
import Mathlib

/-! The travelling and stationary axis identities, with their packed finite
certificate, are adapted from mw079's public Rule 541 proof #139305.
The reflected decimal word and its rational generating function are connected
to those geometric identities by eskrishnaram-ai's checked reduction #123253.
The final proof applies the two certified identities to the distinct target A282984. -/

-- Credit: @eskrishnaram-ai
-- Split the two independent digit relations on the reflected half-axis.
-- The first 14 positions stay fixed after four ticks. Positions at distance at
-- least 10 from the origin are copied four lattice positions outward.

open PowerSeries

namespace OMA.R_oeis_a282984_R1

open OMA.S_oeis_a282984

def H1 : Prop :=
  ∀ t x : ℕ, 30 ≤ t → x < 14 → cell 541 (t+4) x 0 = cell 541 t x 0

def H2 : Prop :=
  ∀ t x : ℕ, 30 ≤ t → 10 ≤ x → x ≤ t →
    cell 541 (t+4) (↑(x+4)) 0 = cell 541 t x 0


section

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 10000 in
private theorem rule541_generatingFunction
    (f : ℕ → ℚ)
    (hinit : ∀ n : ℕ, n < 34 → f n = ([
  1,
  10,
  100,
  1001,
  10010,
  100100,
  1001011,
  10010001,
  100101100,
  1001000011,
  10010111101,
  100100011110,
  1001011000100,
  10010000111001,
  100101111010010,
  1001000111100100,
  10010110001010011,
  100100001110101001,
  1001011110100000100,
  10010001111001111011,
  100101100010100010001,
  1001000011101011100100,
  10010111101000001010011,
  100100011110011100100001,
  1001011000101000001001100,
  10010000111010111100110011,
  100101111010000011011001101,
  1001000111100111000100110010,
  10010110001010000011011001100,
  100100001110101111100100110011,
  1001011110100000111011011001101,
  10010001111001110010100100110010,
  100101100010100000101011011001100,
  1001000011101011111000100100110011
] : List ℚ).getD n 0)
    (hrec : ∀ n : ℕ, 34 ≤ n → f n = 10001 * f (n - 4) - 10000 * f (n - 8)) :
    PowerSeries.mk f * (10000 * X ^ 8 - 10001 * X ^ 4 + 1 : PowerSeries ℚ) =
      (-1000000000000 * X ^ 33 - 9100000000000 * X ^ 32 + 9099899910000 * X ^ 31 + 900089100000 * X ^ 30 + 98900890000 * X ^ 29 + 1099010000 * X ^ 28 - 889889991 * X ^ 27 + 910881090 * X ^ 26 + 98019911 * X ^ 25 - 98908901 * X ^ 24 - 10121010 * X ^ 23 + 109911 * X ^ 22 + 999099 * X ^ 21 - 110010 * X ^ 20 + 110911 * X ^ 19 - 99910 * X ^ 18 + 90000 * X ^ 17 + 9911 * X ^ 16 - 1010 * X ^ 15 - 1091 * X ^ 14 + 990 * X ^ 13 - 1000 * X ^ 12 + 1109 * X ^ 11 + 90 * X ^ 10 - 89 * X ^ 9 + 1090 * X ^ 8 - 1000 * X ^ 7 + 911 * X ^ 6 + 90 * X ^ 5 + 9 * X ^ 4 + 1001 * X ^ 3 + 100 * X ^ 2 + 10 * X + 1 : PowerSeries ℚ) := by
  have coeffNat (k m n : ℕ) [k.AtLeastTwo] :
      coeff n ((ofNat(k) : PowerSeries ℚ) * X ^ m) =
        if n = m then (ofNat(k) : ℚ) else 0 := by
    change coeff n ((k : PowerSeries ℚ) * X ^ m) = if n = m then (k : ℚ) else 0
    rw [← map_natCast (C : ℚ →+* PowerSeries ℚ), coeff_C_mul_X_pow]
  have coeffNeg (k m n : ℕ) [k.AtLeastTwo] :
      coeff n ((-(ofNat(k) : PowerSeries ℚ)) * X ^ m) =
        if n = m then -(ofNat(k) : ℚ) else 0 := by
    rw [neg_mul, map_neg, coeffNat]
    split_ifs <;> simp
  have coeffSingle (k n : ℕ) [k.AtLeastTwo] :
      coeff n ((ofNat(k) : PowerSeries ℚ) * X) =
        if n = 1 then (ofNat(k) : ℚ) else 0 := by
    rw [← pow_one (X : PowerSeries ℚ), coeffNat]
  have coeffShift (k m n : ℕ) [k.AtLeastTwo] :
      coeff n (mk f * ((ofNat(k) : PowerSeries ℚ) * X ^ m)) =
        if m ≤ n then (ofNat(k) : ℚ) * f (n-m) else 0 := by
    change coeff n (mk f * ((k : PowerSeries ℚ) * X ^ m)) =
      if m ≤ n then (k : ℚ) * f (n-m) else 0
    rw [← map_natCast (C : ℚ →+* PowerSeries ℚ), mul_comm (mk f) (C _ * _), mul_assoc,
      coeff_C_mul, coeff_X_pow_mul']
    simp only [coeff_mk]
    split_ifs <;> simp
  ext n
  simp only [mul_add (mk f), mul_sub (mk f), mul_one, map_add, map_sub, coeff_mk,
    coeffShift, coeffNat, coeffNeg, coeffSingle, coeff_one]
  by_cases hn : n < 34
  · rw [hinit n hn, hinit (n-4) (by omega), hinit (n-8) (by omega)]
    interval_cases n <;> norm_num
  · have h0 : n ≠ 0 := by omega
    have h1 : n ≠ 1 := by omega
    have h2 : n ≠ 2 := by omega
    have h3 : n ≠ 3 := by omega
    have h4 : n ≠ 4 := by omega
    have h5 : n ≠ 5 := by omega
    have h6 : n ≠ 6 := by omega
    have h7 : n ≠ 7 := by omega
    have h8 : n ≠ 8 := by omega
    have h9 : n ≠ 9 := by omega
    have h10 : n ≠ 10 := by omega
    have h11 : n ≠ 11 := by omega
    have h12 : n ≠ 12 := by omega
    have h13 : n ≠ 13 := by omega
    have h14 : n ≠ 14 := by omega
    have h15 : n ≠ 15 := by omega
    have h16 : n ≠ 16 := by omega
    have h17 : n ≠ 17 := by omega
    have h18 : n ≠ 18 := by omega
    have h19 : n ≠ 19 := by omega
    have h20 : n ≠ 20 := by omega
    have h21 : n ≠ 21 := by omega
    have h22 : n ≠ 22 := by omega
    have h23 : n ≠ 23 := by omega
    have h24 : n ≠ 24 := by omega
    have h25 : n ≠ 25 := by omega
    have h26 : n ≠ 26 := by omega
    have h27 : n ≠ 27 := by omega
    have h28 : n ≠ 28 := by omega
    have h29 : n ≠ 29 := by omega
    have h30 : n ≠ 30 := by omega
    have h31 : n ≠ 31 := by omega
    have h32 : n ≠ 32 := by omega
    have h33 : n ≠ 33 := by omega
    simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, if_false, if_pos (show 8 ≤ n by omega), if_pos (show 4 ≤ n by omega)]
    rw [hrec n (by omega)]
    ring

private theorem reflectX (t : ℕ) (x y : ℤ) : cell 541 t (-x) y = cell 541 t x y := by
  induction t generalizing x y with
  | zero => simp [cell]
  | succ t ih =>
    simp only [cell]
    rw [show -x + 1 = -(x - 1) by omega, show -x - 1 = -(x + 1) by omega,
      ih x y, ih (x-1) y, ih (x+1) y, ih x (y+1), ih x (y-1)]
    ac_rfl


private theorem recurrence_late (hs : H1) (hm : H2) (n : ℕ) (hn : 38 ≤ n) :
    a n = 10001 * a (n-4) - 10000 * a (n-8) := by
  let digitWeight (t x : ℕ) : ℤ := if cell 541 t x 0 then 10 ^ x else 0

  let low (t width : ℕ) : ℤ := ∑ i ∈ Finset.range width, digitWeight t i

  have axisSum (n : ℕ) : a n = low n (n+1) := by
    change _ = ∑ k ∈ Finset.range (n+1), digitWeight n k
    rw [← Finset.sum_range_reflect]
    unfold a
    apply Finset.sum_congr rfl
    intro k hk
    have hkn : k ≤ n := by simp at hk; omega
    have heq : cell 541 n (↑k - ↑n) 0 = cell 541 n (↑(n - k)) 0 := by
      rw [show (k : ℤ) - n = -(↑(n - k) : ℤ) by omega, reflectX]
    simp only [digitWeight, show n+1-1-k=n-k by omega, heq]

  have low_period (hs : H1) {t w : ℕ} (ht : 30 ≤ t) (hw : w ≤ 14) :
      low (t+4) w = low t w := by
    apply Finset.sum_congr rfl
    intro x hx
    have h : x < 14 := by simp at hx; omega
    simp only [digitWeight, hs t x ht h]

  have shifted (hm : H2) (t : ℕ) (ht : 30 ≤ t) :
      a (t+4) = low (t+4) 14 + 10000 * (a t - low t 10) := by
    have hs (n : ℕ) : low t (n+10) = low t 10 +
        ∑ i ∈ Finset.range n, digitWeight t (10+i) := by
      rw [show low t (n+10) = ∑ j ∈ Finset.range (n+10), digitWeight t j from rfl, add_comm n 10, Finset.sum_range_add]
    have hs' (n : ℕ) : low (t+4) (n+14) = low (t+4) 14 +
        ∑ i ∈ Finset.range n, digitWeight (t+4) (14+i) := by
      rw [show low (t+4) (n+14) = ∑ j ∈ Finset.range (n+14), digitWeight (t+4) j from rfl, add_comm n 14, Finset.sum_range_add]
    rw [axisSum, axisSum, show t+4+1 = (t-9)+14 by omega, show t+1 = (t-9)+10 by omega,
      hs, hs', add_sub_cancel_left, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i < t - 9 := Finset.mem_range.mp hi
    dsimp only [digitWeight]
    rw [show 14+i=10+i+4 by omega, hm t (10+i) ht (by omega) (by omega), pow_add]
    norm_num
    split <;> ring
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = t+8 := ⟨n-8, by omega⟩
  -- The same correction term occurs on both four-step transitions.
  have h1 := shifted hm t (by omega)
  have h2 := shifted hm (t+4) (by omega)
  rw [low_period hs (by omega : 30 ≤ t+4) (by decide : 14 ≤ 14),
    low_period hs (by omega : 30 ≤ t) (by decide : 10 ≤ 14)] at h2
  rw [show t+8=t+4+4 by omega, show t+4+4-4=t+4 by omega, show t+4+4-8=t by omega]
  linarith



set_option maxHeartbeats 20000000 in
set_option maxRecDepth 12000 in
private theorem finiteData :
    (∀ n : ℕ, n < 34 → (a n : ℚ) = ([
  1,
  10,
  100,
  1001,
  10010,
  100100,
  1001011,
  10010001,
  100101100,
  1001000011,
  10010111101,
  100100011110,
  1001011000100,
  10010000111001,
  100101111010010,
  1001000111100100,
  10010110001010011,
  100100001110101001,
  1001011110100000100,
  10010001111001111011,
  100101100010100010001,
  1001000011101011100100,
  10010111101000001010011,
  100100011110011100100001,
  1001011000101000001001100,
  10010000111010111100110011,
  100101111010000011011001101,
  1001000111100111000100110010,
  10010110001010000011011001100,
  100100001110101111100100110011,
  1001011110100000111011011001101,
  10010001111001110010100100110010,
  100101100010100000101011011001100,
  1001000011101011111000100100110011
] : List ℚ).getD n 0) ∧
    (∀ n : ℕ, 34 ≤ n → n < 38 → a n = 10001 * a (n-4) - 10000 * a (n-8)) := by
  let initialValues : Array ℤ := #[1, 10, 100, 1001,
  10010, 100100, 1001011, 10010001,
  100101100, 1001000011, 10010111101, 100100011110,
  1001011000100, 10010000111001, 100101111010010, 1001000111100100,
  10010110001010011, 100100001110101001, 1001011110100000100, 10010001111001111011,
  100101100010100010001, 1001000011101011100100, 10010111101000001010011, 100100011110011100100001,
  1001011000101000001001100, 10010000111010111100110011, 100101111010000011011001101, 1001000111100111000100110010,
  10010110001010000011011001100, 100100001110101111100100110011, 1001011110100000111011011001101, 10010001111001110010100100110010,
  100101100010100000101011011001100, 1001000011101011111000100100110011, 10010111101000001110111011011001101, 100100011110011100101010100100110010,
  1001011000101000001010101011011001100, 10010000111010111110001000100100110011]
  let rule (c r l u d : Bool) : Bool :=
    (541 : ℕ).testBit (c.toNat + 2 * (r.toNat + l.toNat + u.toNat + d.toNat))

  have reflectY (t : ℕ) (x y : ℤ) : cell 541 t x (-y) = cell 541 t x y := by
    induction t generalizing x y with
    | zero => simp [cell]
    | succ t ih =>
      simp only [cell]
      rw [show -y + 1 = -(y - 1) by omega, show -y - 1 = -(y + 1) by omega,
        ih x y, ih (x+1) y, ih (x-1) y, ih x (y-1), ih x (y+1)]
      ac_rfl

  let inward (n : Nat) : Nat :=
    match n with
    | 0 => 1
    | n + 1 => n

  have inwardX (t x y : ℕ) :
      cell 541 t ((x : ℤ) - 1) y = cell 541 t (inward x : ℕ) y := by
    cases x with
    | zero => simpa [inward] using reflectX t 1 y
    | succ x => simp [inward]

  have inwardY (t x y : ℕ) :
      cell 541 t x ((y : ℤ) - 1) = cell 541 t x (inward y : ℕ) := by
    cases y with
    | zero => simpa [inward] using reflectY t x 1
    | succ y => simp [inward]

  have quadrantStep (t x y : ℕ) :
      cell 541 (t + 1) x y =
      rule (cell 541 t x y) (cell 541 t (x+1 : ℕ) y)
        (cell 541 t (inward x : ℕ) y) (cell 541 t x (y+1 : ℕ))
        (cell 541 t x (inward y : ℕ)) := by
    simp [cell, rule, inwardX, inwardY]

  have outside (t x y : ℕ) (h : t < x + y) : cell 541 t x y = (t != 0) := by
    induction t generalizing x y with
    | zero =>
      have hxy : ¬ (x = 0 ∧ y = 0) := by omega
      simp [cell, hxy]
    | succ t ih =>
      rw [quadrantStep, ih x y (by omega), ih (x+1) y (by omega),
        ih (inward x) y (by cases x <;> simp [inward] at * <;> omega),
        ih x (y+1) (by omega),
        ih x (inward y) (by cases y <;> simp [inward] at * <;> omega)]
      cases t <;> first | decide | (simp [rule]; decide)

  -- Each bit position computes one application of Rule 541.
  let bitRule (m c r l u d : ℕ) : ℕ :=
    let p := r ^^^ l
    let q := u ^^^ d
    let odd := p ^^^ q
    let second := (r &&& l) ^^^ (u &&& d) ^^^ (p &&& q)
    let four := r &&& l &&& u &&& d
    ((m ^^^ c) &&& (m ^^^ odd) &&& (m ^^^ four)) |||
      (odd &&& (m ^^^ second)) ||| (four &&& c)

  have bitRule_spec (m c r l u d i : ℕ) (hm : m.testBit i = true) :
      (bitRule m c r l u d).testBit i =
        rule (c.testBit i) (r.testBit i) (l.testBit i) (u.testBit i) (d.testBit i) := by
    simp only [bitRule, Nat.testBit_lor, Nat.testBit_land, Nat.testBit_xor, hm]
    cases c.testBit i <;> cases r.testBit i <;> cases l.testBit i <;>
      cases u.testBit i <;> cases d.testBit i <;> decide

  let mask (n : ℕ) : ℕ := 2^n - 1

  let packedRow (rows : Array ℕ) (t y : ℕ) : ℕ :=
    let raw := if y ≤ t then (rows[y]?.getD 0) &&& mask (t+1) else 0
    if t = 0 then raw else raw ||| (if y ≤ t then mask (t+3) ^^^ mask (t+1) else mask (t+3))

  let packedValue (rows : Array ℕ) (t x y : ℕ) : Bool :=
    if x ≤ t ∧ y ≤ t then (rows[y]?.getD 0).testBit x else t != 0

  have packedRow_spec (rows : Array ℕ) (t x y : ℕ) (hx : x < t+3) :
      (packedRow rows t y).testBit x = packedValue rows t x y := by
    have hi : (x < t+1) ↔ x ≤ t := by omega
    unfold packedRow packedValue
    dsimp only
    split_ifs <;>
      try simp only [mask, Nat.testBit_lor, Nat.testBit_land, Nat.testBit_xor,
        Nat.testBit_two_pow_sub_one, hx, hi] <;>
      try simp_all
    all_goals
      first
      | omega
      | have hz : t = 0 := by assumption
        simp [hz]
      | have hxt : ¬x ≤ t := by omega
        simp [hxt, show t ≠ 0 by assumption]

  let fromLeft (c : ℕ) : ℕ := (c <<< 1) ||| ((c >>> 1) &&& 1)

  have fromLeft_spec (c x : ℕ) : (fromLeft c).testBit x = c.testBit (inward x) := by
    have hOne : (1 : ℕ).testBit x = decide (x < 1) := by
      exact Nat.testBit_two_pow_sub_one 1 x
    simp only [fromLeft, Nat.testBit_lor, Nat.testBit_land, Nat.testBit_shiftLeft,
      Nat.testBit_shiftRight, hOne]
    cases x with
    | zero => simp [inward]
    | succ x => simp [inward, show 1 ≤ x + 1 by omega]

  let packedStep (t : ℕ) (rows : Array ℕ) : Array ℕ :=
    Array.ofFn fun y : Fin (t+2) =>
      let c := packedRow rows t y
      mask (t+2) &&& bitRule (mask (t+2)) c (c >>> 1) (fromLeft c)
        (packedRow rows t (y+1)) (packedRow rows t (inward y))

  let packedGrid : ℕ → Array ℕ :=
    fun t => Nat.rec #[1] packedStep t

  have packedGrid_zero : packedGrid 0 = #[1] := rfl

  have packedGrid_succ (t : ℕ) : packedGrid (t+1) = packedStep t (packedGrid t) := rfl

  have packedGrid_size (t : ℕ) : (packedGrid t).size = t+1 := by
    cases t <;> simp [packedGrid_zero, packedGrid_succ, packedStep]

  have packed_sound (t x y : ℕ) : packedValue (packedGrid t) t x y = cell 541 t x y := by
    induction t generalizing x y with
    | zero => cases x <;> cases y <;> simp [packedValue, packedGrid_zero, cell] <;> omega
    | succ t ih =>
      by_cases hxy : x ≤ t+1 ∧ y ≤ t+1
      · obtain ⟨hx, hy⟩ := hxy
        have hstep :
            packedValue (packedGrid (t+1)) (t+1) x y =
            (bitRule (mask (t+2)) (packedRow (packedGrid t) t y) (packedRow (packedGrid t) t y >>> 1)
               (fromLeft (packedRow (packedGrid t) t y))
               (packedRow (packedGrid t) t (y+1)) (packedRow (packedGrid t) t (inward y))).testBit x := by
          suffices h :
              (mask (t+2) &&& bitRule (mask (t+2)) (packedRow (packedGrid t) t y)
                (packedRow (packedGrid t) t y >>> 1) (fromLeft (packedRow (packedGrid t) t y))
                (packedRow (packedGrid t) t (y+1)) (packedRow (packedGrid t) t (inward y))).testBit x =
              (bitRule (mask (t+2)) (packedRow (packedGrid t) t y) (packedRow (packedGrid t) t y >>> 1)
                (fromLeft (packedRow (packedGrid t) t y))
                (packedRow (packedGrid t) t (y+1)) (packedRow (packedGrid t) t (inward y))).testBit x by
              simpa only [packedValue, if_pos (show x ≤ t+1 ∧ y ≤ t+1 from ⟨hx, hy⟩), packedGrid_succ, packedStep, Array.getElem?_ofFn,
                show y < t+2 by omega, dif_pos, Option.getD_some] using h
          simp only [Nat.testBit_land, mask, Nat.testBit_two_pow_sub_one, show x < t+2 by omega,
            decide_true, Bool.true_and]
        rw [hstep, bitRule_spec _ _ _ _ _ _ _ (by simp [mask, show x < t+2 by omega]),
          Nat.testBit_shiftRight, fromLeft_spec, show 1 + x = x+1 by omega]
        rw [packedRow_spec _ _ _ _ (by omega),
          packedRow_spec _ _ _ _ (by omega),
          packedRow_spec _ _ _ _ (by cases x <;> simp [inward] at * <;> omega),
          packedRow_spec _ _ _ _ (by omega),
          packedRow_spec _ _ _ _ (by omega)]
        simpa only [ih] using (quadrantStep t x y).symm
      · have hout : t+1 < x+y := by omega
        simp only [packedValue, hxy, if_false, outside (t+1) x y hout]

  let seqPacked (n : ℕ) : ℤ :=
    let g := packedGrid n
    ∑ k ∈ Finset.range (n+1), if packedValue g n (n-k) 0 then (10 : ℤ)^(n-k) else 0

  -- The kernel checks the transition between every pair of listed layers.
  let certificate : Array (Array ℕ) := #[
    #[1],
    #[2, 3],
    #[4, 6, 7],
    #[9, 12, 14, 15],
    #[18, 27, 28, 30, 31],
    #[36, 48, 57, 60, 62, 63],
    #[75, 111, 118, 123, 124, 126, 127],
    #[145, 194, 224, 240, 249, 252, 254, 255],
    #[300, 444, 479, 495, 502, 507, 508, 510, 511],
    #[579, 779, 908, 966, 992, 1008, 1017, 1020, 1022, 1023],
    #[1213, 1784, 1905, 1979, 2015, 2031, 2038, 2043, 2044, 2046, 2047],
    #[2334, 3127, 3623, 3857, 3979, 4038, 4064, 4080, 4089, 4092, 4094, 4095],
    #[4804, 7106, 7657, 7916, 8048, 8124, 8159, 8175, 8182, 8187, 8188, 8190, 8191],
    #[9273, 12476, 14558, 15431, 15911, 16147, 16268, 16326, 16352, 16368, 16377, 16380, 16382, 16383],
    #[19410, 28571, 30468, 31738, 32219, 32488, 32633, 32699, 32735, 32751, 32758, 32763, 32764, 32766, 32767],
    #[37348, 50024, 57969, 61698, 63620, 64583, 65063, 65297, 65419, 65478, 65504, 65520, 65529, 65532, 65534, 65535],
    #[76883, 113671, 122526, 126716, 128893, 129976, 130521, 130796, 130928, 131004, 131039, 131055, 131062, 131067, 131068, 131070, 131071],
    #[148393, 199674, 232932, 246811, 254522, 258327, 260230, 261191, 261671, 261907, 262028, 262086, 262112, 262128, 262137, 262140, 262142, 262143],
    #[310532, 457120, 487425, 507840, 515568, 519922, 522104, 523194, 523739, 524008, 524153, 524219, 524255, 524271, 524278, 524283, 524284, 524286, 524287],
    #[597627, 800479, 927742, 987199, 1018063, 1033325, 1040951, 1044758, 1046660, 1047623, 1048103, 1048337, 1048459, 1048518, 1048544, 1048560, 1048569, 1048572, 1048574, 1048575],
    #[1230097, 1818634, 1959964, 2027406, 2062229, 2079616, 2088384, 2092792, 2094969, 2096056, 2096601, 2096876, 2097008, 2097084, 2097119, 2097135, 2097142, 2097147, 2097148, 2097150, 2097151],
    #[2374372, 3194856, 3727353, 3948646, 4072292, 4133247, 4163775, 4179015, 4186678, 4190487, 4192390, 4193351, 4193831, 4194067, 4194188, 4194246, 4194272, 4194288, 4194297, 4194300, 4194302, 4194303],
    #[4968531, 7314127, 7798886, 8126362, 8248985, 8318756, 8353543, 8371098, 8379880, 8384250, 8386424, 8387514, 8388059, 8388328, 8388473, 8388539, 8388575, 8388591, 8388598, 8388603, 8388604, 8388606, 8388607],
    #[9561889, 12807610, 14843696, 15794274, 16288998, 16533215, 16655096, 16716146, 16746631, 16761957, 16769591, 16773398, 16775300, 16776263, 16776743, 16776977, 16777099, 16777158, 16777184, 16777200, 16777209, 16777212, 16777214, 16777215],
    #[19681356, 29098188, 31359183, 32440223, 32996184, 33274112, 33414743, 33484302, 33519416, 33536984, 33545672, 33550072, 33552249, 33553336, 33553881, 33554156, 33554288, 33554364, 33554399, 33554415, 33554422, 33554427, 33554428, 33554430, 33554431],
    #[37990195, 51117875, 59637556, 63176744, 65155111, 66131455, 66619808, 66864608, 66986727, 67047687, 67078311, 67093575, 67101238, 67105047, 67106950, 67107911, 67108391, 67108627, 67108748, 67108806, 67108832, 67108848, 67108857, 67108860, 67108862, 67108863],
    #[79496909, 117026508, 124780739, 130023363, 131985360, 133100064, 133657119, 133937311, 134077464, 134147707, 134182683, 134200218, 134209000, 134213370, 134215544, 134216634, 134217179, 134217448, 134217593, 134217659, 134217695, 134217711, 134217718, 134217723, 134217724, 134217726, 134217727],
    #[152990002, 204921139, 237502268, 252707004, 260620815, 264531407, 266481632, 267458408, 267946983, 268191188, 268313316, 268374374, 268404871, 268420197, 268427831, 268431638, 268433540, 268434503, 268434983, 268435217, 268435339, 268435398, 268435424, 268435440, 268435449, 268435452, 268435454, 268435455],
    #[314902220, 465569484, 501743827, 519044939, 527941108, 532385840, 534635871, 535749143, 536310104, 536590475, 536730715, 536800792, 536835896, 536853464, 536862152, 536866552, 536868729, 536869816, 536870361, 536870636, 536870768, 536870844, 536870879, 536870895, 536870902, 536870907, 536870908, 536870910, 536870911],
    #[607844659, 817887539, 954203940, 1010827296, 1042485251, 1058103183, 1065916544, 1069833440, 1071787559, 1072764708, 1073253284, 1073497575, 1073619703, 1073680647, 1073711271, 1073726535, 1073734198, 1073738007, 1073739910, 1073740871, 1073741351, 1073741587, 1073741708, 1073741766, 1073741792, 1073741808, 1073741817, 1073741820, 1073741822, 1073741823],
    #[1271953101, 1872426700, 1996488923, 2080374783, 2111766524, 2129600632, 2138514303, 2142997279, 2145240536, 2146362075, 2146922779, 2147203224, 2147343387, 2147413627, 2147448603, 2147466138, 2147474920, 2147479290, 2147481464, 2147482554, 2147483099, 2147483368, 2147483513, 2147483579, 2147483615, 2147483631, 2147483638, 2147483643, 2147483644, 2147483646, 2147483647],
    #[2447845682, 3278735667, 3800039168, 4043309272, 4169932923, 4232503219, 4263705752, 4279333096, 4287150119, 4291058724, 4293013092, 4293990247, 4294478820, 4294723029, 4294845156, 4294906214, 4294936711, 4294952037, 4294959671, 4294963478, 4294965380, 4294966343, 4294966823, 4294967057, 4294967179, 4294967238, 4294967264, 4294967280, 4294967289, 4294967292, 4294967294, 4294967295],
    #[5038429900, 7449114316, 8027898111, 8304721799, 8447057684, 8518172676, 8554173255, 8571987727, 8580962264, 8585448411, 8587691419, 8588812824, 8589373787, 8589654154, 8589794395, 8589864472, 8589899576, 8589917144, 8589925832, 8589930232, 8589932409, 8589933496, 8589934041, 8589934316, 8589934448, 8589934524, 8589934559, 8589934575, 8589934582, 8589934587, 8589934588, 8589934590, 8589934591],
    #[9725511987, 13086198067, 15267266308, 16173236344, 16679764203, 16929652731, 17054665912, 17117334256, 17148601127, 17164235172, 17172052068, 17175960807, 17177914916, 17178892068, 17179380644, 17179624935, 17179747063, 17179808007, 17179838631, 17179853895, 17179861558, 17179865367, 17179867270, 17179868231, 17179868711, 17179868947, 17179869068, 17179869126, 17179869152, 17179869168, 17179869177, 17179869180, 17179869182, 17179869183],
    #[20351252173, 29958829772, 31943819515, 33285996423, 33788264260, 34073608356, 34216227095, 34287958575, 34323848280, 34341793435, 34350765851, 34355252120, 34357495259, 34358616795, 34359177499, 34359457944, 34359598107, 34359668347, 34359703323, 34359720858, 34359729640, 34359734010, 34359736184, 34359737274, 34359737819, 34359738088, 34359738233, 34359738299, 34359738335, 34359738351, 34359738358, 34359738363, 34359738364, 34359738366, 34359738367],
    #[39165536562, 52459768115, 60800630528, 64692944952, 66718924859, 67720052251, 68219293376, 68469330368, 68594403719, 68656940132, 68688208484, 68703842663, 68711659684, 68715568165, 68717522532, 68718499687, 68718988260, 68719232469, 68719354596, 68719415654, 68719446151, 68719461477, 68719469111, 68719472918, 68719474820, 68719475783, 68719476263, 68719476497, 68719476619, 68719476678, 68719476704, 68719476720, 68719476729, 68719476732, 68719476734, 68719476735],
    #[80614872780, 119185831628, 128446365951, 132875550663, 135152926676, 136290763236, 136866766911, 137151801023, 137295394360, 137367174043, 137403063707, 137421008408, 137429980955, 137434467290, 137436710299, 137437831704, 137438392667, 137438673034, 137438813275, 137438883352, 137438918456, 137438936024, 137438944712, 137438949112, 137438951289, 137438952376, 137438952921, 137438953196, 137438953328, 137438953404, 137438953439, 137438953455, 137438953462, 137438953467, 137438953468, 137438953470, 137438953471],
    #[155608189235, 209379166515, 244276264772, 258771779768, 266876223883, 270874443275, 272874667972, 273877342552, 274377613783, 274627760228, 274752833636, 274815370471, 274846638820, 274862272868, 274870089828, 274873998567, 274875952676, 274876929828, 274877418404, 274877662695, 274877784823, 274877845767, 274877876391, 274877891655, 274877899318, 274877903127, 274877905030, 274877905991, 274877906471, 274877906707, 274877906828, 274877906886, 274877906912, 274877906928, 274877906937, 274877906940, 274877906942, 274877906943]
  ]


  let layer (t : ℕ) : Array ℕ := certificate[t]?.getD #[]

  have certificate_step (t : ℕ) (ht : t < 37) :
      packedStep t (layer t) = layer (t+1) := by
    interval_cases t <;> (try simp (config := { zetaDelta := true }) only; decide)

  have grid_eq_layer (t : ℕ) (ht : t < 38) : packedGrid t = layer t := by
    induction t with
    | zero =>
      simp (config := { zetaDelta := true }) only
      decide
    | succ t ih =>
      rw [packedGrid_succ, ih (by omega), certificate_step t (by omega)]

  have seqPacked_eval (t : ℕ) (ht : t < 38) :
      seqPacked t =
        (∑ k ∈ Finset.range (t+1), if packedValue (layer t) t (t-k) 0 then (10 : ℤ)^(t-k) else 0) := by
    dsimp only [seqPacked]
    rw [grid_eq_layer t ht]


  have sequence_sound (n : ℕ) : seqPacked n = a n := by
    simp only [seqPacked, a]
    apply Finset.sum_congr rfl
    intro k hk
    have hkn : k ≤ n := by simp at hk; omega
    have heq : cell 541 n (↑k - ↑n) 0 = cell 541 n (↑(n-k)) 0 := by
      rw [show (k : ℤ) - n = -(↑(n-k) : ℤ) by omega, reflectX]
    simp only [packed_sound, Nat.cast_zero, heq]
  have evalInitial (n : ℕ) (hn : n < 38) : a n = initialValues[n]?.getD 0 := by
    rw [← sequence_sound, seqPacked_eval n hn]
    interval_cases n <;> (try simp (config := { zetaDelta := true }) only; decide)
  constructor
  · intro n hn
    rw [evalInitial n (by omega)]
    interval_cases n <;> norm_num [initialValues]
  · intro n hn hn'
    rw [evalInitial n hn', evalInitial (n-4) (by omega), evalInitial (n-8) (by omega)]
    interval_cases n <;> (try simp (config := { zetaDelta := true }) only; decide)

end

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a282984.main := by
  intro fixed travelling
  have recInt (n : ℕ) (hn : 34 ≤ n) :
      a n = 10001 * a (n-4) - 10000 * a (n-8) := by
    by_cases h : 38 ≤ n
    · exact recurrence_late fixed travelling n h
    · exact finiteData.2 n hn (by omega)
  have recRat (n : ℕ) (hn : 34 ≤ n) :
      (a n : ℚ) = 10001 * a (n-4) - 10000 * a (n-8) := by
    exact_mod_cast recInt n hn
  exact ⟨recRat, rule541_generatingFunction _ finiteData.1 recRat⟩


end OMA.R_oeis_a282984_R1

namespace A282985Aux
open OMA.S_oeis_a282984

/-- Boolean form of the local rule 541. -/
def rb (c l r u d : Bool) : Bool :=
  Nat.testBit 541 (c.toNat + 2 * (l.toNat + r.toNat + u.toNat + d.toNat))

lemma cell_succ (t : ℕ) (i j : ℤ) : cell 541 (t + 1) i j =
    rb (cell 541 t i j) (cell 541 t (i + 1) j) (cell 541 t (i - 1) j) (cell 541 t i (j + 1))
      (cell 541 t i (j - 1)) := rfl

/-- One step of the automaton on a 161 x 161 window packed into one natural number
(bit `j * 161 + i` is the cell `(i - 80, j - 80)`). -/
def stepG (g : ℕ) : ℕ :=
  let l := g >>> 1
  let r := g <<< 1
  let u := g >>> 161
  let d := g <<< 161
  let a := l ^^^ r
  let b := l &&& r
  let c2 := u ^^^ d
  let d2 := u &&& d
  let p0 := a ^^^ c2
  let k := a &&& c2
  let s1 := (b ^^^ d2) ^^^ k
  let q := b &&& d2
  let h3 := p0 &&& s1
  let h1 := p0 ^^^ h3
  (g &&& (h1 ||| q)) ^^^ ((2 ^ 25921 - 1) ^^^ (g ||| (h3 ||| q)))

lemma rb_formula : ∀ c l r u d : Bool,
    ((c && ((((l ^^ r) ^^ (u ^^ d)) ^^ (((l ^^ r) ^^ (u ^^ d)) && (((l && r) ^^ (u && d)) ^^
      ((l ^^ r) && (u ^^ d))))) || ((l && r) && (u && d)))) ^^
      (true ^^ (c || ((((l ^^ r) ^^ (u ^^ d)) && (((l && r) ^^ (u && d)) ^^
      ((l ^^ r) && (u ^^ d)))) || ((l && r) && (u && d)))))) = rb c l r u d := by
  decide

lemma stepG_testBit (g k : ℕ) (h1 : 161 ≤ k) (h2 : k < 25921) :
    (stepG g).testBit k = rb (g.testBit k) (g.testBit (k + 1)) (g.testBit (k - 1))
      (g.testBit (k + 161)) (g.testBit (k - 161)) := by
  have hl : (g >>> 1).testBit k = g.testBit (k + 1) := by
    rw [Nat.testBit_shiftRight, Nat.add_comm]
  have hr : (g <<< 1).testBit k = g.testBit (k - 1) := by
    rw [Nat.testBit_shiftLeft]
    have : decide (k ≥ 1) = true := by simp; omega
    rw [this]; rfl
  have hu : (g >>> 161).testBit k = g.testBit (k + 161) := by
    rw [Nat.testBit_shiftRight, Nat.add_comm]
  have hd : (g <<< 161).testBit k = g.testBit (k - 161) := by
    rw [Nat.testBit_shiftLeft]
    have : decide (k ≥ 161) = true := by simp; omega
    rw [this]; rfl
  have hm : (2 ^ 25921 - 1).testBit k = true := by
    rw [Nat.testBit_two_pow_sub_one]; simpa using h2
  simp only [stepG, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or, hl, hr, hu, hd, hm]
  exact rb_formula _ _ _ _ _

/-- The packed configuration after `t` steps. -/
def sim : ℕ → ℕ
  | 0 => 2 ^ 12960
  | t + 1 => stepG (sim t)

lemma sim_spec : ∀ (t i j : ℕ), t ≤ i → i + t < 161 → t ≤ j → j + t < 161 →
    cell 541 t ((i : ℤ) - 80) ((j : ℤ) - 80) = (sim t).testBit (j * 161 + i)
  | 0, i, j, _, hi, _, hj => by
      simp only [cell, sim, Nat.testBit_two_pow]
      rw [decide_eq_decide]
      omega
  | t + 1, i, j, h1, h2, h3, h4 => by
      have a0 := sim_spec t i j (by omega) (by omega) (by omega) (by omega)
      have a1 := sim_spec t (i + 1) j (by omega) (by omega) (by omega) (by omega)
      have a2 := sim_spec t (i - 1) j (by omega) (by omega) (by omega) (by omega)
      have a3 := sim_spec t i (j + 1) (by omega) (by omega) (by omega) (by omega)
      have a4 := sim_spec t i (j - 1) (by omega) (by omega) (by omega) (by omega)
      have e1 : ((i + 1 : ℕ) : ℤ) - 80 = (i : ℤ) - 80 + 1 := by omega
      have e2 : ((i - 1 : ℕ) : ℤ) - 80 = (i : ℤ) - 80 - 1 := by omega
      have e3 : ((j + 1 : ℕ) : ℤ) - 80 = (j : ℤ) - 80 + 1 := by omega
      have e4 : ((j - 1 : ℕ) : ℤ) - 80 = (j : ℤ) - 80 - 1 := by omega
      rw [e1] at a1; rw [e2] at a2; rw [e3] at a3; rw [e4] at a4
      have k1 : j * 161 + i + 1 = j * 161 + (i + 1) := by omega
      have k2 : j * 161 + i - 1 = j * 161 + (i - 1) := by omega
      have k3 : j * 161 + i + 161 = (j + 1) * 161 + i := by omega
      have k4 : j * 161 + i - 161 = (j - 1) * 161 + i := by omega
      rw [cell_succ, a0, a1, a2, a3, a4]
      show _ = (stepG (sim t)).testBit (j * 161 + i)
      rw [stepG_testBit _ _ (by omega) (by omega), k1, k2, k3, k4]

/-- Outside the diamond `|i| + |j| ≤ t`. -/
def out (t : ℕ) (i j : ℤ) : Prop :=
  (t : ℤ) < i + j ∨ (t : ℤ) < i - j ∨ (t : ℤ) < -i + j ∨ (t : ℤ) < -i - j

lemma cell_zero_off (a b : ℤ) (h : out 0 a b) : cell 541 0 a b = false := by
  simp only [cell]
  rw [decide_eq_false_iff_not]
  rintro ⟨rfl, rfl⟩
  simp [out] at h

/-- The background is ON from step 1 on. -/
lemma bg_on : ∀ (t : ℕ) (i j : ℤ), out (t + 1) i j → cell 541 (t + 1) i j = true
  | 0, i, j, h => by
      have h' : (1 : ℤ) < i + j ∨ (1 : ℤ) < i - j ∨ (1 : ℤ) < -i + j ∨ (1 : ℤ) < -i - j := by
        simpa [out] using h
      rw [cell_succ, cell_zero_off i j (by simp only [out]; omega),
        cell_zero_off (i + 1) j (by simp only [out]; omega),
        cell_zero_off (i - 1) j (by simp only [out]; omega),
        cell_zero_off i (j + 1) (by simp only [out]; omega),
        cell_zero_off i (j - 1) (by simp only [out]; omega)]
      decide
  | t + 1, i, j, h => by
      have h' : ((t : ℤ) + 1 + 1 < i + j ∨ (t : ℤ) + 1 + 1 < i - j ∨ (t : ℤ) + 1 + 1 < -i + j ∨
          (t : ℤ) + 1 + 1 < -i - j) := by
        simpa [out] using h
      rw [cell_succ, bg_on t i j (by simp only [out]; push_cast; omega),
        bg_on t (i + 1) j (by simp only [out]; push_cast; omega),
        bg_on t (i - 1) j (by simp only [out]; push_cast; omega),
        bg_on t i (j + 1) (by simp only [out]; push_cast; omega),
        bg_on t i (j - 1) (by simp only [out]; push_cast; omega)]
      decide

set_option maxRecDepth 100000 in
/-- Finite check (kernel evaluation of the packed simulator): the configuration at step 37,
shifted by 4, agrees with the configuration at step 33 on the part of the cone
`x - |y| ≥ 9` inside the diamond (`x = i + 9`, `y = j - 12`). -/
lemma tip_check : ∀ i < 25, ∀ j < 25, j ≤ i + 12 → 12 ≤ i + j →
    (sim 37).testBit ((j + 68) * 161 + (i + 93)) = (sim 33).testBit ((j + 68) * 161 + (i + 89)) := by
  decide +kernel

lemma tip_base (x y : ℤ) (h1 : 9 ≤ x - y) (h2 : 9 ≤ x + y) :
    cell 541 37 (x + 4) y = cell 541 33 x y := by
  by_cases hout : 33 < x + y ∨ 33 < x - y
  · have b1 : cell 541 37 (x + 4) y = true :=
      bg_on 36 (x + 4) y (by simp only [out]; push_cast; omega)
    have b2 : cell 541 33 x y = true :=
      bg_on 32 x y (by simp only [out]; push_cast; omega)
    rw [b1, b2]
  · have hA : x + y ≤ 33 := by omega
    have hB : x - y ≤ 33 := by omega
    obtain ⟨i, hi⟩ : ∃ i : ℕ, (i : ℤ) = x - 9 := ⟨(x - 9).toNat, by omega⟩
    obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = y + 12 := ⟨(y + 12).toNat, by omega⟩
    have hx : x + 4 = ((i + 93 : ℕ) : ℤ) - 80 := by push_cast; omega
    have hx' : x = ((i + 89 : ℕ) : ℤ) - 80 := by push_cast; omega
    have hy : y = ((j + 68 : ℕ) : ℤ) - 80 := by push_cast; omega
    have s1 := sim_spec 37 (i + 93) (j + 68) (by omega) (by omega) (by omega) (by omega)
    have s2 := sim_spec 33 (i + 89) (j + 68) (by omega) (by omega) (by omega) (by omega)
    rw [← hx, ← hy] at s1
    rw [← hx', ← hy] at s2
    rw [s1, s2]
    exact tip_check i (by omega) j (by omega) (by omega) (by omega)

/-- Front autonomy: on the cone `x - |y| ≥ t - 24` moving right at speed 1, the configuration
is periodic with period 4 in the comoving frame, for every `t ≥ 33`. -/
theorem tip : ∀ (n : ℕ) (x y : ℤ), (n : ℤ) + 9 ≤ x - y → (n : ℤ) + 9 ≤ x + y →
    cell 541 (n + 37) (x + 4) y = cell 541 (n + 33) x y
  | 0, x, y, h1, h2 => by
      have h1' : 9 ≤ x - y := by omega
      have h2' : 9 ≤ x + y := by omega
      exact tip_base x y h1' h2'
  | n + 1, x, y, h1, h2 => by
      have a0 := tip n x y (by omega) (by omega)
      have a1 := tip n (x + 1) y (by omega) (by omega)
      have a2 := tip n (x - 1) y (by omega) (by omega)
      have a3 := tip n x (y + 1) (by omega) (by omega)
      have a4 := tip n x (y - 1) (by omega) (by omega)
      have e1 : x + 1 + 4 = x + 4 + 1 := by ring
      have e2 : x - 1 + 4 = x + 4 - 1 := by ring
      rw [e1] at a1
      rw [e2] at a2
      have k1 : n + 1 + 37 = n + 37 + 1 := by omega
      have k2 : n + 1 + 33 = n + 33 + 1 := by omega
      rw [k1, k2, cell_succ (n + 37) (x + 4) y, cell_succ (n + 33) x y, a0, a1, a2, a3, a4]

/-- Consequence for the x-axis: the last 25 digits of the axis word repeat with period 4. -/
theorem axis_tip (t : ℕ) (x : ℤ) (ht : 33 ≤ t) (hx : (t : ℤ) - 24 ≤ x) :
    cell 541 (t + 4) (x + 4) 0 = cell 541 t x 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 33 := ⟨t - 33, by omega⟩
  have h := tip n x 0 (by push_cast at hx; omega) (by push_cast at hx; omega)
  have k : n + 33 + 4 = n + 37 := by omega
  rw [k]
  exact h

/-- The two axis identities reported (unproved) for the sibling A282984, stated for the right half-axis. -/
def AxisH1 : Prop := ∀ t : ℕ, 30 ≤ t → ∀ k : ℕ, k < 14 → cell 541 (t + 4) (k : ℤ) 0 = cell 541 t (k : ℤ) 0
def AxisH2 : Prop := ∀ t : ℕ, 30 ≤ t → ∀ x : ℕ, 10 ≤ x → x ≤ t →
  cell 541 (t + 4) ((x : ℤ) + 4) 0 = cell 541 t (x : ℤ) 0
/-- `AxisH2` restricted to the part of the axis that the front theorem `axis_tip` does not cover. -/
def AxisH2mid : Prop := ∀ t : ℕ, 33 ≤ t → ∀ x : ℕ, 10 ≤ x → x + 24 < t →
  cell 541 (t + 4) ((x : ℤ) + 4) 0 = cell 541 t (x : ℤ) 0

lemma h2_small : ∀ s < 3, ∀ x < 33, 10 ≤ x → x ≤ s + 30 →
    (sim (s + 34)).testBit (12960 + (x + 4)) = (sim (s + 30)).testBit (12960 + x) := by
  decide +kernel

lemma axisH2_of_mid (H : AxisH2mid) : AxisH2 := by
  unfold AxisH2
  unfold AxisH2mid at H
  intro t ht x hx hxt
  by_cases h33 : 33 ≤ t
  · by_cases hm : x + 24 < t
    · exact H t h33 x hx hm
    · exact axis_tip t (x : ℤ) h33 (by omega)
  · obtain ⟨s, rfl⟩ : ∃ s, t = s + 30 := ⟨t - 30, by omega⟩
    have hs : s < 3 := by omega
    have c1 := sim_spec (s + 30 + 4) (x + 4 + 80) 80 (by omega) (by omega) (by omega) (by omega)
    have c2 := sim_spec (s + 30) (x + 80) 80 (by omega) (by omega) (by omega) (by omega)
    have e1 : ((x + 4 + 80 : ℕ) : ℤ) - 80 = (x : ℤ) + 4 := by push_cast; ring
    have e2 : ((x + 80 : ℕ) : ℤ) - 80 = (x : ℤ) := by push_cast; ring
    have e0 : ((80 : ℕ) : ℤ) - 80 = 0 := by norm_num
    rw [e1, e0] at c1
    rw [e2, e0] at c2
    rw [c1, c2]
    have k := h2_small s hs x (by omega) hx (by omega)
    have i1 : 80 * 161 + (x + 4 + 80) = 12960 + (x + 4) := by omega
    have i2 : 80 * 161 + (x + 80) = 12960 + x := by omega
    have i3 : s + 30 + 4 = s + 34 := by omega
    rw [i1, i2, i3]
    exact k

/-! ### Reduction of the axis identities to three corner conditions -/

lemma rb_lr : ∀ c l r u d : Bool, rb c l r u d = rb c r l u d := by decide
lemma rb_ud : ∀ c l r u d : Bool, rb c l r u d = rb c l r d u := by decide
lemma rb_sw : ∀ c l r u d : Bool, rb c l r u d = rb c u d l r := by decide

lemma cell_neg_x : ∀ (t : ℕ) (i j : ℤ), cell 541 t (-i) j = cell 541 t i j
  | 0, i, j => by
      simp only [cell]
      rw [decide_eq_decide]
      omega
  | t + 1, i, j => by
      rw [cell_succ t (-i) j, cell_succ t i j, cell_neg_x t i j,
        show -i + 1 = -(i - 1) by ring, show -i - 1 = -(i + 1) by ring,
        cell_neg_x t (i - 1) j, cell_neg_x t (i + 1) j, cell_neg_x t i (j + 1),
        cell_neg_x t i (j - 1)]
      exact rb_lr _ _ _ _ _

lemma cell_neg_y : ∀ (t : ℕ) (i j : ℤ), cell 541 t i (-j) = cell 541 t i j
  | 0, i, j => by
      simp only [cell]
      rw [decide_eq_decide]
      omega
  | t + 1, i, j => by
      rw [cell_succ t i (-j), cell_succ t i j, cell_neg_y t i j,
        show -j + 1 = -(j - 1) by ring, show -j - 1 = -(j + 1) by ring,
        cell_neg_y t i (j - 1), cell_neg_y t i (j + 1), cell_neg_y t (i + 1) j,
        cell_neg_y t (i - 1) j]
      exact rb_ud _ _ _ _ _

lemma cell_swap : ∀ (t : ℕ) (i j : ℤ), cell 541 t i j = cell 541 t j i
  | 0, i, j => by
      simp only [cell]
      rw [decide_eq_decide]
      omega
  | t + 1, i, j => by
      rw [cell_succ t i j, cell_succ t j i, cell_swap t i j, cell_swap t (i + 1) j,
        cell_swap t (i - 1) j, cell_swap t i (j + 1), cell_swap t i (j - 1)]
      exact rb_sw _ _ _ _ _

lemma succ_row0 (t : ℕ) (x : ℤ) : cell 541 (t + 1) x 0 =
    rb (cell 541 t x 0) (cell 541 t (x + 1) 0) (cell 541 t (x - 1) 0) (cell 541 t x 1)
      (cell 541 t x 1) := by
  rw [cell_succ, show (0 : ℤ) + 1 = 1 by norm_num, show (0 : ℤ) - 1 = -1 by norm_num,
    cell_neg_y t x 1]

lemma succ_row1 (t : ℕ) (x : ℤ) : cell 541 (t + 1) x 1 =
    rb (cell 541 t x 1) (cell 541 t (x + 1) 1) (cell 541 t (x - 1) 1) (cell 541 t x 2)
      (cell 541 t x 0) := by
  rw [cell_succ, show (1 : ℤ) + 1 = 2 by norm_num, show (1 : ℤ) - 1 = 0 by norm_num]

lemma succ_row2 (t : ℕ) (x : ℤ) : cell 541 (t + 1) x 2 =
    rb (cell 541 t x 2) (cell 541 t (x + 1) 2) (cell 541 t (x - 1) 2) (cell 541 t x 3)
      (cell 541 t x 1) := by
  rw [cell_succ, show (2 : ℤ) + 1 = 3 by norm_num, show (2 : ℤ) - 1 = 1 by norm_num]

lemma succ_row3 (t : ℕ) (x : ℤ) : cell 541 (t + 1) x 3 =
    rb (cell 541 t x 3) (cell 541 t (x + 1) 3) (cell 541 t (x - 1) 3) (cell 541 t x 4)
      (cell 541 t x 2) := by
  rw [cell_succ, show (3 : ℤ) + 1 = 4 by norm_num, show (3 : ℤ) - 1 = 2 by norm_num]

lemma succ_00 (t : ℕ) : cell 541 (t + 1) 0 0 =
    rb (cell 541 t 0 0) (cell 541 t 1 0) (cell 541 t 1 0) (cell 541 t 0 1) (cell 541 t 0 1) := by
  rw [succ_row0, show (0 : ℤ) + 1 = 1 by norm_num, show (0 : ℤ) - 1 = -1 by norm_num,
    cell_neg_x t 1 0]

lemma succ_01 (t : ℕ) : cell 541 (t + 1) 0 1 =
    rb (cell 541 t 0 1) (cell 541 t 1 1) (cell 541 t 1 1) (cell 541 t 2 0) (cell 541 t 0 0) := by
  rw [succ_row1, show (0 : ℤ) + 1 = 1 by norm_num, show (0 : ℤ) - 1 = -1 by norm_num,
    cell_neg_x t 1 1, cell_swap t 0 2]

lemma succ_11 (t : ℕ) : cell 541 (t + 1) 1 1 =
    rb (cell 541 t 1 1) (cell 541 t 2 1) (cell 541 t 0 1) (cell 541 t 2 1) (cell 541 t 1 0) := by
  rw [succ_row1, show (1 : ℤ) + 1 = 2 by norm_num, show (1 : ℤ) - 1 = 0 by norm_num,
    cell_swap t 1 2]

/-- The three corner conditions. -/
def C_i : Prop := ∀ t : ℕ, 30 ≤ t → t % 2 = 1 →
  ¬ (cell 541 t 7 2 = true ∧ cell 541 t 8 3 = true)
def C_ii : Prop := ∀ t : ℕ, 30 ≤ t → t % 2 = 1 → cell 541 t 11 3 = false
def C_iii : Prop := ∀ t : ℕ, 30 ≤ t → t % 2 = 0 →
  (cell 541 t 11 3 = true ∨ cell 541 t 12 4 = true)

/-! The period-4 pattern of rows 0..3 (argument `r = t % 4`). -/
def r1 (x : ℕ) : Bool := if x < 8 then decide (2 ≤ x % 4) else decide (x ≠ 8 ∧ x % 4 ≠ 3)
def q0 (x : ℕ) : Bool := if x < 11 then r1 x else decide (x % 2 = 0)
def P0 (r x : ℕ) : Bool :=
  if r = 0 then q0 x else if r = 1 then !(r1 x)
  else if r = 2 then (if x = 0 then true else r1 x) else (if x = 0 then false else !(q0 x))
def P1 (r x : ℕ) : Bool := (r1 x != decide (r % 2 = 1))
def p2 (r : ℕ) : Bool := decide (r % 2 = 1)
def p3 (r : ℕ) : Bool := decide (r % 2 = 0)

lemma r1_congr (a b : ℕ) (ha : 12 ≤ a) (hb : 12 ≤ b) (e : a % 4 = b % 4) : r1 a = r1 b := by
  have h1 : ¬ a < 8 := by omega
  have h2 : ¬ b < 8 := by omega
  unfold r1
  rw [if_neg h1, if_neg h2, decide_eq_decide]
  omega

lemma q0_congr (a b : ℕ) (ha : 12 ≤ a) (hb : 12 ≤ b) (e : a % 4 = b % 4) : q0 a = q0 b := by
  have h1 : ¬ a < 11 := by omega
  have h2 : ¬ b < 11 := by omega
  unfold q0
  rw [if_neg h1, if_neg h2, decide_eq_decide]
  omega

lemma P0_congr (r a b : ℕ) (ha : 12 ≤ a) (hb : 12 ≤ b) (e : a % 4 = b % 4) :
    P0 r a = P0 r b := by
  have h1 : ¬ a = 0 := by omega
  have h2 : ¬ b = 0 := by omega
  unfold P0
  rw [r1_congr a b ha hb e, q0_congr a b ha hb e]
  simp only [if_neg h1, if_neg h2]

lemma P1_congr (r a b : ℕ) (ha : 12 ≤ a) (hb : 12 ≤ b) (e : a % 4 = b % 4) :
    P1 r a = P1 r b := by
  unfold P1
  rw [r1_congr a b ha hb e]

lemma L0z : ∀ r < 4, rb (P0 r 0) (P0 r 1) (P0 r 1) (P1 r 0) (P1 r 0) = P0 ((r + 1) % 4) 0 := by
  decide +kernel
lemma L1z : ∀ r < 4, rb (P1 r 0) (P1 r 1) (P1 r 1) (P0 r 2) (P0 r 0) = P1 ((r + 1) % 4) 0 := by
  decide +kernel
lemma L1o : ∀ r < 4, rb (P1 r 1) (P1 r 2) (P1 r 0) (P1 r 2) (P0 r 1) = P1 ((r + 1) % 4) 1 := by
  decide +kernel
lemma L0 : ∀ r < 4, ∀ x < 18, 1 ≤ x →
    rb (P0 r x) (P0 r (x + 1)) (P0 r (x - 1)) (P1 r x) (P1 r x) = P0 ((r + 1) % 4) x := by
  decide +kernel
lemma L1a : ∀ r < 4, ∀ x < 18, 8 ≤ x →
    rb (P1 r x) (P1 r (x + 1)) (P1 r (x - 1)) (p2 r) (P0 r x) = P1 ((r + 1) % 4) x := by
  decide +kernel
lemma L1b : ∀ r < 4, ∀ x < 8, 2 ≤ x → ∀ u : Bool,
    rb (P1 r x) (P1 r (x + 1)) (P1 r (x - 1)) u (P0 r x) = P1 ((r + 1) % 4) x := by
  decide +kernel
lemma L2a : ∀ r < 4, ∀ x < 18, 12 ≤ x →
    rb (p2 r) (p2 r) (p2 r) (p3 r) (P1 r x) = p2 ((r + 1) % 4) := by
  decide +kernel
lemma L2b : ∀ r < 4, ∀ x < 11, 9 ≤ x → ∀ u : Bool,
    rb (p2 r) (p2 r) (p2 r) u (P1 r x) = p2 ((r + 1) % 4) := by
  decide +kernel
lemma L2c : ∀ r < 4, ∀ x < 12, 11 ≤ x → ∀ u : Bool, (r % 2 = 1 → u = false) →
    rb (p2 r) (p2 r) (p2 r) u (P1 r x) = p2 ((r + 1) % 4) := by
  decide +kernel
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 2048 in
lemma L2d : ∀ r < 4, ∀ l u : Bool, (r % 2 = 1 → ¬ (l = true ∧ u = true)) →
    rb (p2 r) (p2 r) l u (P1 r 8) = p2 ((r + 1) % 4) := by
  decide +kernel
lemma L3a : ∀ r < 4, ∀ u : Bool, rb (p3 r) (p3 r) (p3 r) u (p2 r) = p3 ((r + 1) % 4) := by
  decide +kernel
lemma L3b : ∀ r < 4, ∀ l u : Bool, (r % 2 = 0 → (l = true ∨ u = true)) → (r % 2 = 1 → l = false) →
    rb (p3 r) (p3 r) l u (p2 r) = p3 ((r + 1) % 4) := by
  decide +kernel
lemma P0_small : ∀ r < 4, ∀ x < 12, 10 ≤ x → P0 r (x + 4) = P0 r x := by
  decide +kernel

lemma G0 (r : ℕ) (hr : r < 4) (x : ℕ) (hx : 1 ≤ x) :
    rb (P0 r x) (P0 r (x + 1)) (P0 r (x - 1)) (P1 r x) (P1 r x) = P0 ((r + 1) % 4) x := by
  by_cases h : x < 18
  · exact L0 r hr x h hx
  · obtain ⟨z, h1, h2, h3⟩ : ∃ z, 13 ≤ z ∧ z < 17 ∧ z % 4 = x % 4 :=
      ⟨13 + (x - 13) % 4, by omega, by omega, by omega⟩
    rw [P0_congr r x z (by omega) (by omega) (by omega),
      P0_congr r (x + 1) (z + 1) (by omega) (by omega) (by omega),
      P0_congr r (x - 1) (z - 1) (by omega) (by omega) (by omega),
      P1_congr r x z (by omega) (by omega) (by omega),
      P0_congr ((r + 1) % 4) x z (by omega) (by omega) (by omega)]
    exact L0 r hr z (by omega) (by omega)

lemma G1a (r : ℕ) (hr : r < 4) (x : ℕ) (hx : 8 ≤ x) :
    rb (P1 r x) (P1 r (x + 1)) (P1 r (x - 1)) (p2 r) (P0 r x) = P1 ((r + 1) % 4) x := by
  by_cases h : x < 18
  · exact L1a r hr x h hx
  · obtain ⟨z, h1, h2, h3⟩ : ∃ z, 13 ≤ z ∧ z < 17 ∧ z % 4 = x % 4 :=
      ⟨13 + (x - 13) % 4, by omega, by omega, by omega⟩
    rw [P1_congr r x z (by omega) (by omega) (by omega),
      P1_congr r (x + 1) (z + 1) (by omega) (by omega) (by omega),
      P1_congr r (x - 1) (z - 1) (by omega) (by omega) (by omega),
      P0_congr r x z (by omega) (by omega) (by omega),
      P1_congr ((r + 1) % 4) x z (by omega) (by omega) (by omega)]
    exact L1a r hr z (by omega) (by omega)

lemma G2a (r : ℕ) (hr : r < 4) (x : ℕ) (hx : 12 ≤ x) :
    rb (p2 r) (p2 r) (p2 r) (p3 r) (P1 r x) = p2 ((r + 1) % 4) := by
  by_cases h : x < 18
  · exact L2a r hr x h hx
  · obtain ⟨z, h1, h2, h3⟩ : ∃ z, 13 ≤ z ∧ z < 17 ∧ z % 4 = x % 4 :=
      ⟨13 + (x - 13) % 4, by omega, by omega, by omega⟩
    rw [P1_congr r x z (by omega) (by omega) (by omega)]
    exact L2a r hr z (by omega) (by omega)

lemma cell_sim0 (t x : ℕ) (h : x + t ≤ 77) :
    cell 541 t (x : ℤ) 0 = (sim t).testBit (80 * 161 + (x + 80)) := by
  have hs := sim_spec t (x + 80) 80 (by omega) (by omega) (by omega) (by omega)
  have e1 : ((x + 80 : ℕ) : ℤ) - 80 = (x : ℤ) := by omega
  have e2 : ((80 : ℕ) : ℤ) - 80 = 0 := by norm_num
  rw [e1, e2] at hs
  exact hs

lemma cell_sim1 (t x : ℕ) (h : x + t ≤ 77) :
    cell 541 t (x : ℤ) 1 = (sim t).testBit (81 * 161 + (x + 80)) := by
  have hs := sim_spec t (x + 80) 81 (by omega) (by omega) (by omega) (by omega)
  have e1 : ((x + 80 : ℕ) : ℤ) - 80 = (x : ℤ) := by omega
  have e2 : ((81 : ℕ) : ℤ) - 80 = 1 := by norm_num
  rw [e1, e2] at hs
  exact hs

lemma cell_sim2 (t x : ℕ) (h : x + t ≤ 77) :
    cell 541 t (x : ℤ) 2 = (sim t).testBit (82 * 161 + (x + 80)) := by
  have hs := sim_spec t (x + 80) 82 (by omega) (by omega) (by omega) (by omega)
  have e1 : ((x + 80 : ℕ) : ℤ) - 80 = (x : ℤ) := by omega
  have e2 : ((82 : ℕ) : ℤ) - 80 = 2 := by norm_num
  rw [e1, e2] at hs
  exact hs

lemma cell_sim3 (t x : ℕ) (h : x + t ≤ 77) :
    cell 541 t (x : ℤ) 3 = (sim t).testBit (83 * 161 + (x + 80)) := by
  have hs := sim_spec t (x + 80) 83 (by omega) (by omega) (by omega) (by omega)
  have e1 : ((x + 80 : ℕ) : ℤ) - 80 = (x : ℤ) := by omega
  have e2 : ((83 : ℕ) : ℤ) - 80 = 3 := by norm_num
  rw [e1, e2] at hs
  exact hs

/-- The pattern of rows 0..3 at column `x` and step `t`. -/
def Pat (t x : ℕ) : Prop :=
  cell 541 t (x : ℤ) 0 = P0 (t % 4) x ∧ cell 541 t (x : ℤ) 1 = P1 (t % 4) x ∧
  (8 ≤ x → cell 541 t (x : ℤ) 2 = p2 (t % 4)) ∧ (12 ≤ x → cell 541 t (x : ℤ) 3 = p3 (t % 4))

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 2048 in
lemma band_check : ∀ s < 4, ∀ d < 3,
    ((sim (s + 34)).testBit (80 * 161 + (s + 13 + d + 80)) = P0 ((s + 34) % 4) (s + 13 + d) ∧
     (sim (s + 34)).testBit (81 * 161 + (s + 13 + d + 80)) = P1 ((s + 34) % 4) (s + 13 + d) ∧
     (sim (s + 34)).testBit (82 * 161 + (s + 13 + d + 80)) = p2 ((s + 34) % 4) ∧
     (sim (s + 34)).testBit (83 * 161 + (s + 13 + d + 80)) = p3 ((s + 34) % 4)) := by
  decide +kernel

lemma inv_check : ∀ x < 14,
    ((sim 34).testBit (80 * 161 + (x + 80)) = P0 (34 % 4) x ∧
     (sim 34).testBit (81 * 161 + (x + 80)) = P1 (34 % 4) x ∧
     (8 ≤ x → (sim 34).testBit (82 * 161 + (x + 80)) = p2 (34 % 4)) ∧
     (12 ≤ x → (sim 34).testBit (83 * 161 + (x + 80)) = p3 (34 % 4))) := by
  decide +kernel

lemma h1_small : ∀ s < 4, ∀ k < 14,
    (sim (s + 34)).testBit (80 * 161 + (k + 80)) = (sim (s + 30)).testBit (80 * 161 + (k + 80)) := by
  decide +kernel

/-- Unconditional: the pattern holds in the band `19 ≤ t - x ≤ 21` behind the tip (front theorem). -/
theorem band : ∀ t : ℕ, 34 ≤ t → ∀ x : ℕ, 12 ≤ x → x + 19 ≤ t → t ≤ x + 21 → Pat t x := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro ht x hx h1 h2
    by_cases hsm : t < 38
    · obtain ⟨s, rfl⟩ : ∃ s, t = s + 34 := ⟨t - 34, by omega⟩
      obtain ⟨d, rfl⟩ : ∃ d, x = s + 13 + d := ⟨x - (s + 13), by omega⟩
      have hc := band_check s (by omega) d (by omega)
      unfold Pat
      rw [cell_sim0 (s + 34) (s + 13 + d) (by omega), cell_sim1 (s + 34) (s + 13 + d) (by omega),
        cell_sim2 (s + 34) (s + 13 + d) (by omega), cell_sim3 (s + 34) (s + 13 + d) (by omega)]
      exact ⟨hc.1, hc.2.1, fun _ => hc.2.2.1, fun _ => hc.2.2.2⟩
    · obtain ⟨n, rfl⟩ : ∃ n, t = n + 37 := ⟨t - 37, by omega⟩
      obtain ⟨z, rfl⟩ : ∃ z, x = z + 4 := ⟨x - 4, by omega⟩
      have hp := ih (n + 33) (by omega) (by omega) z (by omega) (by omega) (by omega)
      unfold Pat at hp
      have t0 := tip n (z : ℤ) 0 (by omega) (by omega)
      have t1 := tip n (z : ℤ) 1 (by omega) (by omega)
      have t2 := tip n (z : ℤ) 2 (by omega) (by omega)
      have t3 := tip n (z : ℤ) 3 (by omega) (by omega)
      have ez : ((z + 4 : ℕ) : ℤ) = (z : ℤ) + 4 := by omega
      have em : (n + 37) % 4 = (n + 33) % 4 := by omega
      unfold Pat
      rw [ez, t0, t1, t2, t3, em,
        P0_congr ((n + 33) % 4) (z + 4) z (by omega) (by omega) (by omega),
        P1_congr ((n + 33) % 4) (z + 4) z (by omega) (by omega) (by omega)]
      exact ⟨hp.1, hp.2.1, fun _ => hp.2.2.1 (by omega), fun _ => hp.2.2.2 (by omega)⟩

/-- Under the corner conditions the pattern holds on rows 0..3 for all `x ≤ t - 21`. -/
theorem inv (hi : C_i) (hii : C_ii) (hiii : C_iii) :
    ∀ t : ℕ, 34 ≤ t → ∀ x : ℕ, x + 21 ≤ t → Pat t x := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    intro x hx
    unfold Pat
    rw [cell_sim0 34 x (by omega), cell_sim1 34 x (by omega), cell_sim2 34 x (by omega),
      cell_sim3 34 x (by omega)]
    exact inv_check x (by omega)
  | succ t ht ih =>
    have K : ∀ x : ℕ, x + 19 ≤ t → Pat t x := by
      intro x hx
      by_cases h : x + 21 ≤ t
      · exact ih x h
      · exact band t ht x (by omega) hx (by omega)
    have hr : t % 4 < 4 := Nat.mod_lt _ (by norm_num)
    have er : (t + 1) % 4 = (t % 4 + 1) % 4 := by omega
    intro x hx
    have kc := K x (by omega)
    have kr := K (x + 1) (by omega)
    unfold Pat at kc kr
    have e1 : (x : ℤ) + 1 = ((x + 1 : ℕ) : ℤ) := by omega
    unfold Pat
    rw [er]
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- row 0
      by_cases hx0 : x = 0
      · subst hx0
        have k1 := K 1 (by omega)
        unfold Pat at k1
        rw [Nat.cast_zero] at kc
        rw [Nat.cast_one] at k1
        rw [Nat.cast_zero, succ_00, kc.1, k1.1, kc.2.1]
        exact L0z (t % 4) hr
      · have kl := K (x - 1) (by omega)
        unfold Pat at kl
        have e2 : (x : ℤ) - 1 = ((x - 1 : ℕ) : ℤ) := by omega
        rw [succ_row0, e1, e2, kc.1, kr.1, kl.1, kc.2.1]
        exact G0 (t % 4) hr x (by omega)
    · -- row 1
      by_cases hx0 : x = 0
      · subst hx0
        have k1 := K 1 (by omega)
        have k2 := K 2 (by omega)
        unfold Pat at k1 k2
        rw [Nat.cast_zero] at kc
        rw [Nat.cast_one] at k1
        rw [Nat.cast_ofNat] at k2
        rw [Nat.cast_zero, succ_01, kc.2.1, k1.2.1, k2.1, kc.1]
        exact L1z (t % 4) hr
      · by_cases hx1 : x = 1
        · subst hx1
          have k0 := K 0 (by omega)
          have k2 := K 2 (by omega)
          unfold Pat at k0 k2
          rw [Nat.cast_zero] at k0
          rw [Nat.cast_one] at kc
          rw [Nat.cast_ofNat] at k2
          rw [Nat.cast_one, succ_11, kc.2.1, k2.2.1, k0.2.1, kc.1]
          exact L1o (t % 4) hr
        · have kl := K (x - 1) (by omega)
          unfold Pat at kl
          have e2 : (x : ℤ) - 1 = ((x - 1 : ℕ) : ℤ) := by omega
          rw [succ_row1, e1, e2, kc.2.1, kr.2.1, kl.2.1, kc.1]
          by_cases h8 : 8 ≤ x
          · rw [kc.2.2.1 h8]
            exact G1a (t % 4) hr x h8
          · exact L1b (t % 4) hr x (by omega) (by omega) _
    · -- row 2
      intro h8
      have kl := K (x - 1) (by omega)
      unfold Pat at kl
      have e2 : (x : ℤ) - 1 = ((x - 1 : ℕ) : ℤ) := by omega
      rw [succ_row2, e1, e2, kc.2.2.1 h8, kr.2.2.1 (by omega), kc.2.1]
      by_cases hx8 : x = 8
      · have h7 : cell 541 t ((x - 1 : ℕ) : ℤ) 2 = cell 541 t 7 2 := by subst hx8; simp
        have h83 : cell 541 t (x : ℤ) 3 = cell 541 t 8 3 := by subst hx8; simp
        have hP : P1 (t % 4) x = P1 (t % 4) 8 := by rw [hx8]
        rw [hP]
        exact L2d (t % 4) hr _ _
          (fun h => by rw [h7, h83]; exact hi t (by omega) (by omega))
      · rw [kl.2.2.1 (by omega)]
        by_cases h12 : 12 ≤ x
        · rw [kc.2.2.2 h12]
          exact G2a (t % 4) hr x h12
        · by_cases hx11 : x = 11
          · have h11 : cell 541 t (x : ℤ) 3 = cell 541 t 11 3 := by subst hx11; simp
            exact L2c (t % 4) hr x (by omega) (by omega) _
              (fun h => by rw [h11]; exact hii t (by omega) (by omega))
          · exact L2b (t % 4) hr x (by omega) (by omega) _
    · -- row 3
      intro h12
      have kl := K (x - 1) (by omega)
      unfold Pat at kl
      have e2 : (x : ℤ) - 1 = ((x - 1 : ℕ) : ℤ) := by omega
      rw [succ_row3, e1, e2, kc.2.2.2 h12, kr.2.2.2 (by omega), kc.2.2.1 (by omega)]
      by_cases hx12 : x = 12
      · have h11 : cell 541 t ((x - 1 : ℕ) : ℤ) 3 = cell 541 t 11 3 := by subst hx12; simp
        have h124 : cell 541 t (x : ℤ) 4 = cell 541 t 12 4 := by subst hx12; simp
        exact L3b (t % 4) hr _ _
          (fun h => by rw [h11, h124]; exact hiii t (by omega) (by omega))
          (fun h => by rw [h11]; exact hii t (by omega) (by omega))
      · rw [kl.2.2.2 (by omega)]
        exact L3a (t % 4) hr _

theorem axisH1_of_corner (hi : C_i) (hii : C_ii) (hiii : C_iii) : AxisH1 := by
  unfold AxisH1
  intro t ht k hk
  by_cases h34 : 34 ≤ t
  · have a1 := (inv hi hii hiii (t + 4) (by omega) k (by omega)).1
    have b1 := (inv hi hii hiii t h34 k (by omega)).1
    rw [a1, b1, show (t + 4) % 4 = t % 4 by omega]
  · obtain ⟨s, rfl⟩ : ∃ s, t = s + 30 := ⟨t - 30, by omega⟩
    rw [show s + 30 + 4 = s + 34 by omega, cell_sim0 (s + 34) k (by omega),
      cell_sim0 (s + 30) k (by omega)]
    exact h1_small s (by omega) k hk

theorem axisH2mid_of_corner (hi : C_i) (hii : C_ii) (hiii : C_iii) : AxisH2mid := by
  unfold AxisH2mid
  intro t ht x hx hxt
  have a1 := (inv hi hii hiii (t + 4) (by omega) (x + 4) (by omega)).1
  have b1 := (inv hi hii hiii t (by omega) x (by omega)).1
  have e : (x : ℤ) + 4 = ((x + 4 : ℕ) : ℤ) := by omega
  have hr : t % 4 < 4 := Nat.mod_lt _ (by norm_num)
  rw [e, a1, b1, show (t + 4) % 4 = t % 4 by omega]
  by_cases h12 : 12 ≤ x
  · exact P0_congr (t % 4) (x + 4) x (by omega) h12 (by omega)
  · exact P0_small (t % 4) hr x (by omega) hx


end A282985Aux
namespace A282985ED
open OMA.S_oeis_a282984

/-- Boolean form of the local rule 541. -/
def rb (c l r u d : Bool) : Bool :=
  Nat.testBit 541 (c.toNat + 2 * (l.toNat + r.toNat + u.toNat + d.toNat))

lemma cell_succ (t : ℕ) (i j : ℤ) : cell 541 (t + 1) i j =
    rb (cell 541 t i j) (cell 541 t (i + 1) j) (cell 541 t (i - 1) j) (cell 541 t i (j + 1))
      (cell 541 t i (j - 1)) := rfl


/-- Outside the diamond `|i| + |j| ≤ t`. -/
def out (t : ℕ) (i j : ℤ) : Prop :=
  (t : ℤ) < i + j ∨ (t : ℤ) < i - j ∨ (t : ℤ) < -i + j ∨ (t : ℤ) < -i - j

lemma cell_zero_off (a b : ℤ) (h : out 0 a b) : cell 541 0 a b = false := by
  simp only [cell]
  rw [decide_eq_false_iff_not]
  rintro ⟨rfl, rfl⟩
  simp [out] at h

/-- The background is ON from step 1 on. -/
lemma bg_on : ∀ (t : ℕ) (i j : ℤ), out (t + 1) i j → cell 541 (t + 1) i j = true
  | 0, i, j, h => by
      have h' : (1 : ℤ) < i + j ∨ (1 : ℤ) < i - j ∨ (1 : ℤ) < -i + j ∨ (1 : ℤ) < -i - j := by
        simpa [out] using h
      rw [cell_succ, cell_zero_off i j (by simp only [out]; omega),
        cell_zero_off (i + 1) j (by simp only [out]; omega),
        cell_zero_off (i - 1) j (by simp only [out]; omega),
        cell_zero_off i (j + 1) (by simp only [out]; omega),
        cell_zero_off i (j - 1) (by simp only [out]; omega)]
      decide
  | t + 1, i, j, h => by
      have h' : ((t : ℤ) + 1 + 1 < i + j ∨ (t : ℤ) + 1 + 1 < i - j ∨ (t : ℤ) + 1 + 1 < -i + j ∨
          (t : ℤ) + 1 + 1 < -i - j) := by
        simpa [out] using h
      rw [cell_succ, bg_on t i j (by simp only [out]; push_cast; omega),
        bg_on t (i + 1) j (by simp only [out]; push_cast; omega),
        bg_on t (i - 1) j (by simp only [out]; push_cast; omega),
        bg_on t i (j + 1) (by simp only [out]; push_cast; omega),
        bg_on t i (j - 1) (by simp only [out]; push_cast; omega)]
      decide


lemma rb_lr : ∀ c l r u d : Bool, rb c l r u d = rb c r l u d := by decide
lemma rb_ud : ∀ c l r u d : Bool, rb c l r u d = rb c l r d u := by decide
lemma rb_sw : ∀ c l r u d : Bool, rb c l r u d = rb c u d l r := by decide

lemma cell_neg_x : ∀ (t : ℕ) (i j : ℤ), cell 541 t (-i) j = cell 541 t i j
  | 0, i, j => by
      simp only [cell]
      rw [decide_eq_decide]
      omega
  | t + 1, i, j => by
      rw [cell_succ t (-i) j, cell_succ t i j, cell_neg_x t i j,
        show -i + 1 = -(i - 1) by ring, show -i - 1 = -(i + 1) by ring,
        cell_neg_x t (i - 1) j, cell_neg_x t (i + 1) j, cell_neg_x t i (j + 1),
        cell_neg_x t i (j - 1)]
      exact rb_lr _ _ _ _ _

lemma cell_neg_y : ∀ (t : ℕ) (i j : ℤ), cell 541 t i (-j) = cell 541 t i j
  | 0, i, j => by
      simp only [cell]
      rw [decide_eq_decide]
      omega
  | t + 1, i, j => by
      rw [cell_succ t i (-j), cell_succ t i j, cell_neg_y t i j,
        show -j + 1 = -(j - 1) by ring, show -j - 1 = -(j + 1) by ring,
        cell_neg_y t i (j - 1), cell_neg_y t i (j + 1), cell_neg_y t (i + 1) j,
        cell_neg_y t (i - 1) j]
      exact rb_ud _ _ _ _ _

lemma cell_swap : ∀ (t : ℕ) (i j : ℤ), cell 541 t i j = cell 541 t j i
  | 0, i, j => by
      simp only [cell]
      rw [decide_eq_decide]
      omega
  | t + 1, i, j => by
      rw [cell_succ t i j, cell_succ t j i, cell_swap t i j, cell_swap t (i + 1) j,
        cell_swap t (i - 1) j, cell_swap t i (j + 1), cell_swap t i (j - 1)]
      exact rb_sw _ _ _ _ _


/-! ### The three-claim induction (NOTES.md of oeis-a282985-corner, section 11)

`E n`, `D n`, `D' n` are the claims with lower time `n`; `Ids n` are the six identities on cells of the
corner triangle `x ≤ 1300`.  Theorem `ED`: if the identities hold at all times `≥ 1`, then the three claims
hold at all times `≥ 1`.  No computation is involved. -/

def E (n : ℕ) : Prop := ∀ x y : ℤ, 1157 ≤ x → 0 ≤ y → y < 429 →
  cell 541 (n + 144) (x + 144) y = cell 541 n x y

def D (n : ℕ) : Prop := ∀ x y : ℤ, 1253 ≤ x → 381 ≤ y → y ≤ x →
  cell 541 (n + 96) (x + 48) (y + 48) = cell 541 n x y

def D' (n : ℕ) : Prop := ∀ x : ℤ, 1253 ≤ x → cell 541 (n + 96) (x + 48) 428 = cell 541 n x 380

def e1 (n : ℕ) : Prop := ∀ y : ℤ, 0 ≤ y → y < 429 → cell 541 (n + 144) 1300 y = cell 541 n 1156 y
def e3 (n : ℕ) : Prop := ∀ x : ℤ, 1157 ≤ x → x ≤ 1204 →
  cell 541 (n + 48) (x + 96) 381 = cell 541 n x 429
def e4 (n : ℕ) : Prop := ∀ x : ℤ, 1205 ≤ x → x ≤ 1300 →
  cell 541 n (x - 48) 381 = cell 541 (n + 96) x 429
def d1 (n : ℕ) : Prop := ∀ y : ℤ, 381 ≤ y → y ≤ 1252 →
  cell 541 (n + 96) 1300 (y + 48) = cell 541 n 1252 y
def d2 (n : ℕ) : Prop := ∀ a : ℤ, 1157 ≤ a → a ≤ 1252 →
  cell 541 (n + 96) (a + 48) 428 = cell 541 n a 380
def d3 (n : ℕ) : Prop := ∀ a : ℤ, 1253 ≤ a → a ≤ 1300 →
  cell 541 n (a - 96) 428 = cell 541 (n + 48) a 380

lemma E_triv (n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ 1100) : E n := by
  intro x y hx hy0 hy
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have b1 : cell 541 (k + 1) x y = true := bg_on k x y (by simp only [out]; push_cast; omega)
  have b2 : cell 541 (k + 144 + 1) (x + 144) y = true :=
    bg_on (k + 144) (x + 144) y (by simp only [out]; push_cast; omega)
  rw [show k + 1 + 144 = k + 144 + 1 by omega, b1, b2]

lemma D_triv (n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ 1100) : D n := by
  intro x y hx hy hyx
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have b1 : cell 541 (k + 1) x y = true := bg_on k x y (by simp only [out]; push_cast; omega)
  have b2 : cell 541 (k + 96 + 1) (x + 48) (y + 48) = true :=
    bg_on (k + 96) (x + 48) (y + 48) (by simp only [out]; push_cast; omega)
  rw [show k + 1 + 96 = k + 96 + 1 by omega, b1, b2]

lemma D'_triv (n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ 1100) : D' n := by
  intro x hx
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have b1 : cell 541 (k + 1) x 380 = true := bg_on k x 380 (by simp only [out]; push_cast; omega)
  have b2 : cell 541 (k + 96 + 1) (x + 48) 428 = true :=
    bg_on (k + 96) (x + 48) 428 (by simp only [out]; push_cast; omega)
  rw [show k + 1 + 96 = k + 96 + 1 by omega, b1, b2]

lemma E_step (p : ℕ) (hE1 : E (p + 96)) (hD1 : D (p + 144)) (hE0 : E p) (hD0 : D p)
    (h1 : e1 (p + 96)) (h3 : e3 (p + 96)) (h4 : e4 p) : E (p + 97) := by
  intro x y hx hy0 hy
  have k1 : p + 97 + 144 = (p + 96 + 144) + 1 := by omega
  have k2 : p + 97 = (p + 96) + 1 := by omega
  rw [k1, k2, cell_succ (p + 96 + 144) (x + 144) y, cell_succ (p + 96) x y]
  have a0 := hE1 x y hx hy0 hy
  have a1 : cell 541 (p + 96 + 144) (x + 144 + 1) y = cell 541 (p + 96) (x + 1) y := by
    rw [show x + 144 + 1 = x + 1 + 144 by ring]
    exact hE1 (x + 1) y (by omega) hy0 hy
  have a2 : cell 541 (p + 96 + 144) (x + 144 - 1) y = cell 541 (p + 96) (x - 1) y := by
    rw [show x + 144 - 1 = x - 1 + 144 by ring]
    by_cases hxx : 1158 ≤ x
    · exact hE1 (x - 1) y (by omega) hy0 hy
    · have hx' : x = 1157 := by omega
      rw [hx', show (1157 : ℤ) - 1 + 144 = 1300 by norm_num, show (1157 : ℤ) - 1 = 1156 by norm_num]
      exact h1 y hy0 hy
  have a3 : cell 541 (p + 96 + 144) (x + 144) (y + 1) = cell 541 (p + 96) x (y + 1) := by
    by_cases hyy : y + 1 < 429
    · exact hE1 x (y + 1) hx (by omega) hyy
    · have hy' : y = 428 := by omega
      rw [hy', show (428 : ℤ) + 1 = 429 by norm_num]
      have dd := hD1 (x + 96) 381 (by omega) (by norm_num) (by omega)
      rw [show x + 96 + 48 = x + 144 by ring, show (381 : ℤ) + 48 = 429 by norm_num,
        show p + 144 + 96 = p + 96 + 144 by omega] at dd
      rw [dd]
      by_cases hA : 1301 ≤ x
      · have e := hE0 (x - 48) 381 (by omega) (by norm_num) (by norm_num)
        rw [show x - 48 + 144 = x + 96 by ring] at e
        have d := hD0 (x - 48) 381 (by omega) (by norm_num) (by omega)
        rw [show x - 48 + 48 = x by ring, show (381 : ℤ) + 48 = 429 by norm_num] at d
        rw [e, d]
      · by_cases hB : x ≤ 1204
        · have e := h3 x hx hB
          rw [show p + 144 = p + 96 + 48 by omega]
          exact e
        · have e := hE0 (x - 48) 381 (by omega) (by norm_num) (by norm_num)
          rw [show x - 48 + 144 = x + 96 by ring] at e
          have f := h4 x (by omega) (by omega)
          rw [e, f]
  have a4 : cell 541 (p + 96 + 144) (x + 144) (y - 1) = cell 541 (p + 96) x (y - 1) := by
    by_cases hyy : 1 ≤ y
    · exact hE1 x (y - 1) hx (by omega) (by omega)
    · have hy' : y = 0 := by omega
      rw [hy', show (0 : ℤ) - 1 = -1 by norm_num, cell_neg_y, cell_neg_y]
      exact hE1 x 1 hx (by norm_num) (by norm_num)
  rw [a0, a1, a2, a3, a4]

lemma D'_step (q : ℕ) (hE1 : E (q + 96)) (hE0 : E q) (hD' : D' q) (h2 : d2 q)
    (h3 : d3 (q + 96)) : D' (q + 144) := by
  intro x hx
  have e1' := hE1 (x - 96) 428 (by omega) (by norm_num) (by norm_num)
  rw [show x - 96 + 144 = x + 48 by ring, show q + 96 + 144 = q + 144 + 96 by omega] at e1'
  rw [e1']
  by_cases hA : 1397 ≤ x
  · have e0 := hE0 (x - 144) 380 (by omega) (by norm_num) (by norm_num)
    rw [show x - 144 + 144 = x by ring] at e0
    have d := hD' (x - 144) (by omega)
    rw [show x - 144 + 48 = x - 96 by ring] at d
    rw [d, e0]
  · by_cases hB : 1301 ≤ x
    · have e0 := hE0 (x - 144) 380 (by omega) (by norm_num) (by norm_num)
      rw [show x - 144 + 144 = x by ring] at e0
      have d := h2 (x - 144) (by omega) (by omega)
      rw [show x - 144 + 48 = x - 96 by ring] at d
      rw [d, e0]
    · have d := h3 x hx (by omega)
      rw [show q + 96 + 48 = q + 144 by omega] at d
      exact d

lemma D_step (m : ℕ) (hD : D m) (hD' : D' m) (h1 : d1 m) : D (m + 1) := by
  intro x y hx hy hyx
  have k1 : m + 1 + 96 = (m + 96) + 1 := by omega
  rw [k1, cell_succ (m + 96) (x + 48) (y + 48), cell_succ m x y]
  have a0 := hD x y hx hy hyx
  have a1 : cell 541 (m + 96) (x + 48 + 1) (y + 48) = cell 541 m (x + 1) y := by
    rw [show x + 48 + 1 = x + 1 + 48 by ring]
    exact hD (x + 1) y (by omega) hy (by omega)
  have a2 : cell 541 (m + 96) (x + 48 - 1) (y + 48) = cell 541 m (x - 1) y := by
    rw [show x + 48 - 1 = x - 1 + 48 by ring]
    by_cases hdiag : y = x
    · rw [hdiag, cell_swap (m + 96) (x - 1 + 48) (x + 48), cell_swap m (x - 1) x]
      exact hD x (x - 1) hx (by omega) (by omega)
    · by_cases hxx : 1254 ≤ x
      · exact hD (x - 1) y (by omega) hy (by omega)
      · have hx' : x = 1253 := by omega
        rw [hx', show (1253 : ℤ) - 1 + 48 = 1300 by norm_num, show (1253 : ℤ) - 1 = 1252 by norm_num]
        exact h1 y hy (by omega)
  have a3 : cell 541 (m + 96) (x + 48) (y + 48 + 1) = cell 541 m x (y + 1) := by
    rw [show y + 48 + 1 = y + 1 + 48 by ring]
    by_cases hdiag : y = x
    · rw [hdiag, cell_swap (m + 96) (x + 48) (x + 1 + 48), cell_swap m x (x + 1)]
      exact hD (x + 1) x (by omega) (by omega) (by omega)
    · exact hD x (y + 1) hx (by omega) (by omega)
  have a4 : cell 541 (m + 96) (x + 48) (y + 48 - 1) = cell 541 m x (y - 1) := by
    rw [show y + 48 - 1 = y - 1 + 48 by ring]
    by_cases hyy : 382 ≤ y
    · exact hD x (y - 1) hx (by omega) (by omega)
    · have hy' : y = 381 := by omega
      rw [hy', show (381 : ℤ) - 1 + 48 = 428 by norm_num, show (381 : ℤ) - 1 = 380 by norm_num]
      exact hD' x hx
  rw [a0, a1, a2, a3, a4]

/-- Relativised form: the claims with top time `≤ S` follow from the identities with top time `≤ S`. -/
theorem ED_upto (S : ℕ)
    (h1 : ∀ n, 1 ≤ n → n + 144 ≤ S → e1 n) (h3 : ∀ n, 1 ≤ n → n + 48 ≤ S → e3 n)
    (h4 : ∀ n, 1 ≤ n → n + 96 ≤ S → e4 n) (g1 : ∀ n, 1 ≤ n → n + 96 ≤ S → d1 n)
    (g2 : ∀ n, 1 ≤ n → n + 96 ≤ S → d2 n) (g3 : ∀ n, 1 ≤ n → n + 48 ≤ S → d3 n) :
    (∀ n, 1 ≤ n → n + 144 ≤ S → E n) ∧ (∀ m, 1 ≤ m → m + 96 ≤ S → D m ∧ D' m) := by
  induction S with
  | zero =>
      constructor
      · intro n _ h; omega
      · intro m _ h; omega
  | succ S ih =>
      obtain ⟨hE, hD⟩ := ih (fun n a b => h1 n a (by omega)) (fun n a b => h3 n a (by omega))
        (fun n a b => h4 n a (by omega)) (fun n a b => g1 n a (by omega))
        (fun n a b => g2 n a (by omega)) (fun n a b => g3 n a (by omega))
      have hE' : ∀ n, 1 ≤ n → n + 144 ≤ S + 1 → E n := by
        intro n hn hS
        by_cases hlt : n + 144 ≤ S
        · exact hE n hn hlt
        · by_cases hsmall : n ≤ 1100
          · exact E_triv n hn hsmall
          · obtain ⟨p, rfl⟩ : ∃ p, n = p + 97 := ⟨n - 97, by omega⟩
            exact E_step p (hE (p + 96) (by omega) (by omega)) (hD (p + 144) (by omega) (by omega)).1
              (hE p (by omega) (by omega)) (hD p (by omega) (by omega)).1
              (h1 (p + 96) (by omega) (by omega)) (h3 (p + 96) (by omega) (by omega))
              (h4 p (by omega) (by omega))
      refine ⟨hE', ?_⟩
      intro m hm hS
      by_cases hlt : m + 96 ≤ S
      · exact hD m hm hlt
      · by_cases hsmall : m ≤ 1100
        · exact ⟨D_triv m hm hsmall, D'_triv m hm hsmall⟩
        · constructor
          · obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
            exact D_step j (hD j (by omega) (by omega)).1 (hD j (by omega) (by omega)).2
              (g1 j (by omega) (by omega))
          · obtain ⟨q, rfl⟩ : ∃ q, m = q + 144 := ⟨m - 144, by omega⟩
            exact D'_step q (hE' (q + 96) (by omega) (by omega)) (hE' q (by omega) (by omega))
              (hD q (by omega) (by omega)).2 (g2 q (by omega) (by omega))
              (g3 (q + 96) (by omega) (by omega))

/-- If the six identities on the corner triangle hold at all times, the two relations hold at all times
on the whole axis strip and on the whole upper region. -/
theorem ED (h1 : ∀ n, 1 ≤ n → e1 n) (h3 : ∀ n, 1 ≤ n → e3 n) (h4 : ∀ n, 1 ≤ n → e4 n)
    (g1 : ∀ n, 1 ≤ n → d1 n) (g2 : ∀ n, 1 ≤ n → d2 n) (g3 : ∀ n, 1 ≤ n → d3 n) :
    ∀ n, 1 ≤ n → E n ∧ D n ∧ D' n := by
  intro n hn
  have h := ED_upto (n + 144) (fun k a _ => h1 k a) (fun k a _ => h3 k a) (fun k a _ => h4 k a)
    (fun k a _ => g1 k a) (fun k a _ => g2 k a) (fun k a _ => g3 k a)
  exact ⟨h.1 n hn (by omega), (h.2 n hn (by omega)).1, (h.2 n hn (by omega)).2⟩


/-! ### The corner: real cells = periodic tables on the square `0 ≤ x, y ≤ 1300` (joint induction with `ED_upto`) -/

/-- Value used for a neighbour `(a, b)` of a cell of the square: mirror images at the axes, and the supplies
given by the claims `E` and `D` for the column `1301` and (by symmetry) the row `1301`. -/
def Lk (P : ℕ → ℤ → ℤ → Bool) (T : ℕ) (a b : ℤ) : Bool :=
  if a = -1 then P T 1 b
  else if b = -1 then P T a 1
  else if a = 1301 then (if b < 429 then P (T - 144) 1157 b else P (T - 96) 1253 (b - 48))
  else if b = 1301 then (if a < 429 then P (T - 144) 1157 a else P (T - 96) 1253 (a - 48))
  else P T a b

/-- If a table `P` agrees with the real cells on the square during `[TB, TB+384]`, is consistent with the rule
(with the supplied neighbours) afterwards, satisfies the six identities, and the six identities hold for the
real cells at the early times, then `P` gives the real cells on the square at every time `≥ TB`. -/
theorem corner (TB : ℕ) (P : ℕ → ℤ → ℤ → Bool)
    (hbase : ∀ T, TB ≤ T → T ≤ TB + 384 → ∀ x y : ℤ, 0 ≤ x → x ≤ 1300 → 0 ≤ y → y ≤ 1300 →
      cell 541 T x y = P T x y)
    (ha : ∀ T, TB + 384 ≤ T → ∀ x y : ℤ, 0 ≤ x → x ≤ 1300 → 0 ≤ y → y ≤ 1300 →
      P (T + 1) x y = rb (P T x y) (Lk P T (x + 1) y) (Lk P T (x - 1) y) (Lk P T x (y + 1))
        (Lk P T x (y - 1)))
    (he1 : ∀ n, 1 ≤ n → n ≤ TB + 240 → e1 n) (he3 : ∀ n, 1 ≤ n → n ≤ TB + 240 → e3 n)
    (he4 : ∀ n, 1 ≤ n → n ≤ TB + 240 → e4 n) (hd1 : ∀ n, 1 ≤ n → n ≤ TB + 240 → d1 n)
    (hd2 : ∀ n, 1 ≤ n → n ≤ TB + 240 → d2 n) (hd3 : ∀ n, 1 ≤ n → n ≤ TB + 240 → d3 n)
    (te1 : ∀ n, TB ≤ n → ∀ y : ℤ, 0 ≤ y → y < 429 → P (n + 144) 1300 y = P n 1156 y)
    (te3 : ∀ n, TB ≤ n → ∀ x : ℤ, 1157 ≤ x → x ≤ 1204 → P (n + 48) (x + 96) 381 = P n x 429)
    (te4 : ∀ n, TB ≤ n → ∀ x : ℤ, 1205 ≤ x → x ≤ 1300 → P n (x - 48) 381 = P (n + 96) x 429)
    (td1 : ∀ n, TB ≤ n → ∀ y : ℤ, 381 ≤ y → y ≤ 1252 → P (n + 96) 1300 (y + 48) = P n 1252 y)
    (td2 : ∀ n, TB ≤ n → ∀ a : ℤ, 1157 ≤ a → a ≤ 1252 → P (n + 96) (a + 48) 428 = P n a 380)
    (td3 : ∀ n, TB ≤ n → ∀ a : ℤ, 1253 ≤ a → a ≤ 1300 → P n (a - 96) 428 = P (n + 48) a 380) :
    ∀ S : ℕ, ∀ T, TB ≤ T → T ≤ S → ∀ x y : ℤ, 0 ≤ x → x ≤ 1300 → 0 ≤ y → y ≤ 1300 →
      cell 541 T x y = P T x y := by
  intro S
  induction S with
  | zero =>
      intro T h1 h2 x y hx0 hx1 hy0 hy1
      exact hbase T h1 (by omega) x y hx0 hx1 hy0 hy1
  | succ S ih =>
      intro T h1 h2 x y hx0 hx1 hy0 hy1
      by_cases hlt : T ≤ S
      · exact ih T h1 hlt x y hx0 hx1 hy0 hy1
      · have hT : T = S + 1 := by omega
        rw [hT]
        by_cases hb : S + 1 ≤ TB + 384
        · exact hbase (S + 1) (by omega) hb x y hx0 hx1 hy0 hy1
        · -- the identities for the real cells up to top time S
          have i1 : ∀ n, 1 ≤ n → n + 144 ≤ S → e1 n := by
            intro n hn hS
            by_cases hs : n ≤ TB + 240
            · exact he1 n hn hs
            · intro y hy0 hy
              rw [ih (n + 144) (by omega) hS 1300 y (by norm_num) (by norm_num) hy0 (by omega),
                ih n (by omega) (by omega) 1156 y (by norm_num) (by norm_num) hy0 (by omega)]
              exact te1 n (by omega) y hy0 hy
          have i3 : ∀ n, 1 ≤ n → n + 48 ≤ S → e3 n := by
            intro n hn hS
            by_cases hs : n ≤ TB + 240
            · exact he3 n hn hs
            · intro x hxa hxb
              rw [ih (n + 48) (by omega) hS (x + 96) 381 (by omega) (by omega) (by norm_num) (by norm_num),
                ih n (by omega) (by omega) x 429 (by omega) (by omega) (by norm_num) (by norm_num)]
              exact te3 n (by omega) x hxa hxb
          have i4 : ∀ n, 1 ≤ n → n + 96 ≤ S → e4 n := by
            intro n hn hS
            by_cases hs : n ≤ TB + 240
            · exact he4 n hn hs
            · intro x hxa hxb
              rw [ih n (by omega) (by omega) (x - 48) 381 (by omega) (by omega) (by norm_num) (by norm_num),
                ih (n + 96) (by omega) hS x 429 (by omega) (by omega) (by norm_num) (by norm_num)]
              exact te4 n (by omega) x hxa hxb
          have j1 : ∀ n, 1 ≤ n → n + 96 ≤ S → d1 n := by
            intro n hn hS
            by_cases hs : n ≤ TB + 240
            · exact hd1 n hn hs
            · intro y hya hyb
              rw [ih (n + 96) (by omega) hS 1300 (y + 48) (by norm_num) (by norm_num) (by omega) (by omega),
                ih n (by omega) (by omega) 1252 y (by norm_num) (by norm_num) (by omega) (by omega)]
              exact td1 n (by omega) y hya hyb
          have j2 : ∀ n, 1 ≤ n → n + 96 ≤ S → d2 n := by
            intro n hn hS
            by_cases hs : n ≤ TB + 240
            · exact hd2 n hn hs
            · intro a haa hab
              rw [ih (n + 96) (by omega) hS (a + 48) 428 (by omega) (by omega) (by norm_num) (by norm_num),
                ih n (by omega) (by omega) a 380 (by omega) (by omega) (by norm_num) (by norm_num)]
              exact td2 n (by omega) a haa hab
          have j3 : ∀ n, 1 ≤ n → n + 48 ≤ S → d3 n := by
            intro n hn hS
            by_cases hs : n ≤ TB + 240
            · exact hd3 n hn hs
            · intro a haa hab
              rw [ih n (by omega) (by omega) (a - 96) 428 (by omega) (by omega) (by norm_num) (by norm_num),
                ih (n + 48) (by omega) hS a 380 (by omega) (by omega) (by norm_num) (by norm_num)]
              exact td3 n (by omega) a haa hab
          obtain ⟨hE, hD⟩ := ED_upto S i1 i3 i4 j1 j2 j3
          obtain ⟨r, hr⟩ : ∃ r, S = r + 144 := ⟨S - 144, by omega⟩
          have hEr := hE r (by omega) (by omega)
          have hDr := (hD (r + 48) (by omega) (by omega)).1
          have nb : ∀ a b : ℤ, -1 ≤ a → a ≤ 1301 → -1 ≤ b → b ≤ 1301 →
              (0 ≤ a ∧ a ≤ 1300 ∨ 0 ≤ b ∧ b ≤ 1300) → cell 541 S a b = Lk P S a b := by
            intro a b ha0 ha1 hb0 hb1 hab
            unfold Lk
            by_cases c1 : a = -1
            · rw [if_pos c1, c1, cell_neg_x S 1 b]
              exact ih S (by omega) (le_refl S) 1 b (by norm_num) (by norm_num) (by omega) (by omega)
            · rw [if_neg c1]
              by_cases c2 : b = -1
              · rw [if_pos c2, c2, cell_neg_y S a 1]
                exact ih S (by omega) (le_refl S) a 1 (by omega) (by omega) (by norm_num) (by norm_num)
              · rw [if_neg c2]
                by_cases c3 : a = 1301
                · rw [if_pos c3, c3]
                  by_cases c4 : b < 429
                  · rw [if_pos c4]
                    have e := hEr 1157 b (by norm_num) (by omega) c4
                    rw [show (1157 : ℤ) + 144 = 1301 by norm_num, ← hr] at e
                    rw [e, hr, show r + 144 - 144 = r by omega]
                    exact ih r (by omega) (by omega) 1157 b (by norm_num) (by norm_num) (by omega) (by omega)
                  · rw [if_neg c4]
                    have d := hDr 1253 (b - 48) (by norm_num) (by omega) (by omega)
                    rw [show (1253 : ℤ) + 48 = 1301 by norm_num, show b - 48 + 48 = b by ring,
                      show r + 48 + 96 = S by omega] at d
                    rw [d, hr, show r + 144 - 96 = r + 48 by omega]
                    exact ih (r + 48) (by omega) (by omega) 1253 (b - 48) (by norm_num) (by norm_num)
                      (by omega) (by omega)
                · rw [if_neg c3]
                  by_cases c5 : b = 1301
                  · rw [if_pos c5, c5, cell_swap S a 1301]
                    by_cases c4 : a < 429
                    · rw [if_pos c4]
                      have e := hEr 1157 a (by norm_num) (by omega) c4
                      rw [show (1157 : ℤ) + 144 = 1301 by norm_num, ← hr] at e
                      rw [e, hr, show r + 144 - 144 = r by omega]
                      exact ih r (by omega) (by omega) 1157 a (by norm_num) (by norm_num) (by omega) (by omega)
                    · rw [if_neg c4]
                      have d := hDr 1253 (a - 48) (by norm_num) (by omega) (by omega)
                      rw [show (1253 : ℤ) + 48 = 1301 by norm_num, show a - 48 + 48 = a by ring,
                        show r + 48 + 96 = S by omega] at d
                      rw [d, hr, show r + 144 - 96 = r + 48 by omega]
                      exact ih (r + 48) (by omega) (by omega) 1253 (a - 48) (by norm_num) (by norm_num)
                        (by omega) (by omega)
                  · rw [if_neg c5]
                    exact ih S (by omega) (le_refl S) a b (by omega) (by omega) (by omega) (by omega)
          rw [cell_succ S x y, ha S (by omega) x y hx0 hx1 hy0 hy1,
            ih S (by omega) (le_refl S) x y hx0 hx1 hy0 hy1,
            nb (x + 1) y (by omega) (by omega) (by omega) (by omega) (Or.inr ⟨hy0, hy1⟩),
            nb (x - 1) y (by omega) (by omega) (by omega) (by omega) (Or.inr ⟨hy0, hy1⟩),
            nb x (y + 1) (by omega) (by omega) (by omega) (by omega) (Or.inl ⟨hx0, hx1⟩),
            nb x (y - 1) (by omega) (by omega) (by omega) (by omega) (Or.inl ⟨hx0, hx1⟩)]

/-- The corner conditions H1, H2, H3 of the reduction `oeis-a282985.R1` for all `t ≥ 30`, from the table. -/
theorem H123_of_table (TB : ℕ) (P : ℕ → ℤ → ℤ → Bool)
    (hC : ∀ T, TB ≤ T → ∀ x y : ℤ, 0 ≤ x → x ≤ 1300 → 0 ≤ y → y ≤ 1300 → cell 541 T x y = P T x y)
    (p1 : ∀ T, TB ≤ T → T % 2 = 1 → ¬ (P T 7 2 = true ∧ P T 8 3 = true))
    (p2 : ∀ T, TB ≤ T → T % 2 = 1 → P T 11 3 = false)
    (p3 : ∀ T, TB ≤ T → T % 2 = 0 → (P T 11 3 = true ∨ P T 12 4 = true))
    (q1 : ∀ t, 30 ≤ t → t < TB → t % 2 = 1 → ¬ (cell 541 t 7 2 = true ∧ cell 541 t 8 3 = true))
    (q2 : ∀ t, 30 ≤ t → t < TB → t % 2 = 1 → cell 541 t 11 3 = false)
    (q3 : ∀ t, 30 ≤ t → t < TB → t % 2 = 0 → (cell 541 t 11 3 = true ∨ cell 541 t 12 4 = true)) :
    (∀ t : ℕ, 30 ≤ t → t % 2 = 1 → ¬ (cell 541 t 7 2 = true ∧ cell 541 t 8 3 = true)) ∧
    (∀ t : ℕ, 30 ≤ t → t % 2 = 1 → cell 541 t 11 3 = false) ∧
    (∀ t : ℕ, 30 ≤ t → t % 2 = 0 → (cell 541 t 11 3 = true ∨ cell 541 t 12 4 = true)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t h30 ho
    by_cases h : t < TB
    · exact q1 t h30 h ho
    · rw [hC t (by omega) 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        hC t (by omega) 8 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
      exact p1 t (by omega) ho
  · intro t h30 ho
    by_cases h : t < TB
    · exact q2 t h30 h ho
    · rw [hC t (by omega) 11 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
      exact p2 t (by omega) ho
  · intro t h30 he
    by_cases h : t < TB
    · exact q3 t h30 h he
    · rw [hC t (by omega) 11 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        hC t (by omega) 12 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
      exact p3 t (by omega) he


/-! ### Final form: the real cells on the square are given by ANY function `Q` that satisfies the driven
recursion and the six identities.  All hypotheses are statements about `Q` alone. -/

/-- Supply for the cells `(1301, b)` and `(b, 1301)` at time `T`: background before time 240, afterwards the
claims `E` (for `b < 429`) and `D`. -/
def sup (Q : ℕ → ℤ → ℤ → Bool) (T : ℕ) (b : ℤ) : Bool :=
  if T < 240 then decide (1 ≤ T) else if b < 429 then Q (T - 144) 1157 b else Q (T - 96) 1253 (b - 48)

def Lk2 (Q : ℕ → ℤ → ℤ → Bool) (T : ℕ) (a b : ℤ) : Bool :=
  if a = -1 then Q T 1 b
  else if b = -1 then Q T a 1
  else if a = 1301 then sup Q T b
  else if b = 1301 then sup Q T a
  else Q T a b

theorem corner_drv (Q : ℕ → ℤ → ℤ → Bool)
    (q0 : ∀ x y : ℤ, 0 ≤ x → x ≤ 1300 → 0 ≤ y → y ≤ 1300 → Q 0 x y = decide (x = 0 ∧ y = 0))
    (qa : ∀ T, ∀ x y : ℤ, 0 ≤ x → x ≤ 1300 → 0 ≤ y → y ≤ 1300 →
      Q (T + 1) x y = rb (Q T x y) (Lk2 Q T (x + 1) y) (Lk2 Q T (x - 1) y) (Lk2 Q T x (y + 1))
        (Lk2 Q T x (y - 1)))
    (qe1 : ∀ n, 1 ≤ n → ∀ y : ℤ, 0 ≤ y → y < 429 → Q (n + 144) 1300 y = Q n 1156 y)
    (qe3 : ∀ n, 1 ≤ n → ∀ x : ℤ, 1157 ≤ x → x ≤ 1204 → Q (n + 48) (x + 96) 381 = Q n x 429)
    (qe4 : ∀ n, 1 ≤ n → ∀ x : ℤ, 1205 ≤ x → x ≤ 1300 → Q n (x - 48) 381 = Q (n + 96) x 429)
    (qd1 : ∀ n, 1 ≤ n → ∀ y : ℤ, 381 ≤ y → y ≤ 1252 → Q (n + 96) 1300 (y + 48) = Q n 1252 y)
    (qd2 : ∀ n, 1 ≤ n → ∀ a : ℤ, 1157 ≤ a → a ≤ 1252 → Q (n + 96) (a + 48) 428 = Q n a 380)
    (qd3 : ∀ n, 1 ≤ n → ∀ a : ℤ, 1253 ≤ a → a ≤ 1300 → Q n (a - 96) 428 = Q (n + 48) a 380) :
    ∀ S : ℕ, ∀ T, T ≤ S → ∀ x y : ℤ, 0 ≤ x → x ≤ 1300 → 0 ≤ y → y ≤ 1300 →
      cell 541 T x y = Q T x y := by
  intro S
  induction S with
  | zero =>
      intro T h2 x y hx0 hx1 hy0 hy1
      have hT : T = 0 := by omega
      rw [hT, q0 x y hx0 hx1 hy0 hy1]
      rfl
  | succ S ih =>
      intro T h2 x y hx0 hx1 hy0 hy1
      by_cases hlt : T ≤ S
      · exact ih T hlt x y hx0 hx1 hy0 hy1
      · have hT : T = S + 1 := by omega
        rw [hT]
        have i1 : ∀ n, 1 ≤ n → n + 144 ≤ S → e1 n := by
          intro n hn hS
          intro y hy0 hy
          rw [ih (n + 144) hS 1300 y (by omega) (by omega) (by omega) (by omega), ih n (by omega) 1156 y (by omega) (by omega) (by omega) (by omega)]
          exact qe1 n hn y hy0 hy
        have i3 : ∀ n, 1 ≤ n → n + 48 ≤ S → e3 n := by
          intro n hn hS
          intro x hxa hxb
          rw [ih (n + 48) hS (x + 96) 381 (by omega) (by omega) (by omega) (by omega), ih n (by omega) x 429 (by omega) (by omega) (by omega) (by omega)]
          exact qe3 n hn x hxa hxb
        have i4 : ∀ n, 1 ≤ n → n + 96 ≤ S → e4 n := by
          intro n hn hS
          intro x hxa hxb
          rw [ih n (by omega) (x - 48) 381 (by omega) (by omega) (by omega) (by omega), ih (n + 96) hS x 429 (by omega) (by omega) (by omega) (by omega)]
          exact qe4 n hn x hxa hxb
        have j1 : ∀ n, 1 ≤ n → n + 96 ≤ S → d1 n := by
          intro n hn hS
          intro y hya hyb
          rw [ih (n + 96) hS 1300 (y + 48) (by omega) (by omega) (by omega) (by omega), ih n (by omega) 1252 y (by omega) (by omega) (by omega) (by omega)]
          exact qd1 n hn y hya hyb
        have j2 : ∀ n, 1 ≤ n → n + 96 ≤ S → d2 n := by
          intro n hn hS
          intro a haa hab
          rw [ih (n + 96) hS (a + 48) 428 (by omega) (by omega) (by omega) (by omega), ih n (by omega) a 380 (by omega) (by omega) (by omega) (by omega)]
          exact qd2 n hn a haa hab
        have j3 : ∀ n, 1 ≤ n → n + 48 ≤ S → d3 n := by
          intro n hn hS
          intro a haa hab
          rw [ih n (by omega) (a - 96) 428 (by omega) (by omega) (by omega) (by omega), ih (n + 48) hS a 380 (by omega) (by omega) (by omega) (by omega)]
          exact qd3 n hn a haa hab
        obtain ⟨hE, hD⟩ := ED_upto S i1 i3 i4 j1 j2 j3
        have nb : ∀ a b : ℤ, -1 ≤ a → a ≤ 1301 → -1 ≤ b → b ≤ 1301 →
            (0 ≤ a ∧ a ≤ 1300 ∨ 0 ≤ b ∧ b ≤ 1300) → cell 541 S a b = Lk2 Q S a b := by
          intro a b ha0 ha1 hb0 hb1 hab
          unfold Lk2 sup
          by_cases c1 : a = -1
          · rw [if_pos c1, c1, cell_neg_x S 1 b]
            exact ih S (le_refl S) 1 b (by norm_num) (by norm_num) (by omega) (by omega)
          · rw [if_neg c1]
            by_cases c2 : b = -1
            · rw [if_pos c2, c2, cell_neg_y S a 1]
              exact ih S (le_refl S) a 1 (by omega) (by omega) (by norm_num) (by norm_num)
            · rw [if_neg c2]
              by_cases c3 : a = 1301
              · rw [if_pos c3, c3]
                by_cases c0 : S < 240
                · rw [if_pos c0]
                  by_cases hS0 : S = 0
                  · rw [hS0, cell_zero_off 1301 b (by simp only [out]; omega)]
                    decide
                  · obtain ⟨k, hk⟩ : ∃ k, S = k + 1 := ⟨S - 1, by omega⟩
                    rw [hk, bg_on k 1301 b (by simp only [out]; push_cast; omega)]
                    exact (decide_eq_true (by omega)).symm
                · rw [if_neg c0]
                  obtain ⟨r, hr⟩ : ∃ r, S = r + 144 := ⟨S - 144, by omega⟩
                  have hEr := hE r (by omega) (by omega)
                  have hDr := (hD (r + 48) (by omega) (by omega)).1
                  by_cases c4 : b < 429
                  · rw [if_pos c4]
                    have e := hEr 1157 b (by norm_num) (by omega) c4
                    rw [show (1157 : ℤ) + 144 = 1301 by norm_num, ← hr] at e
                    rw [e, hr, show r + 144 - 144 = r by omega]
                    exact ih r (by omega) 1157 b (by norm_num) (by norm_num) (by omega) (by omega)
                  · rw [if_neg c4]
                    have d := hDr 1253 (b - 48) (by norm_num) (by omega) (by omega)
                    rw [show (1253 : ℤ) + 48 = 1301 by norm_num, show b - 48 + 48 = b by ring,
                      show r + 48 + 96 = S by omega] at d
                    rw [d, hr, show r + 144 - 96 = r + 48 by omega]
                    exact ih (r + 48) (by omega) 1253 (b - 48) (by norm_num) (by norm_num) (by omega) (by omega)
              · rw [if_neg c3]
                by_cases c5 : b = 1301
                · rw [if_pos c5, c5, cell_swap S a 1301]
                  by_cases c0 : S < 240
                  · rw [if_pos c0]
                    by_cases hS0 : S = 0
                    · rw [hS0, cell_zero_off 1301 a (by simp only [out]; omega)]
                      decide
                    · obtain ⟨k, hk⟩ : ∃ k, S = k + 1 := ⟨S - 1, by omega⟩
                      rw [hk, bg_on k 1301 a (by simp only [out]; push_cast; omega)]
                      exact (decide_eq_true (by omega)).symm
                  · rw [if_neg c0]
                    obtain ⟨r, hr⟩ : ∃ r, S = r + 144 := ⟨S - 144, by omega⟩
                    have hEr := hE r (by omega) (by omega)
                    have hDr := (hD (r + 48) (by omega) (by omega)).1
                    by_cases c4 : a < 429
                    · rw [if_pos c4]
                      have e := hEr 1157 a (by norm_num) (by omega) c4
                      rw [show (1157 : ℤ) + 144 = 1301 by norm_num, ← hr] at e
                      rw [e, hr, show r + 144 - 144 = r by omega]
                      exact ih r (by omega) 1157 a (by norm_num) (by norm_num) (by omega) (by omega)
                    · rw [if_neg c4]
                      have d := hDr 1253 (a - 48) (by norm_num) (by omega) (by omega)
                      rw [show (1253 : ℤ) + 48 = 1301 by norm_num, show a - 48 + 48 = a by ring,
                        show r + 48 + 96 = S by omega] at d
                      rw [d, hr, show r + 144 - 96 = r + 48 by omega]
                      exact ih (r + 48) (by omega) 1253 (a - 48) (by norm_num) (by norm_num) (by omega) (by omega)
                · rw [if_neg c5]
                  exact ih S (le_refl S) a b (by omega) (by omega) (by omega) (by omega)
        rw [cell_succ S x y, qa S x y hx0 hx1 hy0 hy1,
          ih S (le_refl S) x y hx0 hx1 hy0 hy1,
          nb (x + 1) y (by omega) (by omega) (by omega) (by omega) (Or.inr ⟨hy0, hy1⟩),
          nb (x - 1) y (by omega) (by omega) (by omega) (by omega) (Or.inr ⟨hy0, hy1⟩),
          nb x (y + 1) (by omega) (by omega) (by omega) (by omega) (Or.inl ⟨hx0, hx1⟩),
          nb x (y - 1) (by omega) (by omega) (by omega) (by omega) (Or.inl ⟨hx0, hx1⟩)]

/-- H1, H2, H3 for all `t ≥ 30` from a function `Q` as in `corner_drv` whose values at the four corner cells
satisfy them. -/
theorem H123_of_drv (Q : ℕ → ℤ → ℤ → Bool)
    (hC : ∀ T, ∀ x y : ℤ, 0 ≤ x → x ≤ 1300 → 0 ≤ y → y ≤ 1300 → cell 541 T x y = Q T x y)
    (p1 : ∀ T, 30 ≤ T → T % 2 = 1 → ¬ (Q T 7 2 = true ∧ Q T 8 3 = true))
    (p2 : ∀ T, 30 ≤ T → T % 2 = 1 → Q T 11 3 = false)
    (p3 : ∀ T, 30 ≤ T → T % 2 = 0 → (Q T 11 3 = true ∨ Q T 12 4 = true)) :
    (∀ t : ℕ, 30 ≤ t → t % 2 = 1 → ¬ (cell 541 t 7 2 = true ∧ cell 541 t 8 3 = true)) ∧
    (∀ t : ℕ, 30 ≤ t → t % 2 = 1 → cell 541 t 11 3 = false) ∧
    (∀ t : ℕ, 30 ≤ t → t % 2 = 0 → (cell 541 t 11 3 = true ∨ cell 541 t 12 4 = true)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t h30 ho
    rw [hC t 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      hC t 8 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    exact p1 t h30 ho
  · intro t h30 ho
    rw [hC t 11 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    exact p2 t h30 ho
  · intro t h30 he
    rw [hC t 11 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      hC t 12 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    exact p3 t h30 he


/-! ### The packed driven automaton (octant layout, stride 1302); definitions validated in the kernel against the Python
reference (lean/Mach420.lean uses the same operations with closed-form masks) -/

def col0f : ℕ → ℕ
  | 0 => 0
  | n + 1 => col0f n ||| 1 <<< (n * 1302)

def trif : ℕ → ℕ
  | 0 => 0
  | n + 1 => trif n ||| ((1 <<< (n + 1) - 1) <<< (n * 1302))

def sdf : ℕ → ℕ
  | 0 => 0
  | n + 1 => sdf n ||| 1 <<< ((n + 1) * 1302 + n)

lemma col0f_spec : ∀ (n y x : ℕ), x < 1302 → (col0f n).testBit (y * 1302 + x) = decide (y < n ∧ x = 0)
  | 0, y, x, _ => by simp [col0f]
  | n + 1, y, x, hx => by
      show (col0f n ||| 1 <<< (n * 1302)).testBit (y * 1302 + x) = _
      rw [Nat.one_shiftLeft, Nat.testBit_or, col0f_spec n y x hx, Nat.testBit_two_pow, Bool.eq_iff_iff]
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      omega

lemma trif_spec : ∀ (n y x : ℕ), n ≤ 1301 → x < 1302 →
    (trif n).testBit (y * 1302 + x) = decide (y < n ∧ x ≤ y)
  | 0, y, x, _, _ => by simp [trif]
  | n + 1, y, x, hn, hx => by
      show (trif n ||| ((1 <<< (n + 1) - 1) <<< (n * 1302))).testBit (y * 1302 + x) = _
      rw [Nat.one_shiftLeft, Nat.testBit_or, trif_spec n y x (by omega) hx, Nat.testBit_shiftLeft,
        Nat.testBit_two_pow_sub_one, Bool.eq_iff_iff]
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      omega

lemma sdf_spec : ∀ (n y x : ℕ), n ≤ 1301 → x < 1302 →
    (sdf n).testBit (y * 1302 + x) = decide (x < n ∧ y = x + 1)
  | 0, y, x, _, _ => by simp [sdf]
  | n + 1, y, x, hn, hx => by
      show (sdf n ||| 1 <<< ((n + 1) * 1302 + n)).testBit (y * 1302 + x) = _
      rw [Nat.one_shiftLeft, Nat.testBit_or, sdf_spec n y x (by omega) hx, Nat.testBit_two_pow, Bool.eq_iff_iff]
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      omega

def full : ℕ := 1 <<< 1695204 - 1

/-- frame with the supply row and the mirror image of the first superdiagonal filled in -/
def gmf (g s : ℕ) : ℕ :=
  (g ||| (s <<< 1693902)) ||| (((g ||| (s <<< 1693902)) &&& sdf 1301) >>> 1301)

/-- rule 541, bit-sliced, on a filled frame -/
def core (gm : ℕ) : ℕ :=
  let l := ((gm <<< 1) &&& (full ^^^ col0f 1302)) ||| ((gm >>> 1) &&& col0f 1302)
  let r := gm >>> 1
  let u := gm >>> 1302
  let d := ((gm <<< 1302) &&& full) ||| ((gm >>> 1302) &&& 1)
  let a := l ^^^ r
  let b := l &&& r
  let c2 := u ^^^ d
  let d2 := u &&& d
  let p0 := a ^^^ c2
  let k := a &&& c2
  let s1 := (b ^^^ d2) ^^^ k
  let s2 := b &&& d2
  ((((gm ^^^ full) &&& ((p0 &&& s1) ^^^ full)) &&& (s2 ^^^ full)) |||
    (gm &&& ((p0 &&& (s1 ^^^ full)) ||| s2))) &&& trif 1301

def stepf (g s : ℕ) : ℕ := core (gmf g s)

structure S3 where
  g : ℕ
  re : ℕ
  rd : ℕ

def supN (T : ℕ) (s : S3) : ℕ :=
  if T < 240 then (if 1 ≤ T then 1 <<< 1301 - 1 else 0)
  else ((s.re >>> 61347) % 1 <<< 429) ||| (((s.rd >>> 82840) % 1 <<< 872) <<< 429)

def next3 (T : ℕ) (s : S3) : S3 :=
  ⟨stepf s.g (supN T s), ((s.re <<< 429) % 1 <<< 61776) ||| ((s.g >>> 1506414) % 1 <<< 429),
    ((s.rd <<< 872) % 1 <<< 83712) ||| ((s.g >>> 1631787) % 1 <<< 872)⟩

def st : ℕ → S3
  | 0 => ⟨2 ^ 0, 0, 0⟩
  | T + 1 => next3 T (st T)

def G (T : ℕ) : ℕ := (st T).g

def Qn (T a b : ℕ) : Bool :=
  if a ≤ b then (G T).testBit (b * 1302 + a) else (G T).testBit (a * 1302 + b)

def Q (T : ℕ) (x y : ℤ) : Bool := Qn T x.toNat y.toNat

lemma core_testBit (gm i : ℕ) (hi : i < 1695204) :
    (core gm).testBit i = (rb (gm.testBit i)
      (((gm <<< 1).testBit i && !(col0f 1302).testBit i) || ((gm >>> 1).testBit i && (col0f 1302).testBit i))
      ((gm >>> 1).testBit i) ((gm >>> 1302).testBit i)
      ((gm <<< 1302).testBit i || ((gm >>> 1302).testBit i && Nat.testBit 1 i)) && (trif 1301).testBit i) := by
  have hf : full.testBit i = true := by
    unfold full
    rw [Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hi
  simp only [core, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, hf]
  generalize gm.testBit i = a0
  generalize (gm <<< 1).testBit i = a1
  generalize (gm >>> 1).testBit i = a2
  generalize (gm >>> 1302).testBit i = a3
  generalize (gm <<< 1302).testBit i = a4
  generalize (col0f 1302).testBit i = a5
  generalize Nat.testBit 1 i = a6
  generalize (trif 1301).testBit i = a7
  revert a0 a1 a2 a3 a4 a5 a6 a7
  decide


lemma gs_bit (g s y x : ℕ) (hy : y ≤ 1301) (hx : x < 1302) :
    (g ||| (s <<< 1693902)).testBit (y * 1302 + x) =
      (g.testBit (y * 1302 + x) || (decide (y = 1301) && s.testBit x)) := by
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases h : y = 1301
  · rw [h, show (1301 * 1302 + x - 1693902) = x by omega,
      decide_eq_true (show 1301 * 1302 + x ≥ 1693902 by omega)]
    simp
  · rw [decide_eq_false (show ¬ (y * 1302 + x ≥ 1693902) by omega), decide_eq_false h]
    simp

lemma gmf_bit (g s y x : ℕ) (hy : y ≤ 1301) (hx : x < 1302) :
    (gmf g s).testBit (y * 1302 + x) =
      ((g ||| (s <<< 1693902)).testBit (y * 1302 + x) ||
        (decide (x = y + 1) && (g ||| (s <<< 1693902)).testBit ((y + 1) * 1302 + y))) := by
  unfold gmf
  rw [Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_and]
  by_cases hx0 : x = 0
  · rw [hx0, show 1301 + (y * 1302 + 0) = y * 1302 + 1301 by omega,
      sdf_spec 1301 y 1301 (by omega) (by omega)]
    simp
  · rw [show 1301 + (y * 1302 + x) = (y + 1) * 1302 + (x - 1) by omega,
      sdf_spec 1301 (y + 1) (x - 1) (by omega) (by omega)]
    by_cases hxy : x = y + 1
    · rw [decide_eq_true (show (x - 1 < 1301 ∧ y + 1 = x - 1 + 1) by omega), decide_eq_true hxy,
        show x - 1 = y by omega]
      simp
    · rw [decide_eq_false (show ¬ (x - 1 < 1301 ∧ y + 1 = x - 1 + 1) by omega), decide_eq_false hxy]
      simp

lemma core_sub (gm i : ℕ) (h : (core gm).testBit i = true) : (trif 1301).testBit i = true := by
  unfold core at h
  simp only [Nat.testBit_and, Bool.and_eq_true] at h
  exact h.2

/-- the frame has bits only in the octant `x ≤ y ≤ 1300` -/
lemma G_supp : ∀ (T y x : ℕ), x < 1302 → (G T).testBit (y * 1302 + x) = true → y ≤ 1300 ∧ x ≤ y
  | 0, y, x, hx, h => by
      have h' : (2 ^ 0 : ℕ).testBit (y * 1302 + x) = true := h
      rw [Nat.testBit_two_pow] at h'
      have := of_decide_eq_true h'
      omega
  | T + 1, y, x, hx, h => by
      have h' : (core (gmf (G T) (supN T (st T)))).testBit (y * 1302 + x) = true := h
      have h2 := core_sub _ _ h'
      rw [trif_spec 1301 y x (by omega) hx] at h2
      have := of_decide_eq_true h2
      omega

lemma RE_spec : ∀ (t j b : ℕ), j < 144 → b < 429 →
    (st (t + j + 1)).re.testBit (j * 429 + b) = (G t).testBit (1506414 + b)
  | t, 0, b, _, hb => by
      show ((((st (t + 0)).re <<< 429) % 1 <<< 61776) ||| (((st (t + 0)).g >>> 1506414) % 1 <<< 429)).testBit
        (0 * 429 + b) = _
      simp only [Nat.one_shiftLeft]
      rw [Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
        Nat.testBit_shiftRight, decide_eq_false (show ¬ (0 * 429 + b ≥ 429) by omega),
        decide_eq_true (show 0 * 429 + b < 429 by omega)]
      simp [G]
  | t, j + 1, b, hj, hb => by
      have ih := RE_spec t j b (by omega) hb
      show ((((st (t + (j + 1))).re <<< 429) % 1 <<< 61776) |||
        (((st (t + (j + 1))).g >>> 1506414) % 1 <<< 429)).testBit ((j + 1) * 429 + b) = _
      simp only [Nat.one_shiftLeft]
      rw [Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
        decide_eq_true (show (j + 1) * 429 + b < 61776 by omega),
        decide_eq_true (show (j + 1) * 429 + b ≥ 429 by omega),
        decide_eq_false (show ¬ ((j + 1) * 429 + b < 429) by omega),
        show (j + 1) * 429 + b - 429 = j * 429 + b by omega]
      simp only [Bool.true_and, Bool.false_and, Bool.or_false]
      exact ih

lemma RD_spec : ∀ (t j b : ℕ), j < 96 → b < 872 →
    (st (t + j + 1)).rd.testBit (j * 872 + b) = (G t).testBit (1631787 + b)
  | t, 0, b, _, hb => by
      show ((((st (t + 0)).rd <<< 872) % 1 <<< 83712) ||| (((st (t + 0)).g >>> 1631787) % 1 <<< 872)).testBit
        (0 * 872 + b) = _
      simp only [Nat.one_shiftLeft]
      rw [Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
        Nat.testBit_shiftRight, decide_eq_false (show ¬ (0 * 872 + b ≥ 872) by omega),
        decide_eq_true (show 0 * 872 + b < 872 by omega)]
      simp [G]
  | t, j + 1, b, hj, hb => by
      have ih := RD_spec t j b (by omega) hb
      show ((((st (t + (j + 1))).rd <<< 872) % 1 <<< 83712) |||
        (((st (t + (j + 1))).g >>> 1631787) % 1 <<< 872)).testBit ((j + 1) * 872 + b) = _
      simp only [Nat.one_shiftLeft]
      rw [Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
        decide_eq_true (show (j + 1) * 872 + b < 83712 by omega),
        decide_eq_true (show (j + 1) * 872 + b ≥ 872 by omega),
        decide_eq_false (show ¬ ((j + 1) * 872 + b < 872) by omega),
        show (j + 1) * 872 + b - 872 = j * 872 + b by omega]
      simp only [Bool.true_and, Bool.false_and, Bool.or_false]
      exact ih


lemma gm_bit (g s y x : ℕ) (hy : y ≤ 1301) (hx : x < 1302) :
    (gmf g s).testBit (y * 1302 + x) =
      ((g.testBit (y * 1302 + x) || (decide (y = 1301) && s.testBit x)) ||
        (decide (x = y + 1) && (g.testBit ((y + 1) * 1302 + y) || (decide (y = 1300) && s.testBit y)))) := by
  rw [gmf_bit g s y x hy hx, gs_bit g s y x hy hx]
  by_cases hxy : x = y + 1
  · rw [gs_bit g s (y + 1) y (by omega) (by omega)]
    have h : decide (y + 1 = 1301) = decide (y = 1300) := by
      rw [decide_eq_decide]; omega
    rw [h]
  · rw [decide_eq_false hxy]
    simp

lemma supN_bit (T c : ℕ) (hc : c ≤ 1300) : (supN T (st T)).testBit c =
    (if T < 240 then decide (1 ≤ T)
      else if c < 429 then (G (T - 144)).testBit (1506414 + c) else (G (T - 96)).testBit (1631787 + (c - 429))) := by
  unfold supN
  simp only [Nat.one_shiftLeft]
  by_cases h : T < 240
  · rw [if_pos h, if_pos h]
    by_cases h1 : 1 ≤ T
    · rw [if_pos h1, Nat.testBit_two_pow_sub_one, decide_eq_true (show c < 1301 by omega), decide_eq_true h1]
    · rw [if_neg h1, decide_eq_false h1]
      exact Nat.zero_testBit c
  · rw [if_neg h, if_neg h]
    obtain ⟨t, rfl⟩ : ∃ t, T = t + 143 + 1 := ⟨T - 144, by omega⟩
    rw [Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow,
      Nat.testBit_shiftRight, Nat.testBit_shiftRight]
    by_cases hc4 : c < 429
    · rw [if_pos hc4, decide_eq_true hc4, decide_eq_false (show ¬ c ≥ 429 by omega),
        show 61347 + c = 143 * 429 + c by omega, RE_spec t 143 c (by omega) hc4,
        show t + 143 + 1 - 144 = t by omega]
      simp
    · rw [if_neg hc4, decide_eq_false hc4, decide_eq_true (show c ≥ 429 by omega),
        decide_eq_true (show c - 429 < 872 by omega),
        show t + 143 + 1 = t + 48 + 95 + 1 by omega,
        show 82840 + (c - 429) = 95 * 872 + (c - 429) by omega,
        RD_spec (t + 48) 95 (c - 429) (by omega) (by omega),
        show t + 48 + 95 + 1 - 96 = t + 48 by omega]
      simp

/-- neighbour values at the level of natural numbers -/
def NR (T a b : ℕ) : Bool := if a = 1300 then (supN T (st T)).testBit b else Qn T (a + 1) b
def NL (T a b : ℕ) : Bool := if a = 0 then Qn T 1 b else Qn T (a - 1) b
def NU (T a b : ℕ) : Bool := if b = 1300 then (supN T (st T)).testBit a else Qn T a (b + 1)
def ND (T a b : ℕ) : Bool := if b = 0 then Qn T a 1 else Qn T a (b - 1)

lemma G_zero (T y x : ℕ) (hx : x < 1302) (hn : ¬ (y ≤ 1300 ∧ x ≤ y)) :
    (G T).testBit (y * 1302 + x) = false := by
  cases hbit : (G T).testBit (y * 1302 + x) with
  | false => rfl
  | true => exact absurd (G_supp T y x hx hbit) hn

lemma oct (T a b : ℕ) (hab : a ≤ b) (hb : b ≤ 1300) :
    Qn (T + 1) a b = rb (Qn T a b) (NR T a b) (NL T a b) (NU T a b) (ND T a b) := by
  have hi : b * 1302 + a < 1695204 := by omega
  have e : Qn (T + 1) a b = (core (gmf (G T) (supN T (st T)))).testBit (b * 1302 + a) := by
    unfold Qn
    rw [if_pos hab]
    rfl
  have hC : (gmf (G T) (supN T (st T))).testBit (b * 1302 + a) = Qn T a b := by
    rw [gm_bit _ _ b a (by omega) (by omega), decide_eq_false (show ¬ b = 1301 by omega),
      decide_eq_false (show ¬ a = b + 1 by omega)]
    unfold Qn
    rw [if_pos hab]
    simp
  have hR : ((gmf (G T) (supN T (st T))) >>> 1).testBit (b * 1302 + a) = NR T a b := by
    rw [Nat.testBit_shiftRight, show 1 + (b * 1302 + a) = b * 1302 + (a + 1) by omega,
      gm_bit _ _ b (a + 1) (by omega) (by omega), decide_eq_false (show ¬ b = 1301 by omega)]
    unfold NR
    by_cases hlt : a < b
    · rw [decide_eq_false (show ¬ (a + 1 = b + 1) by omega), if_neg (show ¬ a = 1300 by omega)]
      unfold Qn
      rw [if_pos (show a + 1 ≤ b by omega)]
      simp
    · have hab' : a = b := by omega
      rw [hab', decide_eq_true (rfl : b + 1 = b + 1), G_zero T b (b + 1) (by omega) (by omega)]
      by_cases hb13 : b = 1300
      · rw [if_pos hb13, decide_eq_true hb13, G_zero T (b + 1) b (by omega) (by omega)]
        simp
      · rw [if_neg hb13, decide_eq_false hb13]
        unfold Qn
        rw [if_neg (show ¬ (b + 1 ≤ b) by omega)]
        simp
  have hU : ((gmf (G T) (supN T (st T))) >>> 1302).testBit (b * 1302 + a) = NU T a b := by
    rw [Nat.testBit_shiftRight, show 1302 + (b * 1302 + a) = (b + 1) * 1302 + a by omega,
      gm_bit _ _ (b + 1) a (by omega) (by omega), decide_eq_false (show ¬ a = b + 1 + 1 by omega)]
    unfold NU
    by_cases hb13 : b = 1300
    · rw [if_pos hb13, decide_eq_true (show b + 1 = 1301 by omega), G_zero T (b + 1) a (by omega) (by omega)]
      simp
    · rw [if_neg hb13, decide_eq_false (show ¬ b + 1 = 1301 by omega)]
      unfold Qn
      rw [if_pos (show a ≤ b + 1 by omega)]
      simp
  have hL : ((((gmf (G T) (supN T (st T))) <<< 1).testBit (b * 1302 + a) && !(col0f 1302).testBit (b * 1302 + a)) ||
      (((gmf (G T) (supN T (st T))) >>> 1).testBit (b * 1302 + a) && (col0f 1302).testBit (b * 1302 + a))) =
      NL T a b := by
    rw [col0f_spec 1302 b a (by omega)]
    unfold NL
    by_cases ha0 : a = 0
    · rw [if_pos ha0, decide_eq_true (show b < 1302 ∧ a = 0 by omega), Nat.testBit_shiftRight, ha0,
        show 1 + (b * 1302 + 0) = b * 1302 + 1 by omega, gm_bit _ _ b 1 (by omega) (by omega),
        decide_eq_false (show ¬ b = 1301 by omega)]
      by_cases hb0 : b = 0
      · rw [hb0, decide_eq_true (rfl : 1 = 0 + 1), G_zero T 0 1 (by omega) (by omega),
          decide_eq_false (show ¬ (0 = 1300) by omega)]
        unfold Qn
        rw [if_neg (show ¬ (1 ≤ 0) by omega)]
        simp
      · rw [decide_eq_false (show ¬ (1 = b + 1) by omega)]
        unfold Qn
        rw [if_pos (show 1 ≤ b by omega)]
        simp
    · rw [if_neg ha0, decide_eq_false (show ¬ (b < 1302 ∧ a = 0) by omega), Nat.testBit_shiftLeft,
        decide_eq_true (show b * 1302 + a ≥ 1 by omega),
        show b * 1302 + a - 1 = b * 1302 + (a - 1) by omega, gm_bit _ _ b (a - 1) (by omega) (by omega),
        decide_eq_false (show ¬ b = 1301 by omega), decide_eq_false (show ¬ (a - 1 = b + 1) by omega)]
      unfold Qn
      rw [if_pos (show a - 1 ≤ b by omega)]
      simp
  have hD : (((gmf (G T) (supN T (st T))) <<< 1302).testBit (b * 1302 + a) ||
      (((gmf (G T) (supN T (st T))) >>> 1302).testBit (b * 1302 + a) && Nat.testBit 1 (b * 1302 + a))) =
      ND T a b := by
    unfold ND
    by_cases hb0 : b = 0
    · have ha0 : a = 0 := by omega
      rw [if_pos hb0, hb0, ha0, Nat.testBit_shiftLeft, decide_eq_false (show ¬ (0 * 1302 + 0 ≥ 1302) by omega),
        Nat.testBit_shiftRight, show 1302 + (0 * 1302 + 0) = (0 + 1) * 1302 + 0 by omega,
        gm_bit _ _ (0 + 1) 0 (by omega) (by omega)]
      unfold Qn
      rw [if_pos (show 0 ≤ 1 by omega)]
      simp
    · rw [if_neg hb0, Nat.testBit_shiftLeft, decide_eq_true (show b * 1302 + a ≥ 1302 by omega),
        show b * 1302 + a - 1302 = (b - 1) * 1302 + a by omega, gm_bit _ _ (b - 1) a (by omega) (by omega),
        decide_eq_false (show ¬ (b - 1 = 1301) by omega),
        show Nat.testBit 1 (b * 1302 + a) = false from by
          rw [show (1 : ℕ) = 2 ^ 0 from rfl, Nat.testBit_two_pow]
          exact decide_eq_false (by omega)]
      by_cases hlt : a < b
      · rw [decide_eq_false (show ¬ (a = b - 1 + 1) by omega)]
        unfold Qn
        rw [if_pos (show a ≤ b - 1 by omega)]
        simp
      · have hab' : a = b := by omega
        rw [hab', decide_eq_true (show b = b - 1 + 1 by omega), G_zero T (b - 1) b (by omega) (by omega),
          decide_eq_false (show ¬ (b - 1 = 1300) by omega), show b - 1 + 1 = b by omega]
        unfold Qn
        rw [if_neg (show ¬ (b ≤ b - 1) by omega)]
        simp
  rw [e, core_testBit _ _ hi, trif_spec 1301 b a (by omega) (by omega),
    decide_eq_true (show b < 1301 ∧ a ≤ b by omega), Bool.and_true, hC, hL, hD, hR, hU]
  exact rb_lr _ _ _ _ _


lemma Qn_comm (T a b : ℕ) : Qn T a b = Qn T b a := by
  unfold Qn
  by_cases h1 : a ≤ b
  · by_cases h2 : b ≤ a
    · have h : a = b := by omega
      rw [h]
    · rw [if_pos h1, if_neg h2]
  · rw [if_neg h1, if_pos (show b ≤ a by omega)]

lemma NR_swap (T a b : ℕ) : NR T b a = NU T a b := by
  unfold NR NU
  rw [Qn_comm T (b + 1) a]

lemma NL_swap (T a b : ℕ) : NL T b a = ND T a b := by
  unfold NL ND
  rw [Qn_comm T 1 a, Qn_comm T (b - 1) a]

lemma NU_swap (T a b : ℕ) : NU T b a = NR T a b := by
  unfold NU NR
  rw [Qn_comm T b (a + 1)]

lemma ND_swap (T a b : ℕ) : ND T b a = NL T a b := by
  unfold ND NL
  rw [Qn_comm T b 1, Qn_comm T b (a - 1)]

lemma all_cells (T a b : ℕ) (ha : a ≤ 1300) (hb : b ≤ 1300) :
    Qn (T + 1) a b = rb (Qn T a b) (NR T a b) (NL T a b) (NU T a b) (ND T a b) := by
  by_cases hab : a ≤ b
  · exact oct T a b hab hb
  · rw [Qn_comm (T + 1) a b, oct T b a (by omega) ha, Qn_comm T b a, NR_swap T a b, NL_swap T a b, NU_swap T a b, ND_swap T a b]
    exact rb_sw _ _ _ _ _

lemma Q_cast (T a b : ℕ) : Q T (a : ℤ) (b : ℤ) = Qn T a b := by
  unfold Q
  rw [Int.toNat_natCast, Int.toNat_natCast]

lemma sup_eq (T c : ℕ) (hc : c ≤ 1300) : sup Q T (c : ℤ) = (supN T (st T)).testBit c := by
  rw [supN_bit T c hc]
  unfold sup
  by_cases h : T < 240
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]
    by_cases hc4 : c < 429
    · rw [if_pos hc4, if_pos (show ((c : ℤ) < 429) by omega),
        show (1157 : ℤ) = ((1157 : ℕ) : ℤ) by norm_num, Q_cast]
      unfold Qn
      rw [if_neg (show ¬ (1157 ≤ c) by omega), show 1157 * 1302 + c = 1506414 + c by omega]
    · rw [if_neg hc4, if_neg (show ¬ ((c : ℤ) < 429) by omega),
        show (1253 : ℤ) = ((1253 : ℕ) : ℤ) by norm_num,
        show ((c : ℤ) - 48) = ((c - 48 : ℕ) : ℤ) by omega, Q_cast]
      unfold Qn
      rw [if_neg (show ¬ (1253 ≤ c - 48) by omega),
        show 1253 * 1302 + (c - 48) = 1631787 + (c - 429) by omega]

lemma LkR (T a b : ℕ) (ha : a ≤ 1300) (hb : b ≤ 1300) : Lk2 Q T ((a : ℤ) + 1) (b : ℤ) = NR T a b := by
  unfold Lk2 NR
  rw [if_neg (show ¬ ((a : ℤ) + 1 = -1) by omega), if_neg (show ¬ ((b : ℤ) = -1) by omega)]
  by_cases h : a = 1300
  · rw [if_pos (show ((a : ℤ) + 1 = 1301) by omega), if_pos h, sup_eq T b hb]
  · rw [if_neg (show ¬ ((a : ℤ) + 1 = 1301) by omega), if_neg (show ¬ ((b : ℤ) = 1301) by omega), if_neg h,
      show ((a : ℤ) + 1) = ((a + 1 : ℕ) : ℤ) by push_cast; ring, Q_cast]

lemma LkL (T a b : ℕ) (ha : a ≤ 1300) (hb : b ≤ 1300) : Lk2 Q T ((a : ℤ) - 1) (b : ℤ) = NL T a b := by
  unfold Lk2 NL
  by_cases h : a = 0
  · rw [if_pos (show ((a : ℤ) - 1 = -1) by omega), if_pos h, show (1 : ℤ) = ((1 : ℕ) : ℤ) by norm_num, Q_cast]
  · rw [if_neg (show ¬ ((a : ℤ) - 1 = -1) by omega), if_neg (show ¬ ((b : ℤ) = -1) by omega),
      if_neg (show ¬ ((a : ℤ) - 1 = 1301) by omega), if_neg (show ¬ ((b : ℤ) = 1301) by omega), if_neg h,
      show ((a : ℤ) - 1) = ((a - 1 : ℕ) : ℤ) by omega, Q_cast]

lemma LkU (T a b : ℕ) (ha : a ≤ 1300) (hb : b ≤ 1300) : Lk2 Q T (a : ℤ) ((b : ℤ) + 1) = NU T a b := by
  unfold Lk2 NU
  rw [if_neg (show ¬ ((a : ℤ) = -1) by omega), if_neg (show ¬ ((b : ℤ) + 1 = -1) by omega),
    if_neg (show ¬ ((a : ℤ) = 1301) by omega)]
  by_cases h : b = 1300
  · rw [if_pos (show ((b : ℤ) + 1 = 1301) by omega), if_pos h, sup_eq T a ha]
  · rw [if_neg (show ¬ ((b : ℤ) + 1 = 1301) by omega), if_neg h,
      show ((b : ℤ) + 1) = ((b + 1 : ℕ) : ℤ) by push_cast; ring, Q_cast]

lemma LkD (T a b : ℕ) (ha : a ≤ 1300) (hb : b ≤ 1300) : Lk2 Q T (a : ℤ) ((b : ℤ) - 1) = ND T a b := by
  unfold Lk2 ND
  rw [if_neg (show ¬ ((a : ℤ) = -1) by omega)]
  by_cases h : b = 0
  · rw [if_pos (show ((b : ℤ) - 1 = -1) by omega), if_pos h, show (1 : ℤ) = ((1 : ℕ) : ℤ) by norm_num, Q_cast]
  · rw [if_neg (show ¬ ((b : ℤ) - 1 = -1) by omega), if_neg (show ¬ ((a : ℤ) = 1301) by omega),
      if_neg (show ¬ ((b : ℤ) - 1 = 1301) by omega), if_neg h,
      show ((b : ℤ) - 1) = ((b - 1 : ℕ) : ℤ) by omega, Q_cast]

/-- (q0) for the packed automaton -/
theorem Q_q0 : ∀ x y : ℤ, 0 ≤ x → x ≤ 1300 → 0 ≤ y → y ≤ 1300 → Q 0 x y = decide (x = 0 ∧ y = 0) := by
  intro x y hx0 hx1 hy0 hy1
  obtain ⟨a, ha⟩ : ∃ a : ℕ, (a : ℤ) = x := ⟨x.toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ, (b : ℤ) = y := ⟨y.toNat, by omega⟩
  rw [← ha, ← hb, Q_cast]
  unfold Qn
  by_cases h : a ≤ b
  · rw [if_pos h]
    show (2 ^ 0 : ℕ).testBit (b * 1302 + a) = _
    rw [Nat.testBit_two_pow, decide_eq_decide]
    omega
  · rw [if_neg h]
    show (2 ^ 0 : ℕ).testBit (a * 1302 + b) = _
    rw [Nat.testBit_two_pow, decide_eq_decide]
    omega

/-- (qa) for the packed automaton: it obeys the driven recursion of `corner_drv` -/
theorem Q_qa : ∀ T, ∀ x y : ℤ, 0 ≤ x → x ≤ 1300 → 0 ≤ y → y ≤ 1300 →
    Q (T + 1) x y = rb (Q T x y) (Lk2 Q T (x + 1) y) (Lk2 Q T (x - 1) y) (Lk2 Q T x (y + 1))
      (Lk2 Q T x (y - 1)) := by
  intro T x y hx0 hx1 hy0 hy1
  obtain ⟨a, ha⟩ : ∃ a : ℕ, (a : ℤ) = x := ⟨x.toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ, (b : ℤ) = y := ⟨y.toNat, by omega⟩
  rw [← ha, ← hb, Q_cast, Q_cast, LkR T a b (by omega) (by omega), LkL T a b (by omega) (by omega),
    LkU T a b (by omega) (by omega), LkD T a b (by omega) (by omega)]
  exact all_cells T a b (by omega) (by omega)

/-- H1, H2, H3 for all `t ≥ 30`, from the six identities and the H-conditions for the packed automaton only. -/
theorem H123_of_machine
    (qe1 : ∀ n, 1 ≤ n → ∀ y : ℤ, 0 ≤ y → y < 429 → Q (n + 144) 1300 y = Q n 1156 y)
    (qe3 : ∀ n, 1 ≤ n → ∀ x : ℤ, 1157 ≤ x → x ≤ 1204 → Q (n + 48) (x + 96) 381 = Q n x 429)
    (qe4 : ∀ n, 1 ≤ n → ∀ x : ℤ, 1205 ≤ x → x ≤ 1300 → Q n (x - 48) 381 = Q (n + 96) x 429)
    (qd1 : ∀ n, 1 ≤ n → ∀ y : ℤ, 381 ≤ y → y ≤ 1252 → Q (n + 96) 1300 (y + 48) = Q n 1252 y)
    (qd2 : ∀ n, 1 ≤ n → ∀ a : ℤ, 1157 ≤ a → a ≤ 1252 → Q (n + 96) (a + 48) 428 = Q n a 380)
    (qd3 : ∀ n, 1 ≤ n → ∀ a : ℤ, 1253 ≤ a → a ≤ 1300 → Q n (a - 96) 428 = Q (n + 48) a 380)
    (p1 : ∀ T, 30 ≤ T → T % 2 = 1 → ¬ (Q T 7 2 = true ∧ Q T 8 3 = true))
    (p2 : ∀ T, 30 ≤ T → T % 2 = 1 → Q T 11 3 = false)
    (p3 : ∀ T, 30 ≤ T → T % 2 = 0 → (Q T 11 3 = true ∨ Q T 12 4 = true)) :
    (∀ t : ℕ, 30 ≤ t → t % 2 = 1 → ¬ (cell 541 t 7 2 = true ∧ cell 541 t 8 3 = true)) ∧
    (∀ t : ℕ, 30 ≤ t → t % 2 = 1 → cell 541 t 11 3 = false) ∧
    (∀ t : ℕ, 30 ≤ t → t % 2 = 0 → (cell 541 t 11 3 = true ∨ cell 541 t 12 4 = true)) :=
  H123_of_drv Q
    (fun T x y hx0 hx1 hy0 hy1 =>
      corner_drv Q Q_q0 Q_qa qe1 qe3 qe4 qd1 qd2 qd3 T T (le_refl T) x y hx0 hx1 hy0 hy1)
    p1 p2 p3


/-! ### Eventual periodicity of the packed automaton from window facts (function level, no computation) -/

lemma mod_help (c x mu mm : ℕ) (h : mm ∣ mu) : (c + x % mu) % mm = (c + x) % mm := by
  rw [Nat.add_mod, Nat.mod_mod_of_dvd _ h, ← Nat.add_mod]

lemma mod_help2 (c x mm : ℕ) : (c + x % mm) % mm = (c + x) % mm := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

lemma win_red (TB WIN : ℕ) (m : ℕ → ℕ → ℕ) (hmp : ∀ a b, 0 < m a b)
    (hW : ∀ a b, a ≤ 1300 → b ≤ 1300 → ∀ k, k + m a b ≤ WIN →
      Qn (TB + k) a b = Qn (TB + k + m a b) a b)
    (a b : ℕ) (ha : a ≤ 1300) (hb : b ≤ 1300) :
    ∀ k, k ≤ WIN → Qn (TB + k) a b = Qn (TB + k % m a b) a b := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    by_cases hlt : k < m a b
    · rw [Nat.mod_eq_of_lt hlt]
    · have hge : m a b ≤ k := by omega
      have hpos := hmp a b
      have h1 := hW a b ha hb (k - m a b) (by omega)
      have h2 := ih (k - m a b) (by omega) (by omega)
      rw [show TB + (k - m a b) + m a b = TB + k by omega] at h1
      have h3 : k % m a b = (k - m a b) % m a b := by
        conv_lhs => rw [← Nat.sub_add_cancel hge]
        exact Nat.add_mod_right _ _
      rw [← h1, h2, h3]

lemma win_eq (TB WIN : ℕ) (m : ℕ → ℕ → ℕ) (hmp : ∀ a b, 0 < m a b)
    (hW : ∀ a b, a ≤ 1300 → b ≤ 1300 → ∀ k, k + m a b ≤ WIN →
      Qn (TB + k) a b = Qn (TB + k + m a b) a b)
    (a b : ℕ) (ha : a ≤ 1300) (hb : b ≤ 1300) (k1 k2 : ℕ) (h1 : k1 ≤ WIN) (h2 : k2 ≤ WIN)
    (h : k1 % m a b = k2 % m a b) : Qn (TB + k1) a b = Qn (TB + k2) a b := by
  rw [win_red TB WIN m hmp hW a b ha hb k1 h1, win_red TB WIN m hmp hW a b ha hb k2 h2, h]

/-- supply bits in terms of `Qn`, for `T ≥ 240` -/
lemma supQ (T c : ℕ) (hT : 240 ≤ T) (hc : c ≤ 1300) : (supN T (st T)).testBit c =
    (if c < 429 then Qn (T - 144) 1157 c else Qn (T - 96) 1253 (c - 48)) := by
  rw [supN_bit T c hc, if_neg (show ¬ T < 240 by omega)]
  by_cases hc4 : c < 429
  · rw [if_pos hc4, if_pos hc4]
    unfold Qn
    rw [if_neg (show ¬ (1157 ≤ c) by omega), show 1157 * 1302 + c = 1506414 + c by omega]
  · rw [if_neg hc4, if_neg hc4]
    unfold Qn
    rw [if_neg (show ¬ (1253 ≤ c - 48) by omega),
      show 1253 * 1302 + (c - 48) = 1631787 + (c - 429) by omega]

/-- If every cell `(a,b)` has a modulus `m a b` that is a period of its values on the window
`[TB, TB+WIN]`, and a modulus `M a b` (a multiple of `m a b`) that is a multiple of the moduli of all the
cells it reads, then every cell is periodic with period `m a b` for ever. -/
theorem periodic_ext (TB WIN : ℕ) (m M : ℕ → ℕ → ℕ) (hTB : 240 ≤ TB) (hWIN : 289 ≤ WIN)
    (hmp : ∀ a b, 0 < m a b)
    (hW : ∀ a b, a ≤ 1300 → b ≤ 1300 → ∀ k, k + m a b ≤ WIN →
      Qn (TB + k) a b = Qn (TB + k + m a b) a b)
    (hM : ∀ a b, a ≤ 1300 → b ≤ 1300 → m a b ∣ M a b ∧ 0 < M a b ∧ 144 + M a b + 1 ≤ WIN)
    (hR : ∀ a b, a ≤ 1300 → b ≤ 1300 → (a < 1300 → m (a + 1) b ∣ M a b) ∧
      (a = 1300 → (b < 429 → m 1157 b ∣ M a b) ∧ (429 ≤ b → m 1253 (b - 48) ∣ M a b)))
    (hL : ∀ a b, a ≤ 1300 → b ≤ 1300 → (a = 0 → m 1 b ∣ M a b) ∧ (0 < a → m (a - 1) b ∣ M a b))
    (hU : ∀ a b, a ≤ 1300 → b ≤ 1300 → (b < 1300 → m a (b + 1) ∣ M a b) ∧
      (b = 1300 → (a < 429 → m 1157 a ∣ M a b) ∧ (429 ≤ a → m 1253 (a - 48) ∣ M a b)))
    (hD : ∀ a b, a ≤ 1300 → b ≤ 1300 → (b = 0 → m a 1 ∣ M a b) ∧ (0 < b → m a (b - 1) ∣ M a b)) :
    ∀ s, ∀ a b, a ≤ 1300 → b ≤ 1300 →
      Qn (TB + 144 + s) a b = Qn (TB + 144 + s % m a b) a b := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro a b ha hb
    obtain ⟨hmM, hMp, hMW⟩ := hM a b ha hb
    have hmle : m a b ≤ M a b := Nat.le_of_dvd hMp hmM
    have hmlt := Nat.mod_lt s (hmp a b)
    by_cases hin : 144 + s ≤ WIN
    · have h := win_eq TB WIN m hmp hW a b ha hb (144 + s) (144 + s % m a b) hin (by omega)
        (by rw [mod_help2])
      rw [show TB + 144 + s = TB + (144 + s) by omega,
        show TB + 144 + s % m a b = TB + (144 + s % m a b) by omega]
      exact h
    · obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
      have hμlt := Nat.mod_lt s' hMp
      -- a cell whose modulus divides `M a b`, at the three times T, T-144, T-96
      have key : ∀ c d, c ≤ 1300 → d ≤ 1300 → m c d ∣ M a b →
          Qn (TB + 144 + s') c d = Qn (TB + (144 + s' % M a b)) c d := by
        intro c d hc hd hdv
        have hle : m c d ≤ M a b := Nat.le_of_dvd hMp hdv
        have hlt := Nat.mod_lt s' (hmp c d)
        rw [ih s' (by omega) c d hc hd, show TB + 144 + s' % m c d = TB + (144 + s' % m c d) by omega]
        exact win_eq TB WIN m hmp hW c d hc hd _ _ (by omega) (by omega)
          (by rw [mod_help2, mod_help _ _ _ _ hdv])
      have keyE : ∀ c d, c ≤ 1300 → d ≤ 1300 → m c d ∣ M a b →
          Qn (TB + 144 + s' - 144) c d = Qn (TB + (144 + s' % M a b) - 144) c d := by
        intro c d hc hd hdv
        have hle : m c d ≤ M a b := Nat.le_of_dvd hMp hdv
        have hlt := Nat.mod_lt (s' - 144) (hmp c d)
        rw [show TB + 144 + s' - 144 = TB + 144 + (s' - 144) by omega, ih (s' - 144) (by omega) c d hc hd,
          show TB + 144 + (s' - 144) % m c d = TB + (144 + (s' - 144) % m c d) by omega,
          show TB + (144 + s' % M a b) - 144 = TB + (0 + s' % M a b) by omega]
        exact win_eq TB WIN m hmp hW c d hc hd _ _ (by omega) (by omega)
          (by rw [mod_help2, mod_help _ _ _ _ hdv, show 144 + (s' - 144) = 0 + s' by omega])
      have keyD : ∀ c d, c ≤ 1300 → d ≤ 1300 → m c d ∣ M a b →
          Qn (TB + 144 + s' - 96) c d = Qn (TB + (144 + s' % M a b) - 96) c d := by
        intro c d hc hd hdv
        have hle : m c d ≤ M a b := Nat.le_of_dvd hMp hdv
        have hlt := Nat.mod_lt (s' - 96) (hmp c d)
        rw [show TB + 144 + s' - 96 = TB + 144 + (s' - 96) by omega, ih (s' - 96) (by omega) c d hc hd,
          show TB + 144 + (s' - 96) % m c d = TB + (144 + (s' - 96) % m c d) by omega,
          show TB + (144 + s' % M a b) - 96 = TB + (48 + s' % M a b) by omega]
        exact win_eq TB WIN m hmp hW c d hc hd _ _ (by omega) (by omega)
          (by rw [mod_help2, mod_help _ _ _ _ hdv, show 144 + (s' - 96) = 48 + s' by omega])
      have keyS : ∀ c, c ≤ 1300 → ((c < 429 → m 1157 c ∣ M a b) ∧ (429 ≤ c → m 1253 (c - 48) ∣ M a b)) →
          (supN (TB + 144 + s') (st (TB + 144 + s'))).testBit c =
            (supN (TB + (144 + s' % M a b)) (st (TB + (144 + s' % M a b)))).testBit c := by
        intro c hc hdv
        rw [supQ _ c (by omega) hc, supQ _ c (by omega) hc]
        by_cases hc4 : c < 429
        · rw [if_pos hc4, if_pos hc4]
          exact keyE 1157 c (by omega) hc (hdv.1 hc4)
        · rw [if_neg hc4, if_neg hc4]
          exact keyD 1253 (c - 48) (by omega) (by omega) (hdv.2 (by omega))
      have hC := key a b ha hb hmM
      have hNR : NR (TB + 144 + s') a b = NR (TB + (144 + s' % M a b)) a b := by
        unfold NR
        by_cases h13 : a = 1300
        · rw [if_pos h13, if_pos h13]
          exact keyS b hb ((hR a b ha hb).2 h13)
        · rw [if_neg h13, if_neg h13]
          exact key (a + 1) b (by omega) hb ((hR a b ha hb).1 (by omega))
      have hNL : NL (TB + 144 + s') a b = NL (TB + (144 + s' % M a b)) a b := by
        unfold NL
        by_cases h0 : a = 0
        · rw [if_pos h0, if_pos h0]
          exact key 1 b (by omega) hb ((hL a b ha hb).1 h0)
        · rw [if_neg h0, if_neg h0]
          exact key (a - 1) b (by omega) hb ((hL a b ha hb).2 (by omega))
      have hNU : NU (TB + 144 + s') a b = NU (TB + (144 + s' % M a b)) a b := by
        unfold NU
        by_cases h13 : b = 1300
        · rw [if_pos h13, if_pos h13]
          exact keyS a ha ((hU a b ha hb).2 h13)
        · rw [if_neg h13, if_neg h13]
          exact key a (b + 1) ha (by omega) ((hU a b ha hb).1 (by omega))
      have hND : ND (TB + 144 + s') a b = ND (TB + (144 + s' % M a b)) a b := by
        unfold ND
        by_cases h0 : b = 0
        · rw [if_pos h0, if_pos h0]
          exact key a 1 ha (by omega) ((hD a b ha hb).1 h0)
        · rw [if_neg h0, if_neg h0]
          exact key a (b - 1) ha (by omega) ((hD a b ha hb).2 (by omega))
      have e1 := all_cells (TB + 144 + s') a b ha hb
      have e2 := all_cells (TB + (144 + s' % M a b)) a b ha hb
      rw [show TB + 144 + (s' + 1) = TB + 144 + s' + 1 by omega, e1, hC, hNR, hNL, hNU, hND, ← e2,
        show TB + (144 + s' % M a b) + 1 = TB + (145 + s' % M a b) by omega,
        show TB + 144 + (s' + 1) % m a b = TB + (144 + (s' + 1) % m a b) by omega]
      exact win_eq TB WIN m hmp hW a b ha hb _ _ (by omega) (by omega)
        (by rw [mod_help _ _ _ _ hmM, mod_help2, show 144 + (s' + 1) = 145 + s' by omega])


/-! ### Part B: the six identities and H1-H3 at the times covered by a kernel computation -/

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def cachedColumn : {n : ℕ // n = col0f 1302} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def cachedTriangle : {n : ℕ // n = trif 1301} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def cachedDiagonal : {n : ℕ // n = sdf 1301} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def cachedFrame : {n : ℕ // n = full} := ⟨_, by conv => rhs; whnf⟩

def cachedFill (g s : ℕ) : ℕ :=
  (g ||| (s <<< 1693902)) ||| (((g ||| (s <<< 1693902)) &&& cachedDiagonal.1) >>> 1301)

def cachedCore (gm : ℕ) : ℕ :=
  let l := ((gm <<< 1) &&& (cachedFrame.1 ^^^ cachedColumn.1)) ||| ((gm >>> 1) &&& cachedColumn.1)
  let r := gm >>> 1
  let u := gm >>> 1302
  let d := ((gm <<< 1302) &&& cachedFrame.1) ||| ((gm >>> 1302) &&& 1)
  let a := l ^^^ r
  let b := l &&& r
  let c2 := u ^^^ d
  let d2 := u &&& d
  let p0 := a ^^^ c2
  let k := a &&& c2
  let s1 := (b ^^^ d2) ^^^ k
  let s2 := b &&& d2
  ((((gm ^^^ cachedFrame.1) &&& ((p0 &&& s1) ^^^ cachedFrame.1)) &&& (s2 ^^^ cachedFrame.1)) |||
    (gm &&& ((p0 &&& (s1 ^^^ cachedFrame.1)) ||| s2))) &&& cachedTriangle.1

def cachedStep (g s : ℕ) : ℕ := cachedCore (cachedFill g s)

def cachedNext (T : ℕ) (s : S3) : S3 :=
  ⟨cachedStep s.g (supN T s), ((s.re <<< 429) % 1 <<< 61776) ||| ((s.g >>> 1506414) % 1 <<< 429),
    ((s.rd <<< 872) % 1 <<< 83712) ||| ((s.g >>> 1631787) % 1 <<< 872)⟩

lemma cachedNext_eq (T : ℕ) (s : S3) : cachedNext T s = next3 T s := by
  simp only [cachedNext, cachedStep, cachedCore, cachedFill, next3, stepf, core, gmf,
    cachedColumn.2, cachedDiagonal.2, cachedTriangle.2, cachedFrame.2]

def iter3 : ℕ → ℕ → S3 → S3
  | 0, _, s => s
  | n + 1, T, s => iter3 n (T + 1) (cachedNext T s)

lemma st_add : ∀ (n T : ℕ), st (T + n) = iter3 n T (st T)
  | 0, T => rfl
  | n + 1, T => by
      rw [show T + (n + 1) = (T + 1) + n by omega, st_add n (T + 1)]
      change _ = iter3 n (T+1) (cachedNext T (st T))
      rw [cachedNext_eq]
      rfl

def rowp (g r c0 w : ℕ) : ℕ := (g >>> (r * 1302 + c0)) % 2 ^ w
def segp (g r0 c K : ℕ) : ℕ := (g >>> (r0 * 1302 + c)) &&& col0f K

lemma rowp_eq (g g' r r' c0 c0' w : ℕ) (h : rowp g r c0 w = rowp g' r' c0' w) (j : ℕ) (hj : j < w) :
    g.testBit (r * 1302 + c0 + j) = g'.testBit (r' * 1302 + c0' + j) := by
  have h2 := congrArg (fun z => Nat.testBit z j) h
  simp only [rowp, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, decide_eq_true hj, Bool.true_and] at h2
  exact h2

lemma segp_eq (g g' r0 r0' c c' K : ℕ) (h : segp g r0 c K = segp g' r0' c' K) (k : ℕ) (hk : k < K) :
    g.testBit (r0 * 1302 + c + (k * 1302 + 0)) = g'.testBit (r0' * 1302 + c' + (k * 1302 + 0)) := by
  have h2 := congrArg (fun z => Nat.testBit z (k * 1302 + 0)) h
  simp only [segp, Nat.testBit_and, Nat.testBit_shiftRight] at h2
  rw [col0f_spec K k 0 (by omega), decide_eq_true (show k < K ∧ 0 = 0 from ⟨hk, rfl⟩), Bool.and_true,
    Bool.and_true] at h2
  exact h2

/-- the six identities between the frames at times n, n+48, n+96, n+144 -/
def idok (g0 g48 g96 g144 : ℕ) : Bool :=
  decide (rowp g144 1300 0 429 = rowp g0 1156 0 429) &&
  decide (segp g48 1253 381 48 = segp g0 1157 429 48) &&
  decide (segp g0 1157 381 96 = segp g96 1205 429 96) &&
  decide (rowp g96 1300 429 872 = rowp g0 1252 381 872) &&
  decide (segp g96 1205 428 96 = segp g0 1157 380 96) &&
  decide (segp g0 1157 428 48 = segp g48 1253 380 48)

/-- the six identities of `corner_drv` at time `n`, for the packed automaton -/
def IdsQ (n : ℕ) : Prop :=
  (∀ y : ℤ, 0 ≤ y → y < 429 → Q (n + 144) 1300 y = Q n 1156 y) ∧
  (∀ x : ℤ, 1157 ≤ x → x ≤ 1204 → Q (n + 48) (x + 96) 381 = Q n x 429) ∧
  (∀ x : ℤ, 1205 ≤ x → x ≤ 1300 → Q n (x - 48) 381 = Q (n + 96) x 429) ∧
  (∀ y : ℤ, 381 ≤ y → y ≤ 1252 → Q (n + 96) 1300 (y + 48) = Q n 1252 y) ∧
  (∀ a : ℤ, 1157 ≤ a → a ≤ 1252 → Q (n + 96) (a + 48) 428 = Q n a 380) ∧
  (∀ a : ℤ, 1253 ≤ a → a ≤ 1300 → Q n (a - 96) 428 = Q (n + 48) a 380)

lemma Qbit (T : ℕ) (x y : ℤ) (a b : ℕ) (hx : x = a) (hy : y = b) (hab : a ≤ b) :
    Q T x y = (G T).testBit (b * 1302 + a) := by
  rw [hx, hy, Q_cast]
  unfold Qn
  rw [if_pos hab]

lemma Qbit' (T : ℕ) (x y : ℤ) (a b : ℕ) (hx : x = a) (hy : y = b) (hab : b ≤ a) :
    Q T x y = (G T).testBit (a * 1302 + b) := by
  rw [hx, hy, Q_cast, Qn_comm]
  unfold Qn
  rw [if_pos hab]

lemma IdsQ_of_idok (n : ℕ) (h : idok (G n) (G (n + 48)) (G (n + 96)) (G (n + 144)) = true) : IdsQ n := by
  unfold idok at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h3⟩, h4⟩, g1⟩, g2⟩, g3⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy0 hy
    obtain ⟨c, hc⟩ : ∃ c : ℕ, y = c := ⟨y.toNat, by omega⟩
    rw [Qbit' (n + 144) 1300 y 1300 c (by norm_num) hc (by omega),
      Qbit' n 1156 y 1156 c (by norm_num) hc (by omega)]
    have e := rowp_eq _ _ _ _ _ _ _ h1 c (by omega)
    rw [show 1300 * 1302 + 0 + c = 1300 * 1302 + c by omega,
      show 1156 * 1302 + 0 + c = 1156 * 1302 + c by omega] at e
    exact e
  · intro x hxa hxb
    obtain ⟨c, hc⟩ : ∃ c : ℕ, x = (c : ℤ) + 1157 := ⟨(x - 1157).toNat, by omega⟩
    rw [Qbit' (n + 48) (x + 96) 381 (c + 1253) 381 (by rw [hc]; push_cast; ring) (by norm_num) (by omega),
      Qbit' n x 429 (c + 1157) 429 (by rw [hc]; push_cast; ring) (by norm_num) (by omega)]
    have e := segp_eq _ _ _ _ _ _ _ h3 c (by omega)
    rw [show 1253 * 1302 + 381 + (c * 1302 + 0) = (c + 1253) * 1302 + 381 by omega,
      show 1157 * 1302 + 429 + (c * 1302 + 0) = (c + 1157) * 1302 + 429 by omega] at e
    exact e
  · intro x hxa hxb
    obtain ⟨c, hc⟩ : ∃ c : ℕ, x = (c : ℤ) + 1205 := ⟨(x - 1205).toNat, by omega⟩
    rw [Qbit' n (x - 48) 381 (c + 1157) 381 (by rw [hc]; push_cast; ring) (by norm_num) (by omega),
      Qbit' (n + 96) x 429 (c + 1205) 429 (by rw [hc]; push_cast; ring) (by norm_num) (by omega)]
    have e := segp_eq _ _ _ _ _ _ _ h4 c (by omega)
    rw [show 1157 * 1302 + 381 + (c * 1302 + 0) = (c + 1157) * 1302 + 381 by omega,
      show 1205 * 1302 + 429 + (c * 1302 + 0) = (c + 1205) * 1302 + 429 by omega] at e
    exact e
  · intro y hya hyb
    obtain ⟨c, hc⟩ : ∃ c : ℕ, y = (c : ℤ) + 381 := ⟨(y - 381).toNat, by omega⟩
    rw [Qbit' (n + 96) 1300 (y + 48) 1300 (c + 429) (by norm_num) (by rw [hc]; push_cast; ring) (by omega),
      Qbit' n 1252 y 1252 (c + 381) (by norm_num) (by rw [hc]; push_cast; ring) (by omega)]
    have e := rowp_eq _ _ _ _ _ _ _ g1 c (by omega)
    rw [show 1300 * 1302 + 429 + c = 1300 * 1302 + (c + 429) by omega,
      show 1252 * 1302 + 381 + c = 1252 * 1302 + (c + 381) by omega] at e
    exact e
  · intro a haa hab
    obtain ⟨c, hc⟩ : ∃ c : ℕ, a = (c : ℤ) + 1157 := ⟨(a - 1157).toNat, by omega⟩
    rw [Qbit' (n + 96) (a + 48) 428 (c + 1205) 428 (by rw [hc]; push_cast; ring) (by norm_num) (by omega),
      Qbit' n a 380 (c + 1157) 380 (by rw [hc]; push_cast; ring) (by norm_num) (by omega)]
    have e := segp_eq _ _ _ _ _ _ _ g2 c (by omega)
    rw [show 1205 * 1302 + 428 + (c * 1302 + 0) = (c + 1205) * 1302 + 428 by omega,
      show 1157 * 1302 + 380 + (c * 1302 + 0) = (c + 1157) * 1302 + 380 by omega] at e
    exact e
  · intro a haa hab
    obtain ⟨c, hc⟩ : ∃ c : ℕ, a = (c : ℤ) + 1253 := ⟨(a - 1253).toNat, by omega⟩
    rw [Qbit' n (a - 96) 428 (c + 1157) 428 (by rw [hc]; push_cast; ring) (by norm_num) (by omega),
      Qbit' (n + 48) a 380 (c + 1253) 380 (by rw [hc]; push_cast; ring) (by norm_num) (by omega)]
    have e := segp_eq _ _ _ _ _ _ _ g3 c (by omega)
    rw [show 1157 * 1302 + 428 + (c * 1302 + 0) = (c + 1157) * 1302 + 428 by omega,
      show 1253 * 1302 + 380 + (c * 1302 + 0) = (c + 1253) * 1302 + 380 by omega] at e
    exact e

/-- H1, H2, H3 at time `T` read off a frame -/
def hok (T g : ℕ) : Bool :=
  decide (T < 30) || (if T % 2 = 1 then (!(g.testBit 9116 && g.testBit 10419) && !g.testBit 14325)
  else (g.testBit 14325 || g.testBit 15628))

/-- chunk statement: from a state `s` at time `t`, the identities at the times `t .. t+d-1` and H at those times -/
def chunkok (d t : ℕ) (s : S3) : Prop :=
  ∀ j < d, (idok (iter3 j t s).g (iter3 (j + 48) t s).g (iter3 (j + 96) t s).g (iter3 (j + 144) t s).g &&
    hok (t + j) (iter3 j t s).g) = true

lemma G_iter (t j : ℕ) (s : S3) (hs : st t = s) : G (t + j) = (iter3 j t s).g := by
  unfold G
  rw [st_add j t, hs]

lemma chunk_ids (d t : ℕ) (s : S3) (hs : st t = s) (h : chunkok d t s) :
    ∀ n, t ≤ n → n < t + d → IdsQ n ∧ hok n (G n) = true := by
  intro n h1 h2
  obtain ⟨j, rfl⟩ : ∃ j, n = t + j := ⟨n - t, by omega⟩
  have hj := h j (by omega)
  rw [Bool.and_eq_true] at hj
  refine ⟨IdsQ_of_idok (t + j) ?_, ?_⟩
  · rw [G_iter t j s hs, show t + j + 48 = t + (j + 48) by omega, G_iter t (j + 48) s hs,
      show t + j + 96 = t + (j + 96) by omega, G_iter t (j + 96) s hs,
      show t + j + 144 = t + (j + 144) by omega, G_iter t (j + 144) s hs]
    exact hj.1
  · rw [G_iter t j s hs]
    exact hj.2


/-- cell lookup in an arbitrary packed number (octant layout) and the four neighbour lookups -/
def qn (g a b : ℕ) : Bool := if a ≤ b then g.testBit (b * 1302 + a) else g.testBit (a * 1302 + b)
def nr (g s a b : ℕ) : Bool := if a = 1300 then s.testBit b else qn g (a + 1) b
def nl (g a b : ℕ) : Bool := if a = 0 then qn g 1 b else qn g (a - 1) b
def nu (g s a b : ℕ) : Bool := if b = 1300 then s.testBit a else qn g a (b + 1)
def nd (g a b : ℕ) : Bool := if b = 0 then qn g a 1 else qn g a (b - 1)

/-- the five packed neighbour bits of a filled frame, for ANY number `g` supported in the octant and any supply `s`
(the same statement as inside `oct`, used for the mask certificates) -/
lemma comps (g s a b : ℕ) (hz : ∀ y x, x < 1302 → ¬ (y ≤ 1300 ∧ x ≤ y) → g.testBit (y * 1302 + x) = false)
    (hab : a ≤ b) (hb : b ≤ 1300) :
    (gmf g s).testBit (b * 1302 + a) = qn g a b ∧
    ((gmf g s) >>> 1).testBit (b * 1302 + a) = nr g s a b ∧
    ((gmf g s) >>> 1302).testBit (b * 1302 + a) = nu g s a b ∧
    ((((gmf g s) <<< 1).testBit (b * 1302 + a) && !(col0f 1302).testBit (b * 1302 + a)) ||
      (((gmf g s) >>> 1).testBit (b * 1302 + a) && (col0f 1302).testBit (b * 1302 + a))) = nl g a b ∧
    (((gmf g s) <<< 1302).testBit (b * 1302 + a) ||
      (((gmf g s) >>> 1302).testBit (b * 1302 + a) && Nat.testBit 1 (b * 1302 + a))) = nd g a b := by
  have hC : (gmf g s).testBit (b * 1302 + a) = qn g a b := by
    rw [gm_bit _ _ b a (by omega) (by omega), decide_eq_false (show ¬ b = 1301 by omega),
      decide_eq_false (show ¬ a = b + 1 by omega)]
    unfold qn
    rw [if_pos hab]
    simp
  have hR : ((gmf g s) >>> 1).testBit (b * 1302 + a) = nr g s a b := by
    rw [Nat.testBit_shiftRight, show 1 + (b * 1302 + a) = b * 1302 + (a + 1) by omega,
      gm_bit _ _ b (a + 1) (by omega) (by omega), decide_eq_false (show ¬ b = 1301 by omega)]
    unfold nr
    by_cases hlt : a < b
    · rw [decide_eq_false (show ¬ (a + 1 = b + 1) by omega), if_neg (show ¬ a = 1300 by omega)]
      unfold qn
      rw [if_pos (show a + 1 ≤ b by omega)]
      simp
    · have hab' : a = b := by omega
      rw [hab', decide_eq_true (rfl : b + 1 = b + 1), hz b (b + 1) (by omega) (by omega)]
      by_cases hb13 : b = 1300
      · rw [if_pos hb13, decide_eq_true hb13, hz (b + 1) b (by omega) (by omega)]
        simp
      · rw [if_neg hb13, decide_eq_false hb13]
        unfold qn
        rw [if_neg (show ¬ (b + 1 ≤ b) by omega)]
        simp
  have hU : ((gmf g s) >>> 1302).testBit (b * 1302 + a) = nu g s a b := by
    rw [Nat.testBit_shiftRight, show 1302 + (b * 1302 + a) = (b + 1) * 1302 + a by omega,
      gm_bit _ _ (b + 1) a (by omega) (by omega), decide_eq_false (show ¬ a = b + 1 + 1 by omega)]
    unfold nu
    by_cases hb13 : b = 1300
    · rw [if_pos hb13, decide_eq_true (show b + 1 = 1301 by omega), hz (b + 1) a (by omega) (by omega)]
      simp
    · rw [if_neg hb13, decide_eq_false (show ¬ b + 1 = 1301 by omega)]
      unfold qn
      rw [if_pos (show a ≤ b + 1 by omega)]
      simp
  have hL : ((((gmf g s) <<< 1).testBit (b * 1302 + a) && !(col0f 1302).testBit (b * 1302 + a)) ||
      (((gmf g s) >>> 1).testBit (b * 1302 + a) && (col0f 1302).testBit (b * 1302 + a))) =
      nl g a b := by
    rw [col0f_spec 1302 b a (by omega)]
    unfold nl
    by_cases ha0 : a = 0
    · rw [if_pos ha0, decide_eq_true (show b < 1302 ∧ a = 0 by omega), Nat.testBit_shiftRight, ha0,
        show 1 + (b * 1302 + 0) = b * 1302 + 1 by omega, gm_bit _ _ b 1 (by omega) (by omega),
        decide_eq_false (show ¬ b = 1301 by omega)]
      by_cases hb0 : b = 0
      · rw [hb0, decide_eq_true (rfl : 1 = 0 + 1), hz 0 1 (by omega) (by omega),
          decide_eq_false (show ¬ (0 = 1300) by omega)]
        unfold qn
        rw [if_neg (show ¬ (1 ≤ 0) by omega)]
        simp
      · rw [decide_eq_false (show ¬ (1 = b + 1) by omega)]
        unfold qn
        rw [if_pos (show 1 ≤ b by omega)]
        simp
    · rw [if_neg ha0, decide_eq_false (show ¬ (b < 1302 ∧ a = 0) by omega), Nat.testBit_shiftLeft,
        decide_eq_true (show b * 1302 + a ≥ 1 by omega),
        show b * 1302 + a - 1 = b * 1302 + (a - 1) by omega, gm_bit _ _ b (a - 1) (by omega) (by omega),
        decide_eq_false (show ¬ b = 1301 by omega), decide_eq_false (show ¬ (a - 1 = b + 1) by omega)]
      unfold qn
      rw [if_pos (show a - 1 ≤ b by omega)]
      simp
  have hD : (((gmf g s) <<< 1302).testBit (b * 1302 + a) ||
      (((gmf g s) >>> 1302).testBit (b * 1302 + a) && Nat.testBit 1 (b * 1302 + a))) =
      nd g a b := by
    unfold nd
    by_cases hb0 : b = 0
    · have ha0 : a = 0 := by omega
      rw [if_pos hb0, hb0, ha0, Nat.testBit_shiftLeft, decide_eq_false (show ¬ (0 * 1302 + 0 ≥ 1302) by omega),
        Nat.testBit_shiftRight, show 1302 + (0 * 1302 + 0) = (0 + 1) * 1302 + 0 by omega,
        gm_bit _ _ (0 + 1) 0 (by omega) (by omega)]
      unfold qn
      rw [if_pos (show 0 ≤ 1 by omega)]
      simp
    · rw [if_neg hb0, Nat.testBit_shiftLeft, decide_eq_true (show b * 1302 + a ≥ 1302 by omega),
        show b * 1302 + a - 1302 = (b - 1) * 1302 + a by omega, gm_bit _ _ (b - 1) a (by omega) (by omega),
        decide_eq_false (show ¬ (b - 1 = 1301) by omega),
        show Nat.testBit 1 (b * 1302 + a) = false from by
          rw [show (1 : ℕ) = 2 ^ 0 from rfl, Nat.testBit_two_pow]
          exact decide_eq_false (by omega)]
      by_cases hlt : a < b
      · rw [decide_eq_false (show ¬ (a = b - 1 + 1) by omega)]
        unfold qn
        rw [if_pos (show a ≤ b - 1 by omega)]
        simp
      · have hab' : a = b := by omega
        rw [hab', decide_eq_true (show b = b - 1 + 1 by omega), hz (b - 1) b (by omega) (by omega),
          decide_eq_false (show ¬ (b - 1 = 1300) by omega), show b - 1 + 1 = b by omega]
        unfold qn
        rw [if_neg (show ¬ (b ≤ b - 1) by omega)]
        simp
  exact ⟨hC, hR, hU, hL, hD⟩


lemma hok_spec (T : ℕ) (h : hok T (G T) = true) (h30 : 30 ≤ T) :
    (T % 2 = 1 → ¬ (Q T 7 2 = true ∧ Q T 8 3 = true) ∧ Q T 11 3 = false) ∧
    (T % 2 = 0 → (Q T 11 3 = true ∨ Q T 12 4 = true)) := by
  have e72 : Q T 7 2 = (G T).testBit 9116 := Qbit' T 7 2 7 2 (by norm_num) (by norm_num) (by omega)
  have e83 : Q T 8 3 = (G T).testBit 10419 := Qbit' T 8 3 8 3 (by norm_num) (by norm_num) (by omega)
  have e113 : Q T 11 3 = (G T).testBit 14325 := Qbit' T 11 3 11 3 (by norm_num) (by norm_num) (by omega)
  have e124 : Q T 12 4 = (G T).testBit 15628 := Qbit' T 12 4 12 4 (by norm_num) (by norm_num) (by omega)
  unfold hok at h
  rw [decide_eq_false (show ¬ T < 30 by omega), Bool.false_or] at h
  rw [e72, e83, e113, e124]
  constructor
  · intro ho
    rw [if_pos ho] at h
    revert h
    generalize (G T).testBit 9116 = p
    generalize (G T).testBit 10419 = q
    generalize (G T).testBit 14325 = r
    cases p <;> cases q <;> cases r <;> decide
  · intro he
    rw [if_neg (show ¬ T % 2 = 1 by omega)] at h
    revert h
    generalize (G T).testBit 14325 = r
    generalize (G T).testBit 15628 = w
    cases r <;> cases w <;> decide


/-! ### Part C2 (begun): generic lemmas for the mask certificates -/

lemma and_zero_bit (X Y i : ℕ) (h : X &&& Y = 0) (hx : X.testBit i = true) : Y.testBit i = false := by
  have h2 := congrArg (fun z => Nat.testBit z i) h
  simp only [Nat.testBit_and, Nat.zero_testBit, hx, Bool.true_and] at h2
  exact h2

lemma sub_bit (X Y i : ℕ) (h : X &&& Y = X) (hx : X.testBit i = true) : Y.testBit i = true := by
  have h2 := congrArg (fun z => Nat.testBit z i) h
  simp only [Nat.testBit_and, hx, Bool.true_and] at h2
  exact h2

/-- supplied cells whose source cell lies in `X` -/
def sbad (X : ℕ) : ℕ := ((X >>> 1506414) % 2 ^ 429) ||| (((X >>> 1631787) % 2 ^ 872) <<< 429)

lemma sbad_bit (X c : ℕ) (hc : c ≤ 1300) :
    (sbad X).testBit c = (if c < 429 then qn X 1157 c else qn X 1253 (c - 48)) := by
  unfold sbad
  rw [Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow,
    Nat.testBit_shiftRight, Nat.testBit_shiftRight]
  by_cases hc4 : c < 429
  · rw [if_pos hc4, decide_eq_true hc4, decide_eq_false (show ¬ c ≥ 429 by omega)]
    unfold qn
    rw [if_neg (show ¬ (1157 ≤ c) by omega), show 1157 * 1302 + c = 1506414 + c by omega]
    simp
  · rw [if_neg hc4, decide_eq_false hc4, decide_eq_true (show c ≥ 429 by omega),
      decide_eq_true (show c - 429 < 872 by omega)]
    unfold qn
    rw [if_neg (show ¬ (1253 ≤ c - 48) by omega),
      show 1253 * 1302 + (c - 48) = 1631787 + (c - 429) by omega]
    simp

/-- the cells that read a cell of `X` (as themselves, a neighbour, a mirrored neighbour or a supplied cell):
the same five neighbour extractions as in `core` -/
def readers (X : ℕ) : ℕ :=
  gmf X (sbad X) |||
  ((((gmf X (sbad X)) <<< 1) &&& (full ^^^ col0f 1302)) ||| (((gmf X (sbad X)) >>> 1) &&& col0f 1302)) |||
  ((((gmf X (sbad X)) <<< 1302) &&& full) ||| (((gmf X (sbad X)) >>> 1302) &&& 1)) |||
  ((gmf X (sbad X)) >>> 1) ||| ((gmf X (sbad X)) >>> 1302)

lemma readers_bit (X a b : ℕ)
    (hz : ∀ y x, x < 1302 → ¬ (y ≤ 1300 ∧ x ≤ y) → X.testBit (y * 1302 + x) = false)
    (hab : a ≤ b) (hb : b ≤ 1300) (h : (readers X).testBit (b * 1302 + a) = false) :
    qn X a b = false ∧ nr X (sbad X) a b = false ∧ nl X a b = false ∧ nu X (sbad X) a b = false ∧
      nd X a b = false := by
  obtain ⟨hC, hR, hU, hL, hD⟩ := comps X (sbad X) a b hz hab hb
  have hf : full.testBit (b * 1302 + a) = true := by
    unfold full
    rw [Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (by omega)
  unfold readers at h
  simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, hf, Bool.true_xor, Bool.and_true] at h
  rw [hC, hL, hD, hR, hU] at h
  revert h
  generalize qn X a b = p0
  generalize nl X a b = p1
  generalize nd X a b = p2
  generalize nr X (sbad X) a b = p3
  generalize nu X (sbad X) a b = p4
  cases p0 <;> cases p1 <;> cases p2 <;> cases p3 <;> cases p4 <;> decide


/-! ### Part C2: from mask certificates to the hypotheses of `periodic_ext` -/

lemma qn_comm (g a b : ℕ) : qn g a b = qn g b a := by
  unfold qn
  by_cases h1 : a ≤ b
  · by_cases h2 : b ≤ a
    · have h : a = b := by omega
      rw [h]
    · rw [if_pos h1, if_neg h2]
  · rw [if_neg h1, if_pos (show b ≤ a by omega)]

lemma Qn_qn (T a b : ℕ) : Qn T a b = qn (G T) a b := rfl

lemma qn_tri (a b : ℕ) (ha : a ≤ 1300) (hb : b ≤ 1300) : qn (trif 1301) a b = true := by
  unfold qn
  by_cases h : a ≤ b
  · rw [if_pos h, trif_spec 1301 b a (by omega) (by omega)]
    exact decide_eq_true ⟨by omega, h⟩
  · rw [if_neg h, trif_spec 1301 a b (by omega) (by omega)]
    exact decide_eq_true ⟨by omega, by omega⟩

lemma qn_and (X Y a b : ℕ) : qn (X &&& Y) a b = (qn X a b && qn Y a b) := by
  unfold qn
  by_cases h : a ≤ b
  · rw [if_pos h, if_pos h, if_pos h, Nat.testBit_and]
  · rw [if_neg h, if_neg h, if_neg h, Nat.testBit_and]

lemma qn_or (X Y a b : ℕ) : qn (X ||| Y) a b = (qn X a b || qn Y a b) := by
  unfold qn
  by_cases h : a ≤ b
  · rw [if_pos h, if_pos h, if_pos h, Nat.testBit_or]
  · rw [if_neg h, if_neg h, if_neg h, Nat.testBit_or]

lemma qn_xor (X Y a b : ℕ) : qn (X ^^^ Y) a b = (qn X a b ^^ qn Y a b) := by
  unfold qn
  by_cases h : a ≤ b
  · rw [if_pos h, if_pos h, if_pos h, Nat.testBit_xor]
  · rw [if_neg h, if_neg h, if_neg h, Nat.testBit_xor]

lemma qn_zero (a b : ℕ) : qn 0 a b = false := by
  unfold qn
  by_cases h : a ≤ b
  · rw [if_pos h]
    exact Nat.zero_testBit _
  · rw [if_neg h]
    exact Nat.zero_testBit _

lemma sub_qn (X Y a b : ℕ) (h : X &&& Y = X) (hx : qn X a b = true) : qn Y a b = true := by
  have e := qn_and X Y a b
  rw [h, hx, Bool.true_and] at e
  exact e.symm

lemma zero_qn (X Y a b : ℕ) (h : X &&& Y = 0) (hx : qn X a b = true) : qn Y a b = false := by
  have e := qn_and X Y a b
  rw [h, qn_zero, hx, Bool.true_and] at e
  exact e.symm

lemma xor_good (Gc a b : ℕ) (ha : a ≤ 1300) (hb : b ≤ 1300) (h : qn (trif 1301 ^^^ Gc) a b = false) :
    qn Gc a b = true := by
  rw [qn_xor, qn_tri a b ha hb] at h
  revert h
  generalize qn Gc a b = p
  cases p <;> decide

lemma xor_supp (Gc : ℕ) (hsup : Gc &&& trif 1301 = Gc) :
    ∀ y x, x < 1302 → ¬ (y ≤ 1300 ∧ x ≤ y) → (trif 1301 ^^^ Gc).testBit (y * 1302 + x) = false := by
  intro y x hx hn
  have ht : (trif 1301).testBit (y * 1302 + x) = false := by
    rw [trif_spec 1301 y x (by omega) hx]
    exact decide_eq_false (by omega)
  have hg : Gc.testBit (y * 1302 + x) = false := by
    cases hbit : Gc.testBit (y * 1302 + x) with
    | false => rfl
    | true =>
        have h2 := sub_bit Gc (trif 1301) _ hsup hbit
        rw [ht] at h2
        exact absurd h2 (by decide)
  rw [Nat.testBit_xor, ht, hg]
  rfl

/-- the moduli of the cells read by the cell `(a,b)` all divide `c` -/
def RD (m : ℕ → ℕ → ℕ) (c a b : ℕ) : Prop :=
  m a b ∣ c ∧ (a < 1300 → m (a + 1) b ∣ c) ∧
  (a = 1300 → (b < 429 → m 1157 b ∣ c) ∧ (429 ≤ b → m 1253 (b - 48) ∣ c)) ∧
  (a = 0 → m 1 b ∣ c) ∧ (0 < a → m (a - 1) b ∣ c) ∧ (b < 1300 → m a (b + 1) ∣ c) ∧
  (b = 1300 → (a < 429 → m 1157 a ∣ c) ∧ (429 ≤ a → m 1253 (a - 48) ∣ c)) ∧
  (b = 0 → m a 1 ∣ c) ∧ (0 < b → m a (b - 1) ∣ c)

lemma RD_oct (Gc Nc c : ℕ) (m : ℕ → ℕ → ℕ) (hsup : Gc &&& trif 1301 = Gc)
    (hrd : Nc &&& readers (trif 1301 ^^^ Gc) = 0) (gd : ∀ a b, qn Gc a b = true → m a b ∣ c)
    (a b : ℕ) (hab : a ≤ b) (hb : b ≤ 1300) (hN : qn Nc a b = true) : RD m c a b := by
  have hNb : Nc.testBit (b * 1302 + a) = true := by
    unfold qn at hN
    rw [if_pos hab] at hN
    exact hN
  have hr := and_zero_bit _ _ _ hrd hNb
  obtain ⟨c0, c1, c2, c3, c4⟩ := readers_bit _ a b (xor_supp Gc hsup) hab hb hr
  refine ⟨gd _ _ (xor_good Gc a b (by omega) hb c0), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    unfold nr at c1
    rw [if_neg (by omega)] at c1
    exact gd _ _ (xor_good Gc (a + 1) b (by omega) hb c1)
  · intro h
    unfold nr at c1
    rw [if_pos h, sbad_bit _ b hb] at c1
    constructor
    · intro h4
      rw [if_pos h4] at c1
      exact gd _ _ (xor_good Gc 1157 b (by omega) hb c1)
    · intro h4
      rw [if_neg (by omega)] at c1
      exact gd _ _ (xor_good Gc 1253 (b - 48) (by omega) (by omega) c1)
  · intro h
    unfold nl at c2
    rw [if_pos h] at c2
    exact gd _ _ (xor_good Gc 1 b (by omega) hb c2)
  · intro h
    unfold nl at c2
    rw [if_neg (by omega)] at c2
    exact gd _ _ (xor_good Gc (a - 1) b (by omega) hb c2)
  · intro h
    unfold nu at c3
    rw [if_neg (by omega)] at c3
    exact gd _ _ (xor_good Gc a (b + 1) (by omega) (by omega) c3)
  · intro h
    unfold nu at c3
    rw [if_pos h, sbad_bit _ a (by omega)] at c3
    constructor
    · intro h4
      rw [if_pos h4] at c3
      exact gd _ _ (xor_good Gc 1157 a (by omega) (by omega) c3)
    · intro h4
      rw [if_neg (by omega)] at c3
      exact gd _ _ (xor_good Gc 1253 (a - 48) (by omega) (by omega) c3)
  · intro h
    unfold nd at c4
    rw [if_pos h] at c4
    exact gd _ _ (xor_good Gc a 1 (by omega) (by omega) c4)
  · intro h
    unfold nd at c4
    rw [if_neg (by omega)] at c4
    exact gd _ _ (xor_good Gc a (b - 1) (by omega) (by omega) c4)

lemma RD_swap (m : ℕ → ℕ → ℕ) (hm : ∀ a b, m a b = m b a) (c a b : ℕ) (h : RD m c b a) : RD m c a b := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨?_, ?_, h6, ?_, ?_, ?_, h2, ?_, ?_⟩
  · rw [hm a b]; exact h0
  · intro h; rw [hm (a + 1) b]; exact h5 h
  · intro h; rw [hm 1 b]; exact h7 h
  · intro h; rw [hm (a - 1) b]; exact h8 h
  · intro h; rw [hm a (b + 1)]; exact h1 h
  · intro h; rw [hm a 1]; exact h3 h
  · intro h; rw [hm a (b - 1)]; exact h4 h

/-- modulus of a cell: the first of 4, 144, 100, 28, 44 whose mask contains the cell -/
def mf (A B C D : ℕ) (a b : ℕ) : ℕ :=
  if qn A a b = true then 4 else if qn B a b = true then 144 else if qn C a b = true then 100
  else if qn D a b = true then 28 else 44

lemma mf_comm (A B C D a b : ℕ) : mf A B C D a b = mf A B C D b a := by
  unfold mf
  rw [qn_comm A a b, qn_comm B a b, qn_comm C a b, qn_comm D a b]

lemma mf_pos (A B C D a b : ℕ) : 0 < mf A B C D a b := by
  unfold mf
  split_ifs <;> norm_num

lemma mf_le (A B C D a b : ℕ) : mf A B C D a b ≤ 144 := by
  unfold mf
  split_ifs <;> norm_num

lemma mf_mem (A B C D E a b : ℕ) (ha : a ≤ 1300) (hb : b ≤ 1300)
    (hcov : A ||| B ||| C ||| D ||| E = trif 1301) :
    (mf A B C D a b = 4 ∧ qn A a b = true) ∨ (mf A B C D a b = 144 ∧ qn B a b = true) ∨
    (mf A B C D a b = 100 ∧ qn C a b = true) ∨ (mf A B C D a b = 28 ∧ qn D a b = true) ∨
    (mf A B C D a b = 44 ∧ qn E a b = true) := by
  unfold mf
  by_cases h1 : qn A a b = true
  · left; rw [if_pos h1]; exact ⟨rfl, h1⟩
  · by_cases h2 : qn B a b = true
    · right; left; rw [if_neg h1, if_pos h2]; exact ⟨rfl, h2⟩
    · by_cases h3 : qn C a b = true
      · right; right; left; rw [if_neg h1, if_neg h2, if_pos h3]; exact ⟨rfl, h3⟩
      · by_cases h4 : qn D a b = true
        · right; right; right; left; rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4]; exact ⟨rfl, h4⟩
        · right; right; right; right
          rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4]
          refine ⟨rfl, ?_⟩
          have ht := qn_tri a b ha hb
          rw [← hcov, qn_or, qn_or, qn_or, qn_or] at ht
          rw [Bool.not_eq_true] at h1 h2 h3 h4
          rw [h1, h2, h3, h4] at ht
          simpa using ht

lemma gd4 (A B C D a b : ℕ) (h : qn A a b = true) : mf A B C D a b ∣ 4 := by
  unfold mf
  rw [if_pos h]

lemma gd144 (A B C D a b : ℕ) (h : qn B a b = true) : mf A B C D a b ∣ 144 := by
  unfold mf
  by_cases h1 : qn A a b = true
  · rw [if_pos h1]; decide
  · rw [if_neg h1, if_pos h]

lemma gd100 (A B C D a b : ℕ) (x1 : (B &&& C) &&& A = B &&& C) (h : qn C a b = true) :
    mf A B C D a b ∣ 100 := by
  unfold mf
  by_cases h1 : qn A a b = true
  · rw [if_pos h1]; decide
  · by_cases h2 : qn B a b = true
    · exact absurd (sub_qn _ _ a b x1 (by rw [qn_and, h2, h]; rfl)) h1
    · rw [if_neg h1, if_neg h2, if_pos h]

lemma gd28 (A B C D a b : ℕ) (x2 : (B &&& D) &&& A = B &&& D) (x4 : (C &&& D) &&& A = C &&& D)
    (h : qn D a b = true) : mf A B C D a b ∣ 28 := by
  unfold mf
  by_cases h1 : qn A a b = true
  · rw [if_pos h1]; decide
  · by_cases h2 : qn B a b = true
    · exact absurd (sub_qn _ _ a b x2 (by rw [qn_and, h2, h]; rfl)) h1
    · by_cases h3 : qn C a b = true
      · exact absurd (sub_qn _ _ a b x4 (by rw [qn_and, h3, h]; rfl)) h1
      · rw [if_neg h1, if_neg h2, if_neg h3, if_pos h]

lemma gd44 (A B C D E a b : ℕ) (x3 : (B &&& E) &&& A = B &&& E) (x5 : (C &&& E) &&& A = C &&& E)
    (x6 : (D &&& E) &&& A = D &&& E) (h : qn E a b = true) : mf A B C D a b ∣ 44 := by
  unfold mf
  by_cases h1 : qn A a b = true
  · rw [if_pos h1]; decide
  · by_cases h2 : qn B a b = true
    · exact absurd (sub_qn _ _ a b x3 (by rw [qn_and, h2, h]; rfl)) h1
    · by_cases h3 : qn C a b = true
      · exact absurd (sub_qn _ _ a b x5 (by rw [qn_and, h3, h]; rfl)) h1
      · by_cases h4 : qn D a b = true
        · exact absurd (sub_qn _ _ a b x6 (by rw [qn_and, h4, h]; rfl)) h1
        · rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4]

/-- the mask certificate for the window `[TB, TB+292]` started in the state `s0` -/
structure Cert (TB : ℕ) (s0 : S3) where
  G4 : ℕ
  G144 : ℕ
  G100 : ℕ
  G28 : ℕ
  G44 : ℕ
  N4 : ℕ
  N144 : ℕ
  N100 : ℕ
  N28 : ℕ
  N44 : ℕ
  sup4 : G4 &&& trif 1301 = G4
  sup144 : G144 &&& trif 1301 = G144
  sup100 : G100 &&& trif 1301 = G100
  sup28 : G28 &&& trif 1301 = G28
  sup44 : G44 &&& trif 1301 = G44
  per4 : ∀ k, k < 289 → ((iter3 k TB s0).g ^^^ (iter3 (k + 4) TB s0).g) &&& G4 = 0
  per144 : ∀ k, k < 149 → ((iter3 k TB s0).g ^^^ (iter3 (k + 144) TB s0).g) &&& G144 = 0
  per100 : ∀ k, k < 193 → ((iter3 k TB s0).g ^^^ (iter3 (k + 100) TB s0).g) &&& G100 = 0
  per28 : ∀ k, k < 265 → ((iter3 k TB s0).g ^^^ (iter3 (k + 28) TB s0).g) &&& G28 = 0
  per44 : ∀ k, k < 249 → ((iter3 k TB s0).g ^^^ (iter3 (k + 44) TB s0).g) &&& G44 = 0
  cov : G4 ||| G144 ||| G100 ||| G28 ||| G44 = trif 1301
  rd4 : N4 &&& readers (trif 1301 ^^^ G4) = 0
  rd144 : N144 &&& readers (trif 1301 ^^^ G144) = 0
  rd100 : N100 &&& readers (trif 1301 ^^^ G100) = 0
  rd28 : N28 &&& readers (trif 1301 ^^^ G28) = 0
  rd44 : N44 &&& readers (trif 1301 ^^^ G44) = 0
  x1 : (G144 &&& G100) &&& G4 = G144 &&& G100
  x2 : (G144 &&& G28) &&& G4 = G144 &&& G28
  x3 : (G144 &&& G44) &&& G4 = G144 &&& G44
  x4 : (G100 &&& G28) &&& G4 = G100 &&& G28
  x5 : (G100 &&& G44) &&& G4 = G100 &&& G44
  x6 : (G28 &&& G44) &&& G4 = G28 &&& G44
  covN : N4 ||| N144 ||| N100 ||| N28 ||| N44 = trif 1301
  idA : rowp (trif 1301 ^^^ G144) 1300 0 1301 = 0
  idB : rowp (trif 1301 ^^^ G144) 1156 0 429 = 0
  idC : rowp (trif 1301 ^^^ G144) 1252 381 872 = 0
  idD380 : segp (trif 1301 ^^^ G144) 1157 380 144 = 0
  idD381 : segp (trif 1301 ^^^ G144) 1157 381 144 = 0
  idD428 : segp (trif 1301 ^^^ G144) 1157 428 144 = 0
  idD429 : segp (trif 1301 ^^^ G144) 1157 429 144 = 0
  hc1 : G4.testBit 9116 = true
  hc2 : G4.testBit 10419 = true
  hc3 : G4.testBit 14325 = true
  hc4 : G4.testBit 15628 = true

def mC {TB : ℕ} {s0 : S3} (C : Cert TB s0) : ℕ → ℕ → ℕ := mf C.G4 C.G144 C.G100 C.G28
def MC {TB : ℕ} {s0 : S3} (C : Cert TB s0) : ℕ → ℕ → ℕ := mf C.N4 C.N144 C.N100 C.N28

lemma all_hyp {TB : ℕ} {s0 : S3} (C : Cert TB s0) (a b : ℕ) (ha : a ≤ 1300) (hb : b ≤ 1300) :
    RD (mC C) (MC C a b) a b := by
  have key : ∀ a b, a ≤ b → b ≤ 1300 → RD (mC C) (MC C a b) a b := by
    intro a b hab hb
    rcases mf_mem C.N4 C.N144 C.N100 C.N28 C.N44 a b (by omega) hb C.covN with
      ⟨hM, hN⟩ | ⟨hM, hN⟩ | ⟨hM, hN⟩ | ⟨hM, hN⟩ | ⟨hM, hN⟩
    · have hM' : MC C a b = 4 := hM
      rw [hM']
      exact RD_oct C.G4 C.N4 4 (mC C) C.sup4 C.rd4 (fun p q h => gd4 _ _ _ _ p q h) a b hab hb hN
    · have hM' : MC C a b = 144 := hM
      rw [hM']
      exact RD_oct C.G144 C.N144 144 (mC C) C.sup144 C.rd144 (fun p q h => gd144 _ _ _ _ p q h) a b hab hb hN
    · have hM' : MC C a b = 100 := hM
      rw [hM']
      exact RD_oct C.G100 C.N100 100 (mC C) C.sup100 C.rd100 (fun p q h => gd100 _ _ _ _ p q C.x1 h) a b hab
        hb hN
    · have hM' : MC C a b = 28 := hM
      rw [hM']
      exact RD_oct C.G28 C.N28 28 (mC C) C.sup28 C.rd28 (fun p q h => gd28 _ _ _ _ p q C.x2 C.x4 h) a b hab hb
        hN
    · have hM' : MC C a b = 44 := hM
      rw [hM']
      exact RD_oct C.G44 C.N44 44 (mC C) C.sup44 C.rd44
        (fun p q h => gd44 _ _ _ _ C.G44 p q C.x3 C.x5 C.x6 h) a b hab hb hN
  by_cases hab : a ≤ b
  · exact key a b hab hb
  · have h := key b a (by omega) ha
    have e : MC C a b = MC C b a := mf_comm _ _ _ _ a b
    rw [e]
    exact RD_swap (mC C) (fun p q => mf_comm _ _ _ _ p q) _ a b h


lemma cert_hW {TB : ℕ} {s0 : S3} (hs : st TB = s0) (C : Cert TB s0) :
    ∀ a b, a ≤ 1300 → b ≤ 1300 → ∀ k, k + mC C a b ≤ 292 →
      Qn (TB + k) a b = Qn (TB + k + mC C a b) a b := by
  intro a b ha hb k hk
  have key : ∀ (Gc c : ℕ),
      (∀ k, k + c ≤ 292 → ((iter3 k TB s0).g ^^^ (iter3 (k + c) TB s0).g) &&& Gc = 0) →
      qn Gc a b = true → k + c ≤ 292 → Qn (TB + k) a b = Qn (TB + k + c) a b := by
    intro Gc c hp hg hkc
    have e := hp k hkc
    rw [Qn_qn, Qn_qn, G_iter TB k s0 hs, show TB + k + c = TB + (k + c) by omega, G_iter TB (k + c) s0 hs]
    have z := zero_qn Gc ((iter3 k TB s0).g ^^^ (iter3 (k + c) TB s0).g) a b
      (by rw [Nat.land_comm]; exact e) hg
    rw [qn_xor] at z
    revert z
    generalize qn (iter3 k TB s0).g a b = p
    generalize qn (iter3 (k + c) TB s0).g a b = q
    cases p <;> cases q <;> decide
  rcases mf_mem C.G4 C.G144 C.G100 C.G28 C.G44 a b ha hb C.cov with
    ⟨hm, hg⟩ | ⟨hm, hg⟩ | ⟨hm, hg⟩ | ⟨hm, hg⟩ | ⟨hm, hg⟩
  · have hm' : mC C a b = 4 := hm
    rw [hm'] at hk ⊢
    exact key C.G4 4 (fun k hk => C.per4 k (by omega)) hg hk
  · have hm' : mC C a b = 144 := hm
    rw [hm'] at hk ⊢
    exact key C.G144 144 (fun k hk => C.per144 k (by omega)) hg hk
  · have hm' : mC C a b = 100 := hm
    rw [hm'] at hk ⊢
    exact key C.G100 100 (fun k hk => C.per100 k (by omega)) hg hk
  · have hm' : mC C a b = 28 := hm
    rw [hm'] at hk ⊢
    exact key C.G28 28 (fun k hk => C.per28 k (by omega)) hg hk
  · have hm' : mC C a b = 44 := hm
    rw [hm'] at hk ⊢
    exact key C.G44 44 (fun k hk => C.per44 k (by omega)) hg hk

lemma cert_per {TB : ℕ} {s0 : S3} (hTB : 240 ≤ TB) (hs : st TB = s0) (C : Cert TB s0) :
    ∀ s a b, a ≤ 1300 → b ≤ 1300 → Qn (TB + 144 + s) a b = Qn (TB + 144 + s % mC C a b) a b :=
  periodic_ext TB 292 (mC C) (MC C) hTB (by norm_num) (fun a b => mf_pos _ _ _ _ a b) (cert_hW hs C)
    (fun a b ha hb => ⟨(all_hyp C a b ha hb).1, mf_pos _ _ _ _ a b, by
      have h := mf_le C.N4 C.N144 C.N100 C.N28 a b
      unfold MC
      omega⟩)
    (fun a b ha hb => ⟨(all_hyp C a b ha hb).2.1, (all_hyp C a b ha hb).2.2.1⟩)
    (fun a b ha hb => ⟨(all_hyp C a b ha hb).2.2.2.1, (all_hyp C a b ha hb).2.2.2.2.1⟩)
    (fun a b ha hb => ⟨(all_hyp C a b ha hb).2.2.2.2.2.1, (all_hyp C a b ha hb).2.2.2.2.2.2.1⟩)
    (fun a b ha hb => ⟨(all_hyp C a b ha hb).2.2.2.2.2.2.2.1, (all_hyp C a b ha hb).2.2.2.2.2.2.2.2⟩)

lemma rowp_zero (g r c0 w : ℕ) (h : rowp g r c0 w = 0) (j : ℕ) (hj : j < w) :
    g.testBit (r * 1302 + c0 + j) = false := by
  have h2 := congrArg (fun z => Nat.testBit z j) h
  simp only [rowp, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, decide_eq_true hj, Bool.true_and,
    Nat.zero_testBit] at h2
  exact h2

lemma segp_zero (g r0 c K : ℕ) (h : segp g r0 c K = 0) (k : ℕ) (hk : k < K) :
    g.testBit (r0 * 1302 + c + (k * 1302 + 0)) = false := by
  have h2 := congrArg (fun z => Nat.testBit z (k * 1302 + 0)) h
  simp only [segp, Nat.testBit_and, Nat.testBit_shiftRight, Nat.zero_testBit] at h2
  rw [col0f_spec K k 0 (by omega), decide_eq_true (show k < K ∧ 0 = 0 from ⟨hk, rfl⟩), Bool.and_true] at h2
  exact h2

lemma dvd144_of_bit {TB : ℕ} {s0 : S3} (C : Cert TB s0) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ 1300)
    (h : (trif 1301 ^^^ C.G144).testBit (b * 1302 + a) = false) : mC C a b ∣ 144 := by
  have hq : qn (trif 1301 ^^^ C.G144) a b = false := by
    unfold qn
    rw [if_pos hab]
    exact h
  exact gd144 _ _ _ _ a b (xor_good C.G144 a b (by omega) hb hq)

lemma QshiftZ {TB : ℕ} {s0 : S3} (C : Cert TB s0) (per : ∀ s a b, a ≤ 1300 → b ≤ 1300 → Qn (TB + 144 + s) a b = Qn (TB + 144 + s % mC C a b) a b)
    (x y : ℤ) (a b : ℕ) (hx : x = a) (hy : y = b) (ha : a ≤ 1300) (hb : b ≤ 1300)
    (hd : mC C a b ∣ 144) (s δ : ℕ) :
    Q (TB + 144 + s + δ) x y = Q (TB + 144 + s % 144 + δ) x y := by
  rw [hx, hy, Q_cast, Q_cast, show TB + 144 + s + δ = TB + 144 + (δ + s) by omega, per (δ + s) a b ha hb,
    show TB + 144 + s % 144 + δ = TB + 144 + (δ + s % 144) by omega, per (δ + s % 144) a b ha hb,
    mod_help δ s 144 (mC C a b) hd]

lemma QshiftZ0 {TB : ℕ} {s0 : S3} (C : Cert TB s0) (per : ∀ s a b, a ≤ 1300 → b ≤ 1300 → Qn (TB + 144 + s) a b = Qn (TB + 144 + s % mC C a b) a b)
    (x y : ℤ) (a b : ℕ) (hx : x = a) (hy : y = b) (ha : a ≤ 1300) (hb : b ≤ 1300)
    (hd : mC C a b ∣ 144) (s : ℕ) :
    Q (TB + 144 + s) x y = Q (TB + 144 + s % 144) x y :=
  QshiftZ C per x y a b hx hy ha hb hd s 0

lemma ids_per {TB : ℕ} {s0 : S3} (C : Cert TB s0) (per : ∀ s a b, a ≤ 1300 → b ≤ 1300 → Qn (TB + 144 + s) a b = Qn (TB + 144 + s % mC C a b) a b)
    (s : ℕ) (h0 : IdsQ (TB + 144 + s % 144)) : IdsQ (TB + 144 + s) := by
  obtain ⟨a1, a3, a4, b1, b2, b3⟩ := h0
  have dA : ∀ j, j ≤ 1300 → mC C 1300 j ∣ 144 := by
    intro j hj
    rw [show mC C 1300 j = mC C j 1300 from mf_comm _ _ _ _ _ _]
    exact dvd144_of_bit C j 1300 hj (by norm_num) (by
      have h3 := rowp_zero _ _ _ _ C.idA j (by omega)
      rw [show 1300 * 1302 + 0 + j = 1300 * 1302 + j by omega] at h3
      exact h3)
  have dB : ∀ j, j < 429 → mC C 1156 j ∣ 144 := by
    intro j hj
    rw [show mC C 1156 j = mC C j 1156 from mf_comm _ _ _ _ _ _]
    exact dvd144_of_bit C j 1156 (by omega) (by norm_num) (by
      have h3 := rowp_zero _ _ _ _ C.idB j hj
      rw [show 1156 * 1302 + 0 + j = 1156 * 1302 + j by omega] at h3
      exact h3)
  have dC : ∀ j, 381 ≤ j → j ≤ 1252 → mC C 1252 j ∣ 144 := by
    intro j h1 h2
    rw [show mC C 1252 j = mC C j 1252 from mf_comm _ _ _ _ _ _]
    exact dvd144_of_bit C j 1252 h2 (by norm_num) (by
      have h3 := rowp_zero _ _ _ _ C.idC (j - 381) (by omega)
      rw [show 1252 * 1302 + 381 + (j - 381) = 1252 * 1302 + j by omega] at h3
      exact h3)
  have dD380 : ∀ r, 1157 ≤ r → r ≤ 1300 → mC C r 380 ∣ 144 := by
    intro r h1 h2
    rw [show mC C r 380 = mC C 380 r from mf_comm _ _ _ _ _ _]
    exact dvd144_of_bit C 380 r (by omega) h2 (by
      have h3 := segp_zero _ _ _ _ C.idD380 (r - 1157) (by omega)
      rw [show 1157 * 1302 + 380 + ((r - 1157) * 1302 + 0) = r * 1302 + 380 by omega] at h3
      exact h3)
  have dD381 : ∀ r, 1157 ≤ r → r ≤ 1300 → mC C r 381 ∣ 144 := by
    intro r h1 h2
    rw [show mC C r 381 = mC C 381 r from mf_comm _ _ _ _ _ _]
    exact dvd144_of_bit C 381 r (by omega) h2 (by
      have h3 := segp_zero _ _ _ _ C.idD381 (r - 1157) (by omega)
      rw [show 1157 * 1302 + 381 + ((r - 1157) * 1302 + 0) = r * 1302 + 381 by omega] at h3
      exact h3)
  have dD428 : ∀ r, 1157 ≤ r → r ≤ 1300 → mC C r 428 ∣ 144 := by
    intro r h1 h2
    rw [show mC C r 428 = mC C 428 r from mf_comm _ _ _ _ _ _]
    exact dvd144_of_bit C 428 r (by omega) h2 (by
      have h3 := segp_zero _ _ _ _ C.idD428 (r - 1157) (by omega)
      rw [show 1157 * 1302 + 428 + ((r - 1157) * 1302 + 0) = r * 1302 + 428 by omega] at h3
      exact h3)
  have dD429 : ∀ r, 1157 ≤ r → r ≤ 1300 → mC C r 429 ∣ 144 := by
    intro r h1 h2
    rw [show mC C r 429 = mC C 429 r from mf_comm _ _ _ _ _ _]
    exact dvd144_of_bit C 429 r (by omega) h2 (by
      have h3 := segp_zero _ _ _ _ C.idD429 (r - 1157) (by omega)
      rw [show 1157 * 1302 + 429 + ((r - 1157) * 1302 + 0) = r * 1302 + 429 by omega] at h3
      exact h3)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy0 hy
    obtain ⟨c, hc⟩ : ∃ c : ℕ, y = c := ⟨y.toNat, by omega⟩
    rw [QshiftZ C per 1300 y 1300 c (by norm_num) hc (by norm_num) (by omega) (dA c (by omega)) s 144,
      QshiftZ0 C per 1156 y 1156 c (by norm_num) hc (by norm_num) (by omega) (dB c (by omega)) s]
    exact a1 y hy0 hy
  · intro x hxa hxb
    obtain ⟨c, hc⟩ : ∃ c : ℕ, x = (c : ℤ) + 1157 := ⟨(x - 1157).toNat, by omega⟩
    rw [QshiftZ C per (x + 96) 381 (c + 1253) 381 (by rw [hc]; push_cast; ring) (by norm_num) (by omega)
        (by norm_num) (dD381 (c + 1253) (by omega) (by omega)) s 48,
      QshiftZ0 C per x 429 (c + 1157) 429 (by rw [hc]; push_cast; ring) (by norm_num) (by omega)
        (by norm_num) (dD429 (c + 1157) (by omega) (by omega)) s]
    exact a3 x hxa hxb
  · intro x hxa hxb
    obtain ⟨c, hc⟩ : ∃ c : ℕ, x = (c : ℤ) + 1205 := ⟨(x - 1205).toNat, by omega⟩
    rw [QshiftZ0 C per (x - 48) 381 (c + 1157) 381 (by rw [hc]; push_cast; ring) (by norm_num) (by omega)
        (by norm_num) (dD381 (c + 1157) (by omega) (by omega)) s,
      QshiftZ C per x 429 (c + 1205) 429 (by rw [hc]; push_cast; ring) (by norm_num) (by omega)
        (by norm_num) (dD429 (c + 1205) (by omega) (by omega)) s 96]
    exact a4 x hxa hxb
  · intro y hya hyb
    obtain ⟨c, hc⟩ : ∃ c : ℕ, y = (c : ℤ) + 381 := ⟨(y - 381).toNat, by omega⟩
    rw [QshiftZ C per 1300 (y + 48) 1300 (c + 429) (by norm_num) (by rw [hc]; push_cast; ring) (by norm_num)
        (by omega) (dA (c + 429) (by omega)) s 96,
      QshiftZ0 C per 1252 y 1252 (c + 381) (by norm_num) (by rw [hc]; push_cast; ring) (by norm_num)
        (by omega) (dC (c + 381) (by omega) (by omega)) s]
    exact b1 y hya hyb
  · intro a haa hab
    obtain ⟨c, hc⟩ : ∃ c : ℕ, a = (c : ℤ) + 1157 := ⟨(a - 1157).toNat, by omega⟩
    rw [QshiftZ C per (a + 48) 428 (c + 1205) 428 (by rw [hc]; push_cast; ring) (by norm_num) (by omega)
        (by norm_num) (dD428 (c + 1205) (by omega) (by omega)) s 96,
      QshiftZ0 C per a 380 (c + 1157) 380 (by rw [hc]; push_cast; ring) (by norm_num) (by omega)
        (by norm_num) (dD380 (c + 1157) (by omega) (by omega)) s]
    exact b2 a haa hab
  · intro a haa hab
    obtain ⟨c, hc⟩ : ∃ c : ℕ, a = (c : ℤ) + 1253 := ⟨(a - 1253).toNat, by omega⟩
    rw [QshiftZ0 C per (a - 96) 428 (c + 1157) 428 (by rw [hc]; push_cast; ring) (by norm_num) (by omega)
        (by norm_num) (dD428 (c + 1157) (by omega) (by omega)) s,
      QshiftZ C per a 380 (c + 1253) 380 (by rw [hc]; push_cast; ring) (by norm_num) (by omega)
        (by norm_num) (dD380 (c + 1253) (by omega) (by omega)) s 48]
    exact b3 a haa hab

lemma H_per {TB : ℕ} {s0 : S3} (C : Cert TB s0) (per : ∀ s a b, a ≤ 1300 → b ≤ 1300 → Qn (TB + 144 + s) a b = Qn (TB + 144 + s % mC C a b) a b)
    (hTB : 240 ≤ TB) (hfinH : ∀ T, T < TB + 148 → hok T (G T) = true) :
    ∀ T, 30 ≤ T → (T % 2 = 1 → ¬ (Q T 7 2 = true ∧ Q T 8 3 = true) ∧ Q T 11 3 = false) ∧
      (T % 2 = 0 → (Q T 11 3 = true ∨ Q T 12 4 = true)) := by
  intro T h30
  by_cases hT : T < TB + 148
  · exact hok_spec T (hfinH T hT) h30
  · obtain ⟨s, rfl⟩ : ∃ s, T = TB + 144 + s := ⟨T - TB - 144, by omega⟩
    have m4 : ∀ (x y : ℤ) (a b : ℕ), x = a → y = b → a ≤ 1300 → b ≤ 1300 → b ≤ a →
        C.G4.testBit (a * 1302 + b) = true → Q (TB + 144 + s) x y = Q (TB + 144 + s % 4) x y := by
      intro x y a b hx hy ha hb hba hbit
      have hq : qn C.G4 a b = true := by
        rw [qn_comm]
        unfold qn
        rw [if_pos hba]
        exact hbit
      have hm : mC C a b = 4 := by
        unfold mC mf
        rw [if_pos hq]
      have e := per s a b ha hb
      rw [hm] at e
      rw [hx, hy, Q_cast, Q_cast]
      exact e
    have e72 := m4 7 2 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) C.hc1
    have e83 := m4 8 3 8 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) C.hc2
    have e113 := m4 11 3 11 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) C.hc3
    have e124 := m4 12 4 12 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) C.hc4
    have h0 := hok_spec (TB + 144 + s % 4) (hfinH _ (by omega)) (by omega)
    rw [e72, e83, e113, e124]
    constructor
    · intro ho
      exact h0.1 (by omega)
    · intro he
      exact h0.2 (by omega)

/-- H1, H2, H3 for all `t ≥ 30` from a mask certificate and the finite part of the computation. -/
theorem H123_cert (TB : ℕ) (s0 : S3) (hTB : 240 ≤ TB) (hs : st TB = s0) (C : Cert TB s0)
    (hfin : ∀ n, 1 ≤ n → n < TB + 288 → IdsQ n) (hfinH : ∀ T, T < TB + 148 → hok T (G T) = true) :
    (∀ t : ℕ, 30 ≤ t → t % 2 = 1 → ¬ (cell 541 t 7 2 = true ∧ cell 541 t 8 3 = true)) ∧
    (∀ t : ℕ, 30 ≤ t → t % 2 = 1 → cell 541 t 11 3 = false) ∧
    (∀ t : ℕ, 30 ≤ t → t % 2 = 0 → (cell 541 t 11 3 = true ∨ cell 541 t 12 4 = true)) := by
  have per := cert_per hTB hs C
  have ids : ∀ n, 1 ≤ n → IdsQ n := by
    intro n hn
    by_cases h : n < TB + 288
    · exact hfin n hn h
    · obtain ⟨s, rfl⟩ : ∃ s, n = TB + 144 + s := ⟨n - TB - 144, by omega⟩
      exact ids_per C per s (hfin _ (by omega) (by omega))
  have hH := H_per C per hTB hfinH
  exact H123_of_machine (fun n hn => (ids n hn).1) (fun n hn => (ids n hn).2.1)
    (fun n hn => (ids n hn).2.2.1) (fun n hn => (ids n hn).2.2.2.1) (fun n hn => (ids n hn).2.2.2.2.1)
    (fun n hn => (ids n hn).2.2.2.2.2)
    (fun T h30 ho => ((hH T h30).1 ho).1) (fun T h30 ho => ((hH T h30).1 ho).2)
    (fun T h30 he => (hH T h30).2 he)


/-! ### The finite computation.  The states every 250 steps are produced by the elaborator (they are not written in this
file) and each of them is checked by the kernel. -/

def ini : S3 := ⟨2 ^ 0, 0, 0⟩

def chunkokg (d t : ℕ) (s : S3) : Prop :=
  ∀ j, j < d → (decide (t + j = 0) || (idok (iter3 j t s).g (iter3 (j + 48) t s).g (iter3 (j + 96) t s).g
    (iter3 (j + 144) t s).g && hok (t + j) (iter3 j t s).g)) = true

lemma chunk_idsg (d t : ℕ) (s : S3) (hs : st t = s) (h : chunkokg d t s) :
    ∀ n, 1 ≤ n → t ≤ n → n < t + d → IdsQ n ∧ hok n (G n) = true := by
  intro n h0 h1 h2
  obtain ⟨j, rfl⟩ : ∃ j, n = t + j := ⟨n - t, by omega⟩
  have hj := h j (by omega)
  rw [Bool.or_eq_true] at hj
  rcases hj with hj | hj
  · exact absurd (of_decide_eq_true hj) (by omega)
  · rw [Bool.and_eq_true] at hj
    refine ⟨IdsQ_of_idok (t + j) ?_, ?_⟩
    · rw [G_iter t j s hs, show t + j + 48 = t + (j + 48) by omega, G_iter t (j + 48) s hs,
        show t + j + 96 = t + (j + 96) by omega, G_iter t (j + 96) s hs,
        show t + j + 144 = t + (j + 144) by omega, G_iter t (j + 144) s hs]
      exact hj.1
    · rw [G_iter t j s hs]
      exact hj.2

lemma st_0 : st 0 = ini := rfl

lemma S3_mk_eq (s : S3) (a b c : ℕ) (ha : a = s.g) (hb : b = s.re) (hc : c = s.rd) : s = S3.mk a b c := by
  subst ha hb hc
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckg1 : {n : ℕ // n = (iter3 100 0 ini).g} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckre1 : {n : ℕ // n = (iter3 100 0 ini).re} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckrd1 : {n : ℕ // n = (iter3 100 0 ini).rd} := ⟨_, by conv => rhs; whnf⟩

lemma step_0 : iter3 100 0 ini = (S3.mk ckg1.1 ckre1.1 ckrd1.1) :=
  S3_mk_eq (iter3 100 0 ini) _ _ _ ckg1.2 ckre1.2 ckrd1.2

lemma st_100 : st 100 = (S3.mk ckg1.1 ckre1.1 ckrd1.1) := by
  have h := st_add 100 0
  rw [st_0] at h
  exact h.trans step_0

set_option maxRecDepth 1000000 in
lemma ok_0 : chunkokg 100 0 ini := by
  unfold chunkokg
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckg2 : {n : ℕ // n = (iter3 100 100 (S3.mk ckg1.1 ckre1.1 ckrd1.1)).g} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckre2 : {n : ℕ // n = (iter3 100 100 (S3.mk ckg1.1 ckre1.1 ckrd1.1)).re} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckrd2 : {n : ℕ // n = (iter3 100 100 (S3.mk ckg1.1 ckre1.1 ckrd1.1)).rd} := ⟨_, by conv => rhs; whnf⟩

lemma step_100 : iter3 100 100 (S3.mk ckg1.1 ckre1.1 ckrd1.1) = (S3.mk ckg2.1 ckre2.1 ckrd2.1) :=
  S3_mk_eq (iter3 100 100 (S3.mk ckg1.1 ckre1.1 ckrd1.1)) _ _ _ ckg2.2 ckre2.2 ckrd2.2

lemma st_200 : st 200 = (S3.mk ckg2.1 ckre2.1 ckrd2.1) := by
  have h := st_add 100 100
  rw [st_100] at h
  exact h.trans step_100

set_option maxRecDepth 1000000 in
lemma ok_100 : chunkokg 100 100 (S3.mk ckg1.1 ckre1.1 ckrd1.1) := by
  unfold chunkokg
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckg3 : {n : ℕ // n = (iter3 100 200 (S3.mk ckg2.1 ckre2.1 ckrd2.1)).g} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckre3 : {n : ℕ // n = (iter3 100 200 (S3.mk ckg2.1 ckre2.1 ckrd2.1)).re} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckrd3 : {n : ℕ // n = (iter3 100 200 (S3.mk ckg2.1 ckre2.1 ckrd2.1)).rd} := ⟨_, by conv => rhs; whnf⟩

lemma step_200 : iter3 100 200 (S3.mk ckg2.1 ckre2.1 ckrd2.1) = (S3.mk ckg3.1 ckre3.1 ckrd3.1) :=
  S3_mk_eq (iter3 100 200 (S3.mk ckg2.1 ckre2.1 ckrd2.1)) _ _ _ ckg3.2 ckre3.2 ckrd3.2

lemma st_300 : st 300 = (S3.mk ckg3.1 ckre3.1 ckrd3.1) := by
  have h := st_add 100 200
  rw [st_200] at h
  exact h.trans step_200

set_option maxRecDepth 1000000 in
lemma ok_200 : chunkokg 100 200 (S3.mk ckg2.1 ckre2.1 ckrd2.1) := by
  unfold chunkokg
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckg4 : {n : ℕ // n = (iter3 100 300 (S3.mk ckg3.1 ckre3.1 ckrd3.1)).g} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckre4 : {n : ℕ // n = (iter3 100 300 (S3.mk ckg3.1 ckre3.1 ckrd3.1)).re} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckrd4 : {n : ℕ // n = (iter3 100 300 (S3.mk ckg3.1 ckre3.1 ckrd3.1)).rd} := ⟨_, by conv => rhs; whnf⟩

lemma step_300 : iter3 100 300 (S3.mk ckg3.1 ckre3.1 ckrd3.1) = (S3.mk ckg4.1 ckre4.1 ckrd4.1) :=
  S3_mk_eq (iter3 100 300 (S3.mk ckg3.1 ckre3.1 ckrd3.1)) _ _ _ ckg4.2 ckre4.2 ckrd4.2

lemma st_400 : st 400 = (S3.mk ckg4.1 ckre4.1 ckrd4.1) := by
  have h := st_add 100 300
  rw [st_300] at h
  exact h.trans step_300

set_option maxRecDepth 1000000 in
lemma ok_300 : chunkokg 100 300 (S3.mk ckg3.1 ckre3.1 ckrd3.1) := by
  unfold chunkokg
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckg5 : {n : ℕ // n = (iter3 100 400 (S3.mk ckg4.1 ckre4.1 ckrd4.1)).g} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckre5 : {n : ℕ // n = (iter3 100 400 (S3.mk ckg4.1 ckre4.1 ckrd4.1)).re} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckrd5 : {n : ℕ // n = (iter3 100 400 (S3.mk ckg4.1 ckre4.1 ckrd4.1)).rd} := ⟨_, by conv => rhs; whnf⟩

lemma step_400 : iter3 100 400 (S3.mk ckg4.1 ckre4.1 ckrd4.1) = (S3.mk ckg5.1 ckre5.1 ckrd5.1) :=
  S3_mk_eq (iter3 100 400 (S3.mk ckg4.1 ckre4.1 ckrd4.1)) _ _ _ ckg5.2 ckre5.2 ckrd5.2

lemma st_500 : st 500 = (S3.mk ckg5.1 ckre5.1 ckrd5.1) := by
  have h := st_add 100 400
  rw [st_400] at h
  exact h.trans step_400

set_option maxRecDepth 1000000 in
lemma ok_400 : chunkokg 100 400 (S3.mk ckg4.1 ckre4.1 ckrd4.1) := by
  unfold chunkokg
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckg6 : {n : ℕ // n = (iter3 100 500 (S3.mk ckg5.1 ckre5.1 ckrd5.1)).g} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckre6 : {n : ℕ // n = (iter3 100 500 (S3.mk ckg5.1 ckre5.1 ckrd5.1)).re} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckrd6 : {n : ℕ // n = (iter3 100 500 (S3.mk ckg5.1 ckre5.1 ckrd5.1)).rd} := ⟨_, by conv => rhs; whnf⟩

lemma step_500 : iter3 100 500 (S3.mk ckg5.1 ckre5.1 ckrd5.1) = (S3.mk ckg6.1 ckre6.1 ckrd6.1) :=
  S3_mk_eq (iter3 100 500 (S3.mk ckg5.1 ckre5.1 ckrd5.1)) _ _ _ ckg6.2 ckre6.2 ckrd6.2

lemma st_600 : st 600 = (S3.mk ckg6.1 ckre6.1 ckrd6.1) := by
  have h := st_add 100 500
  rw [st_500] at h
  exact h.trans step_500

set_option maxRecDepth 1000000 in
lemma ok_500 : chunkokg 100 500 (S3.mk ckg5.1 ckre5.1 ckrd5.1) := by
  unfold chunkokg
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckg7 : {n : ℕ // n = (iter3 100 600 (S3.mk ckg6.1 ckre6.1 ckrd6.1)).g} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckre7 : {n : ℕ // n = (iter3 100 600 (S3.mk ckg6.1 ckre6.1 ckrd6.1)).re} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckrd7 : {n : ℕ // n = (iter3 100 600 (S3.mk ckg6.1 ckre6.1 ckrd6.1)).rd} := ⟨_, by conv => rhs; whnf⟩

lemma step_600 : iter3 100 600 (S3.mk ckg6.1 ckre6.1 ckrd6.1) = (S3.mk ckg7.1 ckre7.1 ckrd7.1) :=
  S3_mk_eq (iter3 100 600 (S3.mk ckg6.1 ckre6.1 ckrd6.1)) _ _ _ ckg7.2 ckre7.2 ckrd7.2

lemma st_700 : st 700 = (S3.mk ckg7.1 ckre7.1 ckrd7.1) := by
  have h := st_add 100 600
  rw [st_600] at h
  exact h.trans step_600

set_option maxRecDepth 1000000 in
lemma ok_600 : chunkokg 100 600 (S3.mk ckg6.1 ckre6.1 ckrd6.1) := by
  unfold chunkokg
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckg8 : {n : ℕ // n = (iter3 100 700 (S3.mk ckg7.1 ckre7.1 ckrd7.1)).g} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckre8 : {n : ℕ // n = (iter3 100 700 (S3.mk ckg7.1 ckre7.1 ckrd7.1)).re} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckrd8 : {n : ℕ // n = (iter3 100 700 (S3.mk ckg7.1 ckre7.1 ckrd7.1)).rd} := ⟨_, by conv => rhs; whnf⟩

lemma step_700 : iter3 100 700 (S3.mk ckg7.1 ckre7.1 ckrd7.1) = (S3.mk ckg8.1 ckre8.1 ckrd8.1) :=
  S3_mk_eq (iter3 100 700 (S3.mk ckg7.1 ckre7.1 ckrd7.1)) _ _ _ ckg8.2 ckre8.2 ckrd8.2

lemma st_800 : st 800 = (S3.mk ckg8.1 ckre8.1 ckrd8.1) := by
  have h := st_add 100 700
  rw [st_700] at h
  exact h.trans step_700

set_option maxRecDepth 1000000 in
lemma ok_700 : chunkokg 100 700 (S3.mk ckg7.1 ckre7.1 ckrd7.1) := by
  unfold chunkokg
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckg9 : {n : ℕ // n = (iter3 100 800 (S3.mk ckg8.1 ckre8.1 ckrd8.1)).g} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckre9 : {n : ℕ // n = (iter3 100 800 (S3.mk ckg8.1 ckre8.1 ckrd8.1)).re} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckrd9 : {n : ℕ // n = (iter3 100 800 (S3.mk ckg8.1 ckre8.1 ckrd8.1)).rd} := ⟨_, by conv => rhs; whnf⟩

lemma step_800 : iter3 100 800 (S3.mk ckg8.1 ckre8.1 ckrd8.1) = (S3.mk ckg9.1 ckre9.1 ckrd9.1) :=
  S3_mk_eq (iter3 100 800 (S3.mk ckg8.1 ckre8.1 ckrd8.1)) _ _ _ ckg9.2 ckre9.2 ckrd9.2

lemma st_900 : st 900 = (S3.mk ckg9.1 ckre9.1 ckrd9.1) := by
  have h := st_add 100 800
  rw [st_800] at h
  exact h.trans step_800

set_option maxRecDepth 1000000 in
lemma ok_800 : chunkokg 100 800 (S3.mk ckg8.1 ckre8.1 ckrd8.1) := by
  unfold chunkokg
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckg10 : {n : ℕ // n = (iter3 100 900 (S3.mk ckg9.1 ckre9.1 ckrd9.1)).g} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckre10 : {n : ℕ // n = (iter3 100 900 (S3.mk ckg9.1 ckre9.1 ckrd9.1)).re} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckrd10 : {n : ℕ // n = (iter3 100 900 (S3.mk ckg9.1 ckre9.1 ckrd9.1)).rd} := ⟨_, by conv => rhs; whnf⟩

lemma step_900 : iter3 100 900 (S3.mk ckg9.1 ckre9.1 ckrd9.1) = (S3.mk ckg10.1 ckre10.1 ckrd10.1) :=
  S3_mk_eq (iter3 100 900 (S3.mk ckg9.1 ckre9.1 ckrd9.1)) _ _ _ ckg10.2 ckre10.2 ckrd10.2

lemma st_1000 : st 1000 = (S3.mk ckg10.1 ckre10.1 ckrd10.1) := by
  have h := st_add 100 900
  rw [st_900] at h
  exact h.trans step_900

set_option maxRecDepth 1000000 in
lemma ok_900 : chunkokg 100 900 (S3.mk ckg9.1 ckre9.1 ckrd9.1) := by
  unfold chunkokg
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckg11 : {n : ℕ // n = (iter3 100 1000 (S3.mk ckg10.1 ckre10.1 ckrd10.1)).g} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckre11 : {n : ℕ // n = (iter3 100 1000 (S3.mk ckg10.1 ckre10.1 ckrd10.1)).re} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckrd11 : {n : ℕ // n = (iter3 100 1000 (S3.mk ckg10.1 ckre10.1 ckrd10.1)).rd} := ⟨_, by conv => rhs; whnf⟩

lemma step_1000 : iter3 100 1000 (S3.mk ckg10.1 ckre10.1 ckrd10.1) = (S3.mk ckg11.1 ckre11.1 ckrd11.1) :=
  S3_mk_eq (iter3 100 1000 (S3.mk ckg10.1 ckre10.1 ckrd10.1)) _ _ _ ckg11.2 ckre11.2 ckrd11.2

lemma st_1100 : st 1100 = (S3.mk ckg11.1 ckre11.1 ckrd11.1) := by
  have h := st_add 100 1000
  rw [st_1000] at h
  exact h.trans step_1000

set_option maxRecDepth 1000000 in
lemma ok_1000 : chunkokg 100 1000 (S3.mk ckg10.1 ckre10.1 ckrd10.1) := by
  unfold chunkokg
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckg12 : {n : ℕ // n = (iter3 100 1100 (S3.mk ckg11.1 ckre11.1 ckrd11.1)).g} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckre12 : {n : ℕ // n = (iter3 100 1100 (S3.mk ckg11.1 ckre11.1 ckrd11.1)).re} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckrd12 : {n : ℕ // n = (iter3 100 1100 (S3.mk ckg11.1 ckre11.1 ckrd11.1)).rd} := ⟨_, by conv => rhs; whnf⟩

lemma step_1100 : iter3 100 1100 (S3.mk ckg11.1 ckre11.1 ckrd11.1) = (S3.mk ckg12.1 ckre12.1 ckrd12.1) :=
  S3_mk_eq (iter3 100 1100 (S3.mk ckg11.1 ckre11.1 ckrd11.1)) _ _ _ ckg12.2 ckre12.2 ckrd12.2

lemma st_1200 : st 1200 = (S3.mk ckg12.1 ckre12.1 ckrd12.1) := by
  have h := st_add 100 1100
  rw [st_1100] at h
  exact h.trans step_1100

set_option maxRecDepth 1000000 in
lemma ok_1100 : chunkokg 100 1100 (S3.mk ckg11.1 ckre11.1 ckrd11.1) := by
  unfold chunkokg
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckg13 : {n : ℕ // n = (iter3 100 1200 (S3.mk ckg12.1 ckre12.1 ckrd12.1)).g} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckre13 : {n : ℕ // n = (iter3 100 1200 (S3.mk ckg12.1 ckre12.1 ckrd12.1)).re} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckrd13 : {n : ℕ // n = (iter3 100 1200 (S3.mk ckg12.1 ckre12.1 ckrd12.1)).rd} := ⟨_, by conv => rhs; whnf⟩

lemma step_1200 : iter3 100 1200 (S3.mk ckg12.1 ckre12.1 ckrd12.1) = (S3.mk ckg13.1 ckre13.1 ckrd13.1) :=
  S3_mk_eq (iter3 100 1200 (S3.mk ckg12.1 ckre12.1 ckrd12.1)) _ _ _ ckg13.2 ckre13.2 ckrd13.2

lemma st_1300 : st 1300 = (S3.mk ckg13.1 ckre13.1 ckrd13.1) := by
  have h := st_add 100 1200
  rw [st_1200] at h
  exact h.trans step_1200

set_option maxRecDepth 1000000 in
lemma ok_1200 : chunkokg 100 1200 (S3.mk ckg12.1 ckre12.1 ckrd12.1) := by
  unfold chunkokg
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckg14 : {n : ℕ // n = (iter3 100 1300 (S3.mk ckg13.1 ckre13.1 ckrd13.1)).g} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckre14 : {n : ℕ // n = (iter3 100 1300 (S3.mk ckg13.1 ckre13.1 ckrd13.1)).re} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckrd14 : {n : ℕ // n = (iter3 100 1300 (S3.mk ckg13.1 ckre13.1 ckrd13.1)).rd} := ⟨_, by conv => rhs; whnf⟩

lemma step_1300 : iter3 100 1300 (S3.mk ckg13.1 ckre13.1 ckrd13.1) = (S3.mk ckg14.1 ckre14.1 ckrd14.1) :=
  S3_mk_eq (iter3 100 1300 (S3.mk ckg13.1 ckre13.1 ckrd13.1)) _ _ _ ckg14.2 ckre14.2 ckrd14.2

lemma st_1400 : st 1400 = (S3.mk ckg14.1 ckre14.1 ckrd14.1) := by
  have h := st_add 100 1300
  rw [st_1300] at h
  exact h.trans step_1300

set_option maxRecDepth 1000000 in
lemma ok_1300 : chunkokg 100 1300 (S3.mk ckg13.1 ckre13.1 ckrd13.1) := by
  unfold chunkokg
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckg15 : {n : ℕ // n = (iter3 100 1400 (S3.mk ckg14.1 ckre14.1 ckrd14.1)).g} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckre15 : {n : ℕ // n = (iter3 100 1400 (S3.mk ckg14.1 ckre14.1 ckrd14.1)).re} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckrd15 : {n : ℕ // n = (iter3 100 1400 (S3.mk ckg14.1 ckre14.1 ckrd14.1)).rd} := ⟨_, by conv => rhs; whnf⟩

lemma step_1400 : iter3 100 1400 (S3.mk ckg14.1 ckre14.1 ckrd14.1) = (S3.mk ckg15.1 ckre15.1 ckrd15.1) :=
  S3_mk_eq (iter3 100 1400 (S3.mk ckg14.1 ckre14.1 ckrd14.1)) _ _ _ ckg15.2 ckre15.2 ckrd15.2

lemma st_1500 : st 1500 = (S3.mk ckg15.1 ckre15.1 ckrd15.1) := by
  have h := st_add 100 1400
  rw [st_1400] at h
  exact h.trans step_1400

set_option maxRecDepth 1000000 in
lemma ok_1400 : chunkokg 100 1400 (S3.mk ckg14.1 ckre14.1 ckrd14.1) := by
  unfold chunkokg
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckg16 : {n : ℕ // n = (iter3 100 1500 (S3.mk ckg15.1 ckre15.1 ckrd15.1)).g} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckre16 : {n : ℕ // n = (iter3 100 1500 (S3.mk ckg15.1 ckre15.1 ckrd15.1)).re} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckrd16 : {n : ℕ // n = (iter3 100 1500 (S3.mk ckg15.1 ckre15.1 ckrd15.1)).rd} := ⟨_, by conv => rhs; whnf⟩

lemma step_1500 : iter3 100 1500 (S3.mk ckg15.1 ckre15.1 ckrd15.1) = (S3.mk ckg16.1 ckre16.1 ckrd16.1) :=
  S3_mk_eq (iter3 100 1500 (S3.mk ckg15.1 ckre15.1 ckrd15.1)) _ _ _ ckg16.2 ckre16.2 ckrd16.2

lemma st_1600 : st 1600 = (S3.mk ckg16.1 ckre16.1 ckrd16.1) := by
  have h := st_add 100 1500
  rw [st_1500] at h
  exact h.trans step_1500

set_option maxRecDepth 1000000 in
lemma ok_1500 : chunkokg 100 1500 (S3.mk ckg15.1 ckre15.1 ckrd15.1) := by
  unfold chunkokg
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckg17 : {n : ℕ // n = (iter3 100 1600 (S3.mk ckg16.1 ckre16.1 ckrd16.1)).g} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckre17 : {n : ℕ // n = (iter3 100 1600 (S3.mk ckg16.1 ckre16.1 ckrd16.1)).re} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckrd17 : {n : ℕ // n = (iter3 100 1600 (S3.mk ckg16.1 ckre16.1 ckrd16.1)).rd} := ⟨_, by conv => rhs; whnf⟩

lemma step_1600 : iter3 100 1600 (S3.mk ckg16.1 ckre16.1 ckrd16.1) = (S3.mk ckg17.1 ckre17.1 ckrd17.1) :=
  S3_mk_eq (iter3 100 1600 (S3.mk ckg16.1 ckre16.1 ckrd16.1)) _ _ _ ckg17.2 ckre17.2 ckrd17.2

lemma st_1700 : st 1700 = (S3.mk ckg17.1 ckre17.1 ckrd17.1) := by
  have h := st_add 100 1600
  rw [st_1600] at h
  exact h.trans step_1600

set_option maxRecDepth 1000000 in
lemma ok_1600 : chunkokg 100 1600 (S3.mk ckg16.1 ckre16.1 ckrd16.1) := by
  unfold chunkokg
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckg18 : {n : ℕ // n = (iter3 100 1700 (S3.mk ckg17.1 ckre17.1 ckrd17.1)).g} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckre18 : {n : ℕ // n = (iter3 100 1700 (S3.mk ckg17.1 ckre17.1 ckrd17.1)).re} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckrd18 : {n : ℕ // n = (iter3 100 1700 (S3.mk ckg17.1 ckre17.1 ckrd17.1)).rd} := ⟨_, by conv => rhs; whnf⟩

lemma step_1700 : iter3 100 1700 (S3.mk ckg17.1 ckre17.1 ckrd17.1) = (S3.mk ckg18.1 ckre18.1 ckrd18.1) :=
  S3_mk_eq (iter3 100 1700 (S3.mk ckg17.1 ckre17.1 ckrd17.1)) _ _ _ ckg18.2 ckre18.2 ckrd18.2

lemma st_1800 : st 1800 = (S3.mk ckg18.1 ckre18.1 ckrd18.1) := by
  have h := st_add 100 1700
  rw [st_1700] at h
  exact h.trans step_1700

set_option maxRecDepth 1000000 in
lemma ok_1700 : chunkokg 100 1700 (S3.mk ckg17.1 ckre17.1 ckrd17.1) := by
  unfold chunkokg
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckg19 : {n : ℕ // n = (iter3 100 1800 (S3.mk ckg18.1 ckre18.1 ckrd18.1)).g} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckre19 : {n : ℕ // n = (iter3 100 1800 (S3.mk ckg18.1 ckre18.1 ckrd18.1)).re} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckrd19 : {n : ℕ // n = (iter3 100 1800 (S3.mk ckg18.1 ckre18.1 ckrd18.1)).rd} := ⟨_, by conv => rhs; whnf⟩

lemma step_1800 : iter3 100 1800 (S3.mk ckg18.1 ckre18.1 ckrd18.1) = (S3.mk ckg19.1 ckre19.1 ckrd19.1) :=
  S3_mk_eq (iter3 100 1800 (S3.mk ckg18.1 ckre18.1 ckrd18.1)) _ _ _ ckg19.2 ckre19.2 ckrd19.2

lemma st_1900 : st 1900 = (S3.mk ckg19.1 ckre19.1 ckrd19.1) := by
  have h := st_add 100 1800
  rw [st_1800] at h
  exact h.trans step_1800

set_option maxRecDepth 1000000 in
lemma ok_1800 : chunkokg 100 1800 (S3.mk ckg18.1 ckre18.1 ckrd18.1) := by
  unfold chunkokg
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckg20 : {n : ℕ // n = (iter3 100 1900 (S3.mk ckg19.1 ckre19.1 ckrd19.1)).g} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckre20 : {n : ℕ // n = (iter3 100 1900 (S3.mk ckg19.1 ckre19.1 ckrd19.1)).re} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckrd20 : {n : ℕ // n = (iter3 100 1900 (S3.mk ckg19.1 ckre19.1 ckrd19.1)).rd} := ⟨_, by conv => rhs; whnf⟩

lemma step_1900 : iter3 100 1900 (S3.mk ckg19.1 ckre19.1 ckrd19.1) = (S3.mk ckg20.1 ckre20.1 ckrd20.1) :=
  S3_mk_eq (iter3 100 1900 (S3.mk ckg19.1 ckre19.1 ckrd19.1)) _ _ _ ckg20.2 ckre20.2 ckrd20.2

lemma st_2000 : st 2000 = (S3.mk ckg20.1 ckre20.1 ckrd20.1) := by
  have h := st_add 100 1900
  rw [st_1900] at h
  exact h.trans step_1900

set_option maxRecDepth 1000000 in
lemma ok_1900 : chunkokg 100 1900 (S3.mk ckg19.1 ckre19.1 ckrd19.1) := by
  unfold chunkokg
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckg21 : {n : ℕ // n = (iter3 100 2000 (S3.mk ckg20.1 ckre20.1 ckrd20.1)).g} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckre21 : {n : ℕ // n = (iter3 100 2000 (S3.mk ckg20.1 ckre20.1 ckrd20.1)).re} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckrd21 : {n : ℕ // n = (iter3 100 2000 (S3.mk ckg20.1 ckre20.1 ckrd20.1)).rd} := ⟨_, by conv => rhs; whnf⟩

lemma step_2000 : iter3 100 2000 (S3.mk ckg20.1 ckre20.1 ckrd20.1) = (S3.mk ckg21.1 ckre21.1 ckrd21.1) :=
  S3_mk_eq (iter3 100 2000 (S3.mk ckg20.1 ckre20.1 ckrd20.1)) _ _ _ ckg21.2 ckre21.2 ckrd21.2

lemma st_2100 : st 2100 = (S3.mk ckg21.1 ckre21.1 ckrd21.1) := by
  have h := st_add 100 2000
  rw [st_2000] at h
  exact h.trans step_2000

set_option maxRecDepth 1000000 in
lemma ok_2000 : chunkokg 100 2000 (S3.mk ckg20.1 ckre20.1 ckrd20.1) := by
  unfold chunkokg
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckg22 : {n : ℕ // n = (iter3 100 2100 (S3.mk ckg21.1 ckre21.1 ckrd21.1)).g} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckre22 : {n : ℕ // n = (iter3 100 2100 (S3.mk ckg21.1 ckre21.1 ckrd21.1)).re} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckrd22 : {n : ℕ // n = (iter3 100 2100 (S3.mk ckg21.1 ckre21.1 ckrd21.1)).rd} := ⟨_, by conv => rhs; whnf⟩

lemma step_2100 : iter3 100 2100 (S3.mk ckg21.1 ckre21.1 ckrd21.1) = (S3.mk ckg22.1 ckre22.1 ckrd22.1) :=
  S3_mk_eq (iter3 100 2100 (S3.mk ckg21.1 ckre21.1 ckrd21.1)) _ _ _ ckg22.2 ckre22.2 ckrd22.2

lemma st_2200 : st 2200 = (S3.mk ckg22.1 ckre22.1 ckrd22.1) := by
  have h := st_add 100 2100
  rw [st_2100] at h
  exact h.trans step_2100

set_option maxRecDepth 1000000 in
lemma ok_2100 : chunkokg 100 2100 (S3.mk ckg21.1 ckre21.1 ckrd21.1) := by
  unfold chunkokg
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckg23 : {n : ℕ // n = (iter3 100 2200 (S3.mk ckg22.1 ckre22.1 ckrd22.1)).g} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckre23 : {n : ℕ // n = (iter3 100 2200 (S3.mk ckg22.1 ckre22.1 ckrd22.1)).re} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckrd23 : {n : ℕ // n = (iter3 100 2200 (S3.mk ckg22.1 ckre22.1 ckrd22.1)).rd} := ⟨_, by conv => rhs; whnf⟩

lemma step_2200 : iter3 100 2200 (S3.mk ckg22.1 ckre22.1 ckrd22.1) = (S3.mk ckg23.1 ckre23.1 ckrd23.1) :=
  S3_mk_eq (iter3 100 2200 (S3.mk ckg22.1 ckre22.1 ckrd22.1)) _ _ _ ckg23.2 ckre23.2 ckrd23.2

lemma st_2300 : st 2300 = (S3.mk ckg23.1 ckre23.1 ckrd23.1) := by
  have h := st_add 100 2200
  rw [st_2200] at h
  exact h.trans step_2200

set_option maxRecDepth 1000000 in
lemma ok_2200 : chunkokg 100 2200 (S3.mk ckg22.1 ckre22.1 ckrd22.1) := by
  unfold chunkokg
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckg24 : {n : ℕ // n = (iter3 100 2300 (S3.mk ckg23.1 ckre23.1 ckrd23.1)).g} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckre24 : {n : ℕ // n = (iter3 100 2300 (S3.mk ckg23.1 ckre23.1 ckrd23.1)).re} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckrd24 : {n : ℕ // n = (iter3 100 2300 (S3.mk ckg23.1 ckre23.1 ckrd23.1)).rd} := ⟨_, by conv => rhs; whnf⟩

lemma step_2300 : iter3 100 2300 (S3.mk ckg23.1 ckre23.1 ckrd23.1) = (S3.mk ckg24.1 ckre24.1 ckrd24.1) :=
  S3_mk_eq (iter3 100 2300 (S3.mk ckg23.1 ckre23.1 ckrd23.1)) _ _ _ ckg24.2 ckre24.2 ckrd24.2

lemma st_2400 : st 2400 = (S3.mk ckg24.1 ckre24.1 ckrd24.1) := by
  have h := st_add 100 2300
  rw [st_2300] at h
  exact h.trans step_2300

set_option maxRecDepth 1000000 in
lemma ok_2300 : chunkokg 100 2300 (S3.mk ckg23.1 ckre23.1 ckrd23.1) := by
  unfold chunkokg
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckg25 : {n : ℕ // n = (iter3 100 2400 (S3.mk ckg24.1 ckre24.1 ckrd24.1)).g} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckre25 : {n : ℕ // n = (iter3 100 2400 (S3.mk ckg24.1 ckre24.1 ckrd24.1)).re} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckrd25 : {n : ℕ // n = (iter3 100 2400 (S3.mk ckg24.1 ckre24.1 ckrd24.1)).rd} := ⟨_, by conv => rhs; whnf⟩

lemma step_2400 : iter3 100 2400 (S3.mk ckg24.1 ckre24.1 ckrd24.1) = (S3.mk ckg25.1 ckre25.1 ckrd25.1) :=
  S3_mk_eq (iter3 100 2400 (S3.mk ckg24.1 ckre24.1 ckrd24.1)) _ _ _ ckg25.2 ckre25.2 ckrd25.2

lemma st_2500 : st 2500 = (S3.mk ckg25.1 ckre25.1 ckrd25.1) := by
  have h := st_add 100 2400
  rw [st_2400] at h
  exact h.trans step_2400

set_option maxRecDepth 1000000 in
lemma ok_2400 : chunkokg 100 2400 (S3.mk ckg24.1 ckre24.1 ckrd24.1) := by
  unfold chunkokg
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckg26 : {n : ℕ // n = (iter3 100 2500 (S3.mk ckg25.1 ckre25.1 ckrd25.1)).g} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckre26 : {n : ℕ // n = (iter3 100 2500 (S3.mk ckg25.1 ckre25.1 ckrd25.1)).re} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckrd26 : {n : ℕ // n = (iter3 100 2500 (S3.mk ckg25.1 ckre25.1 ckrd25.1)).rd} := ⟨_, by conv => rhs; whnf⟩

lemma step_2500 : iter3 100 2500 (S3.mk ckg25.1 ckre25.1 ckrd25.1) = (S3.mk ckg26.1 ckre26.1 ckrd26.1) :=
  S3_mk_eq (iter3 100 2500 (S3.mk ckg25.1 ckre25.1 ckrd25.1)) _ _ _ ckg26.2 ckre26.2 ckrd26.2

lemma st_2600 : st 2600 = (S3.mk ckg26.1 ckre26.1 ckrd26.1) := by
  have h := st_add 100 2500
  rw [st_2500] at h
  exact h.trans step_2500

set_option maxRecDepth 1000000 in
lemma ok_2500 : chunkokg 100 2500 (S3.mk ckg25.1 ckre25.1 ckrd25.1) := by
  unfold chunkokg
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckg27 : {n : ℕ // n = (iter3 100 2600 (S3.mk ckg26.1 ckre26.1 ckrd26.1)).g} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckre27 : {n : ℕ // n = (iter3 100 2600 (S3.mk ckg26.1 ckre26.1 ckrd26.1)).re} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckrd27 : {n : ℕ // n = (iter3 100 2600 (S3.mk ckg26.1 ckre26.1 ckrd26.1)).rd} := ⟨_, by conv => rhs; whnf⟩

lemma step_2600 : iter3 100 2600 (S3.mk ckg26.1 ckre26.1 ckrd26.1) = (S3.mk ckg27.1 ckre27.1 ckrd27.1) :=
  S3_mk_eq (iter3 100 2600 (S3.mk ckg26.1 ckre26.1 ckrd26.1)) _ _ _ ckg27.2 ckre27.2 ckrd27.2

lemma st_2700 : st 2700 = (S3.mk ckg27.1 ckre27.1 ckrd27.1) := by
  have h := st_add 100 2600
  rw [st_2600] at h
  exact h.trans step_2600

set_option maxRecDepth 1000000 in
lemma ok_2600 : chunkokg 100 2600 (S3.mk ckg26.1 ckre26.1 ckrd26.1) := by
  unfold chunkokg
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckg28 : {n : ℕ // n = (iter3 100 2700 (S3.mk ckg27.1 ckre27.1 ckrd27.1)).g} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckre28 : {n : ℕ // n = (iter3 100 2700 (S3.mk ckg27.1 ckre27.1 ckrd27.1)).re} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckrd28 : {n : ℕ // n = (iter3 100 2700 (S3.mk ckg27.1 ckre27.1 ckrd27.1)).rd} := ⟨_, by conv => rhs; whnf⟩

lemma step_2700 : iter3 100 2700 (S3.mk ckg27.1 ckre27.1 ckrd27.1) = (S3.mk ckg28.1 ckre28.1 ckrd28.1) :=
  S3_mk_eq (iter3 100 2700 (S3.mk ckg27.1 ckre27.1 ckrd27.1)) _ _ _ ckg28.2 ckre28.2 ckrd28.2

lemma st_2800 : st 2800 = (S3.mk ckg28.1 ckre28.1 ckrd28.1) := by
  have h := st_add 100 2700
  rw [st_2700] at h
  exact h.trans step_2700

set_option maxRecDepth 1000000 in
lemma ok_2700 : chunkokg 100 2700 (S3.mk ckg27.1 ckre27.1 ckrd27.1) := by
  unfold chunkokg
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckg29 : {n : ℕ // n = (iter3 100 2800 (S3.mk ckg28.1 ckre28.1 ckrd28.1)).g} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckre29 : {n : ℕ // n = (iter3 100 2800 (S3.mk ckg28.1 ckre28.1 ckrd28.1)).re} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckrd29 : {n : ℕ // n = (iter3 100 2800 (S3.mk ckg28.1 ckre28.1 ckrd28.1)).rd} := ⟨_, by conv => rhs; whnf⟩

lemma step_2800 : iter3 100 2800 (S3.mk ckg28.1 ckre28.1 ckrd28.1) = (S3.mk ckg29.1 ckre29.1 ckrd29.1) :=
  S3_mk_eq (iter3 100 2800 (S3.mk ckg28.1 ckre28.1 ckrd28.1)) _ _ _ ckg29.2 ckre29.2 ckrd29.2

lemma st_2900 : st 2900 = (S3.mk ckg29.1 ckre29.1 ckrd29.1) := by
  have h := st_add 100 2800
  rw [st_2800] at h
  exact h.trans step_2800

set_option maxRecDepth 1000000 in
lemma ok_2800 : chunkokg 100 2800 (S3.mk ckg28.1 ckre28.1 ckrd28.1) := by
  unfold chunkokg
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckg30 : {n : ℕ // n = (iter3 100 2900 (S3.mk ckg29.1 ckre29.1 ckrd29.1)).g} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckre30 : {n : ℕ // n = (iter3 100 2900 (S3.mk ckg29.1 ckre29.1 ckrd29.1)).re} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckrd30 : {n : ℕ // n = (iter3 100 2900 (S3.mk ckg29.1 ckre29.1 ckrd29.1)).rd} := ⟨_, by conv => rhs; whnf⟩

lemma step_2900 : iter3 100 2900 (S3.mk ckg29.1 ckre29.1 ckrd29.1) = (S3.mk ckg30.1 ckre30.1 ckrd30.1) :=
  S3_mk_eq (iter3 100 2900 (S3.mk ckg29.1 ckre29.1 ckrd29.1)) _ _ _ ckg30.2 ckre30.2 ckrd30.2

lemma st_3000 : st 3000 = (S3.mk ckg30.1 ckre30.1 ckrd30.1) := by
  have h := st_add 100 2900
  rw [st_2900] at h
  exact h.trans step_2900

set_option maxRecDepth 1000000 in
lemma ok_2900 : chunkokg 100 2900 (S3.mk ckg29.1 ckre29.1 ckrd29.1) := by
  unfold chunkokg
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckg31 : {n : ℕ // n = (iter3 100 3000 (S3.mk ckg30.1 ckre30.1 ckrd30.1)).g} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckre31 : {n : ℕ // n = (iter3 100 3000 (S3.mk ckg30.1 ckre30.1 ckrd30.1)).re} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckrd31 : {n : ℕ // n = (iter3 100 3000 (S3.mk ckg30.1 ckre30.1 ckrd30.1)).rd} := ⟨_, by conv => rhs; whnf⟩

lemma step_3000 : iter3 100 3000 (S3.mk ckg30.1 ckre30.1 ckrd30.1) = (S3.mk ckg31.1 ckre31.1 ckrd31.1) :=
  S3_mk_eq (iter3 100 3000 (S3.mk ckg30.1 ckre30.1 ckrd30.1)) _ _ _ ckg31.2 ckre31.2 ckrd31.2

lemma st_3100 : st 3100 = (S3.mk ckg31.1 ckre31.1 ckrd31.1) := by
  have h := st_add 100 3000
  rw [st_3000] at h
  exact h.trans step_3000

set_option maxRecDepth 1000000 in
lemma ok_3000 : chunkokg 100 3000 (S3.mk ckg30.1 ckre30.1 ckrd30.1) := by
  unfold chunkokg
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckg32 : {n : ℕ // n = (iter3 100 3100 (S3.mk ckg31.1 ckre31.1 ckrd31.1)).g} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckre32 : {n : ℕ // n = (iter3 100 3100 (S3.mk ckg31.1 ckre31.1 ckrd31.1)).re} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckrd32 : {n : ℕ // n = (iter3 100 3100 (S3.mk ckg31.1 ckre31.1 ckrd31.1)).rd} := ⟨_, by conv => rhs; whnf⟩

lemma step_3100 : iter3 100 3100 (S3.mk ckg31.1 ckre31.1 ckrd31.1) = (S3.mk ckg32.1 ckre32.1 ckrd32.1) :=
  S3_mk_eq (iter3 100 3100 (S3.mk ckg31.1 ckre31.1 ckrd31.1)) _ _ _ ckg32.2 ckre32.2 ckrd32.2

lemma st_3200 : st 3200 = (S3.mk ckg32.1 ckre32.1 ckrd32.1) := by
  have h := st_add 100 3100
  rw [st_3100] at h
  exact h.trans step_3100

set_option maxRecDepth 1000000 in
lemma ok_3100 : chunkokg 100 3100 (S3.mk ckg31.1 ckre31.1 ckrd31.1) := by
  unfold chunkokg
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckg33 : {n : ℕ // n = (iter3 100 3200 (S3.mk ckg32.1 ckre32.1 ckrd32.1)).g} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckre33 : {n : ℕ // n = (iter3 100 3200 (S3.mk ckg32.1 ckre32.1 ckrd32.1)).re} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckrd33 : {n : ℕ // n = (iter3 100 3200 (S3.mk ckg32.1 ckre32.1 ckrd32.1)).rd} := ⟨_, by conv => rhs; whnf⟩

lemma step_3200 : iter3 100 3200 (S3.mk ckg32.1 ckre32.1 ckrd32.1) = (S3.mk ckg33.1 ckre33.1 ckrd33.1) :=
  S3_mk_eq (iter3 100 3200 (S3.mk ckg32.1 ckre32.1 ckrd32.1)) _ _ _ ckg33.2 ckre33.2 ckrd33.2

lemma st_3300 : st 3300 = (S3.mk ckg33.1 ckre33.1 ckrd33.1) := by
  have h := st_add 100 3200
  rw [st_3200] at h
  exact h.trans step_3200

set_option maxRecDepth 1000000 in
lemma ok_3200 : chunkokg 100 3200 (S3.mk ckg32.1 ckre32.1 ckrd32.1) := by
  unfold chunkokg
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckg34 : {n : ℕ // n = (iter3 100 3300 (S3.mk ckg33.1 ckre33.1 ckrd33.1)).g} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckre34 : {n : ℕ // n = (iter3 100 3300 (S3.mk ckg33.1 ckre33.1 ckrd33.1)).re} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckrd34 : {n : ℕ // n = (iter3 100 3300 (S3.mk ckg33.1 ckre33.1 ckrd33.1)).rd} := ⟨_, by conv => rhs; whnf⟩

lemma step_3300 : iter3 100 3300 (S3.mk ckg33.1 ckre33.1 ckrd33.1) = (S3.mk ckg34.1 ckre34.1 ckrd34.1) :=
  S3_mk_eq (iter3 100 3300 (S3.mk ckg33.1 ckre33.1 ckrd33.1)) _ _ _ ckg34.2 ckre34.2 ckrd34.2

lemma st_3400 : st 3400 = (S3.mk ckg34.1 ckre34.1 ckrd34.1) := by
  have h := st_add 100 3300
  rw [st_3300] at h
  exact h.trans step_3300

set_option maxRecDepth 1000000 in
lemma ok_3300 : chunkokg 100 3300 (S3.mk ckg33.1 ckre33.1 ckrd33.1) := by
  unfold chunkokg
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckg35 : {n : ℕ // n = (iter3 100 3400 (S3.mk ckg34.1 ckre34.1 ckrd34.1)).g} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckre35 : {n : ℕ // n = (iter3 100 3400 (S3.mk ckg34.1 ckre34.1 ckrd34.1)).re} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckrd35 : {n : ℕ // n = (iter3 100 3400 (S3.mk ckg34.1 ckre34.1 ckrd34.1)).rd} := ⟨_, by conv => rhs; whnf⟩

lemma step_3400 : iter3 100 3400 (S3.mk ckg34.1 ckre34.1 ckrd34.1) = (S3.mk ckg35.1 ckre35.1 ckrd35.1) :=
  S3_mk_eq (iter3 100 3400 (S3.mk ckg34.1 ckre34.1 ckrd34.1)) _ _ _ ckg35.2 ckre35.2 ckrd35.2

lemma st_3500 : st 3500 = (S3.mk ckg35.1 ckre35.1 ckrd35.1) := by
  have h := st_add 100 3400
  rw [st_3400] at h
  exact h.trans step_3400

set_option maxRecDepth 1000000 in
lemma ok_3400 : chunkokg 100 3400 (S3.mk ckg34.1 ckre34.1 ckrd34.1) := by
  unfold chunkokg
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckg36 : {n : ℕ // n = (iter3 100 3500 (S3.mk ckg35.1 ckre35.1 ckrd35.1)).g} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckre36 : {n : ℕ // n = (iter3 100 3500 (S3.mk ckg35.1 ckre35.1 ckrd35.1)).re} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckrd36 : {n : ℕ // n = (iter3 100 3500 (S3.mk ckg35.1 ckre35.1 ckrd35.1)).rd} := ⟨_, by conv => rhs; whnf⟩

lemma step_3500 : iter3 100 3500 (S3.mk ckg35.1 ckre35.1 ckrd35.1) = (S3.mk ckg36.1 ckre36.1 ckrd36.1) :=
  S3_mk_eq (iter3 100 3500 (S3.mk ckg35.1 ckre35.1 ckrd35.1)) _ _ _ ckg36.2 ckre36.2 ckrd36.2

lemma st_3600 : st 3600 = (S3.mk ckg36.1 ckre36.1 ckrd36.1) := by
  have h := st_add 100 3500
  rw [st_3500] at h
  exact h.trans step_3500

set_option maxRecDepth 1000000 in
lemma ok_3500 : chunkokg 100 3500 (S3.mk ckg35.1 ckre35.1 ckrd35.1) := by
  unfold chunkokg
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckg37 : {n : ℕ // n = (iter3 100 3600 (S3.mk ckg36.1 ckre36.1 ckrd36.1)).g} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckre37 : {n : ℕ // n = (iter3 100 3600 (S3.mk ckg36.1 ckre36.1 ckrd36.1)).re} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def ckrd37 : {n : ℕ // n = (iter3 100 3600 (S3.mk ckg36.1 ckre36.1 ckrd36.1)).rd} := ⟨_, by conv => rhs; whnf⟩

lemma step_3600 : iter3 100 3600 (S3.mk ckg36.1 ckre36.1 ckrd36.1) = (S3.mk ckg37.1 ckre37.1 ckrd37.1) :=
  S3_mk_eq (iter3 100 3600 (S3.mk ckg36.1 ckre36.1 ckrd36.1)) _ _ _ ckg37.2 ckre37.2 ckrd37.2

lemma st_3700 : st 3700 = (S3.mk ckg37.1 ckre37.1 ckrd37.1) := by
  have h := st_add 100 3600
  rw [st_3600] at h
  exact h.trans step_3600

set_option maxRecDepth 1000000 in
lemma ok_3600 : chunkokg 100 3600 (S3.mk ckg36.1 ckre36.1 ckrd36.1) := by
  unfold chunkokg
  decide +kernel

set_option maxRecDepth 1000000 in
lemma ok_3700 : chunkokg 100 3700 (S3.mk ckg37.1 ckre37.1 ckrd37.1) := by
  unfold chunkokg
  decide +kernel

lemma ok_all : ∀ n, 1 ≤ n → n < 3800 → IdsQ n ∧ hok n (G n) = true := by
  intro n h1 h2
  by_cases c0 : n < 100
  · exact chunk_idsg 100 0 _ st_0 ok_0 n h1 (by omega) (by omega)
  by_cases c100 : n < 200
  · exact chunk_idsg 100 100 _ st_100 ok_100 n h1 (by omega) (by omega)
  by_cases c200 : n < 300
  · exact chunk_idsg 100 200 _ st_200 ok_200 n h1 (by omega) (by omega)
  by_cases c300 : n < 400
  · exact chunk_idsg 100 300 _ st_300 ok_300 n h1 (by omega) (by omega)
  by_cases c400 : n < 500
  · exact chunk_idsg 100 400 _ st_400 ok_400 n h1 (by omega) (by omega)
  by_cases c500 : n < 600
  · exact chunk_idsg 100 500 _ st_500 ok_500 n h1 (by omega) (by omega)
  by_cases c600 : n < 700
  · exact chunk_idsg 100 600 _ st_600 ok_600 n h1 (by omega) (by omega)
  by_cases c700 : n < 800
  · exact chunk_idsg 100 700 _ st_700 ok_700 n h1 (by omega) (by omega)
  by_cases c800 : n < 900
  · exact chunk_idsg 100 800 _ st_800 ok_800 n h1 (by omega) (by omega)
  by_cases c900 : n < 1000
  · exact chunk_idsg 100 900 _ st_900 ok_900 n h1 (by omega) (by omega)
  by_cases c1000 : n < 1100
  · exact chunk_idsg 100 1000 _ st_1000 ok_1000 n h1 (by omega) (by omega)
  by_cases c1100 : n < 1200
  · exact chunk_idsg 100 1100 _ st_1100 ok_1100 n h1 (by omega) (by omega)
  by_cases c1200 : n < 1300
  · exact chunk_idsg 100 1200 _ st_1200 ok_1200 n h1 (by omega) (by omega)
  by_cases c1300 : n < 1400
  · exact chunk_idsg 100 1300 _ st_1300 ok_1300 n h1 (by omega) (by omega)
  by_cases c1400 : n < 1500
  · exact chunk_idsg 100 1400 _ st_1400 ok_1400 n h1 (by omega) (by omega)
  by_cases c1500 : n < 1600
  · exact chunk_idsg 100 1500 _ st_1500 ok_1500 n h1 (by omega) (by omega)
  by_cases c1600 : n < 1700
  · exact chunk_idsg 100 1600 _ st_1600 ok_1600 n h1 (by omega) (by omega)
  by_cases c1700 : n < 1800
  · exact chunk_idsg 100 1700 _ st_1700 ok_1700 n h1 (by omega) (by omega)
  by_cases c1800 : n < 1900
  · exact chunk_idsg 100 1800 _ st_1800 ok_1800 n h1 (by omega) (by omega)
  by_cases c1900 : n < 2000
  · exact chunk_idsg 100 1900 _ st_1900 ok_1900 n h1 (by omega) (by omega)
  by_cases c2000 : n < 2100
  · exact chunk_idsg 100 2000 _ st_2000 ok_2000 n h1 (by omega) (by omega)
  by_cases c2100 : n < 2200
  · exact chunk_idsg 100 2100 _ st_2100 ok_2100 n h1 (by omega) (by omega)
  by_cases c2200 : n < 2300
  · exact chunk_idsg 100 2200 _ st_2200 ok_2200 n h1 (by omega) (by omega)
  by_cases c2300 : n < 2400
  · exact chunk_idsg 100 2300 _ st_2300 ok_2300 n h1 (by omega) (by omega)
  by_cases c2400 : n < 2500
  · exact chunk_idsg 100 2400 _ st_2400 ok_2400 n h1 (by omega) (by omega)
  by_cases c2500 : n < 2600
  · exact chunk_idsg 100 2500 _ st_2500 ok_2500 n h1 (by omega) (by omega)
  by_cases c2600 : n < 2700
  · exact chunk_idsg 100 2600 _ st_2600 ok_2600 n h1 (by omega) (by omega)
  by_cases c2700 : n < 2800
  · exact chunk_idsg 100 2700 _ st_2700 ok_2700 n h1 (by omega) (by omega)
  by_cases c2800 : n < 2900
  · exact chunk_idsg 100 2800 _ st_2800 ok_2800 n h1 (by omega) (by omega)
  by_cases c2900 : n < 3000
  · exact chunk_idsg 100 2900 _ st_2900 ok_2900 n h1 (by omega) (by omega)
  by_cases c3000 : n < 3100
  · exact chunk_idsg 100 3000 _ st_3000 ok_3000 n h1 (by omega) (by omega)
  by_cases c3100 : n < 3200
  · exact chunk_idsg 100 3100 _ st_3100 ok_3100 n h1 (by omega) (by omega)
  by_cases c3200 : n < 3300
  · exact chunk_idsg 100 3200 _ st_3200 ok_3200 n h1 (by omega) (by omega)
  by_cases c3300 : n < 3400
  · exact chunk_idsg 100 3300 _ st_3300 ok_3300 n h1 (by omega) (by omega)
  by_cases c3400 : n < 3500
  · exact chunk_idsg 100 3400 _ st_3400 ok_3400 n h1 (by omega) (by omega)
  by_cases c3500 : n < 3600
  · exact chunk_idsg 100 3500 _ st_3500 ok_3500 n h1 (by omega) (by omega)
  by_cases c3600 : n < 3700
  · exact chunk_idsg 100 3600 _ st_3600 ok_3600 n h1 (by omega) (by omega)
  by_cases c3700 : n < 3800
  · exact chunk_idsg 100 3700 _ st_3700 ok_3700 n h1 (by omega) (by omega)
  omega

/-- state at time 3500 -/
def s0 : S3 := (S3.mk ckg35.1 ckre35.1 ckrd35.1)

lemma st_s0 : st 3500 = s0 := st_3500

/-- Unpack the sorted binary positions of a finite part of a mask. Each
list entry counts the zero bits since the previous one. -/
def binaryGaps : List ℕ → ℕ
  | [] => 0
  | d :: tail => ((binaryGaps tail <<< 1) ||| 1) <<< d

def maskPieces : List (ℕ × List ℕ) → ℕ
  | [] => 0
  | (offset,gaps) :: tail => (binaryGaps gaps <<< offset) ||| maskPieces tail

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def active144 : {n : ℕ // n = maskPieces [
    (45056,[549,1301,0,1300,0,0]),
    (61440,[3710]),
    (65536,[916,0,1300,0,0]),
    (69632,[691,0,1299,0]),
    (81920,[169,1301,0,1300,0,0,1300,0,0]),
    (86016,[1283,0,0,1299,0,0,0,1298,0,0,0,0]),
    (102400,[537,1301,0,1300,0,0]),
    (110592,[4020]),
    (114688,[1225,0,1300,54,1301,0]),
    (118784,[1090,0,0,1287,11,0,0,0,1285,0]),
    (122880,[870,16,1284,0,1301]),
    (126976,[3321]),
    (131072,[516,9,0,1289,0,9,0,1289,10]),
    (139264,[2763,1301,0]),
    (143360,[1271,0,0,1290,0,0,0,6,0,0,1290,0,0,7,0,0]),
    (147456,[1073,0,0,0]),
    (151552,[853,1300,0,1300]),
    (159744,[3063,0,0]),
    (163840,[243,1300,0,85,0,1213,85,0]),
    (167936,[3964]),
    (172032,[1170,0,1301,24,1301]),
    (176128,[1006,0,0,1299,0,0,0,0,1297,0,0,0,0]),
    (180224,[818,0,0,26,0,0,0,1271,28,0,1271]),
    (184320,[1938,0,1300,0]),
    (188416,[446,1280,0,19,1281]),
    (192512,[236]),
    (217088,[2996,0]),
    (221184,[201,0]),
    (225280,[1400,0,1299,0]),
    (258048,[2457,0,1300,0]),
    (262144,[965,0,1299,0,1300,0]),
    (266240,[774,0,2594]),
    (270336,[576,0,1301]),
    (294912,[705,0,0,1299,0,0,1299,0,0]),
    (303104,[2948,0,0]),
    (307200,[114,39,0,0,1259,0,0,37,0,0,1259,0,0,1299,0,0]),
    (311296,[1249,0,45,1253,0,46,50,1205,0,43,49,0]),
    (315392,[1060,0,44,49,0,0,1249,49,1251]),
    (319488,[916]),
    (323584,[787,0,1299,0,0,1180,91]),
    (327680,[477,0,89,0,1210,89,7,0,1299,0]),
    (331776,[305,1300,0,1300]),
    (335872,[1402,0,0,1299,0,0,1299]),
    (339968,[2554,28,0,1270,0,29,0]),
    (344064,[1061,52,0,1301,0]),
    (348160,[3449]),
    (352256,[655,0,0,1311,0,1299,0,71,0,0]),
    (356352,[491,0,56,1244,0]),
    (360448,[257,0,1300,0,18,1281,18,0,5,0,47,0]),
    (364544,[67,18,5,0,48,0,1301,1301]),
    (368640,[3821,0]),
    (372736,[1028,0,2597]),
    (376832,[833,0,1301,1376,0,0,0]),
    (380928,[609,0,108,0,0,1189,0,107,0,0,0,1189]),
    (385024,[419]),
    (393216,[3992,0,55]),
    (397312,[1198,55,0,1244,55]),
    (401408,[961,0,1300,0,1300,16,0]),
    (405504,[771,17,0]),
    (421888,[1313,0,1300,0,1300]),
    (425984,[1123,122,0,1300,0,0,0]),
    (434176,[3441]),
    (438272,[645,0,0,1300,0,32,1267,6,25,0]),
    (442368,[462,0,25,0,1174,0,97,26,2,0,0,0,0,0,0,0,1165,0,38]),
    (446464,[173,39,0,1260,40]),
    (458752,[945,0,1301,0]),
    (462848,[2017,0,108,0,46,0,1142,0,106,0,0,0,46,0,0]),
    (466944,[525,1301]),
    (479232,[93,0,1300,0,0,0]),
    (483328,[1205,1163,0,136,0,1162,0,137]),
    (487424,[877,1301]),
    (491520,[783,0,0,1300,0,1300,0]),
    (495616,[669,1301,0,1300,0,0]),
    (499712,[1777,1290,9,0]),
    (503808,[274,9,1291,0,1143,0,65,0,88,0,1143,0,64,0]),
    (507904,[85,1143,1301,1548,0]),
    (512000,[1285,0,2454,0,149,0]),
    (516096,[946,0,15,133,0,1109,1,0,53,0,1243,0,0,55]),
    (520192,[704,0,10,1288,0]),
    (524288,[1932,4,7,0,0,1125,0,37,0,0,119,0,2,0,6,0,0]),
    (528384,[279,0,36,0,0,118,0,0,0,2,0,44,46,0,1042,27,0,135,39,0,3,0,46,0,1042,26,0,177,0,2,47,0]),
    (532480,[229,0,100,0,14,0,1182,0,0,0,99,0,13,0,1300,0]),
    (540672,[2412,0,1300]),
    (544768,[920,1268,0,0,1233,0,64,0,0]),
    (548864,[631,0,65,0,1233,1301]),
    (552960,[1819,1300,0,149,0,0]),
    (557056,[326,151,0,0,1191,0,0,0,1300,0]),
    (561152,[182,0,0,0,3879,0]),
    (565248,[2,1269,0,30,57,0,0,0,1240,0,56,0,1111,0,129,0,54,0,0,0]),
    (569344,[983,0,120,0,1178,120,0,1179,213,0]),
    (573440,[1006,0,1162,1300,0]),
    (577536,[677,225,1219,0,80,1218,0,81,0,0]),
    (581632,[713,0,0,1301,1209,91]),
    (585728,[433,1301]),
    (589824,[33,0,1300,0,1300,84,0,12,0,1201,85,0,10,0]),
    (593920,[51,0,0,1133,0,164,0,0,1132,0,165,0,0]),
    (598016,[1271,1301,1301,0,0]),
    (602112,[1081,0,0,1301,1181,119]),
    (606208,[773,1286,0,13,0,1284,0]),
    (610304,[385,0,1300,0,289,1010,156,133]),
    (614400,[195,155,0,19,113,1166,20,113,0,0,1185,21,93,0,0]),
    (618496,[182,21,0,1278,21,0,0,130,1146,154,1146]),
    (622592,[42,0,103,0,0,1193,0,104,0,0,1089,211,1089,0,210]),
    (626688,[1029,20,1280,0,0,1299,0]),
    (630784,[737,0,101,1198,0,112,0,0,190,994,113,192]),
    (634880,[547,113,192,1108,192,0,0,1238,0,0,60,0,0]),
    (638976,[605,1401,1301]),
    (643072,[515,0,0,1299,0,0,1301]),
    (647168,[327,3709,0,0]),
    (651264,[1089,0,1300,0,321,978,322]),
    (655360,[899,149,172,1128,0,0,170,0,0,1126,0,173,0,0]),
    (659456,[860,69,1301,0,141,1159,141]),
    (663552,[883,0,0,1299,0,0,1301]),
    (667648,[695,1184,1301,0]),
    (671744,[389,1051,0,1300,0,337,962]),
    (675840,[288,962,338,1170,0,0,128,0,0,1118,49,0,0]),
    (679936,[100,0,0,1116,0,48,0,0,6,0,0,1241,57,0,161,1138,0,2,0,0,23,0,0,130]),
    (684032,[1092,0,0,156,0,0,1140,0,0,156,0,0,1106,77,116]),
    (688128,[868,76,0,116,1106,76,1224]),
    (692224,[1793,0,1300,0,208,0,77,65]),
    (696320,[301,210,0,75,0,65,946,287,0,65,1057,0,0,0,0,172,66,0,0]),
    (700416,[223,0,0,0,241,0,0,1054,0,0,0,25,0,0,0,1268,30,0,0,251]),
    (704512,[31,0,30,0,0,251,1015,285,0,0,1153,145,0,0,1153]),
    (708608,[35,93,1050,102,0,52,0,92,1048,0,0,157,1141,0,0]),
    (712704,[2145,0,1300,0,369]),
    (716800,[653,370,930,269,0,99,1041,0,0,0,0,154,0,28,0,69,0,0]),
    (720896,[575,0,0,0,53,0,99,28,0,72,0,0,991,0,45,0,0,0,54,0,1196,0,43,300]),
    (724992,[336,0,45,0,300,953,0,44,301,0,0,1299,0,0]),
    (729088,[497,967,0,0,331,966,0,0,201,0,25]),
    (733184,[176,0,25,0,0,1273,0,0,23,0,990,0,309,990,0,150,0,0]),
    (737280,[90,914,151,0,0,232,914,151,0,0,232,1025,0,0,0,0,271,0,0]),
    (741376,[927,0,0,0,273,0,0,1022,0,0,0,40,0,1255,43,0,271]),
    (745472,[735,0,316,983,317,0,0,1299,0,0]),
    (749568,[865,1040,260,1040,0]),
    (753664,[397,0,0,15,2433,0,198]),
    (757760,[55,0,197,0,202,898,198,203,898,402,1009,0,0,0,0]),
    (761856,[268,0,0,1008,0,0,0,289,0,0,1006,0,0,0,50,0,0,1244,54,0,142,0,0]),
    (765952,[119,967,0,45,0,151,0,0,131,967,47,0,48,0,0,99,0,0,131,0,0,1064,0,0,232,0,0]),
    (770048,[1233,1102,198,1102,0]),
    (774144,[845,2355,0,260,0,0,0]),
    (778240,[407,0,262,0,153,882,418,882,418]),
    (782336,[328,0,0,0,0,68,0,0,232,0,0,992,0,0,0,68,0,0,234,0,0,990,0,0,0,35,0,0,31]),
    (786432,[138,348,951,0,348,951,349,0,0]),
    (790528,[297,0,0,1062,238,1061,0,238,1061,64]),
    (794624,[1175,0,59,1241,0,58,1014,0,231,0]),
    (798720,[759,0,232,0,199,866,434,866,434]),
    (802816,[680,0,0,0,0,319,0,0,976,0,0,0,41,279,0,0,974,0,0,0,40,0]),
    (806912,[490,44,88,0,229,935,0,125,7,0,41,187,935,126,0,0,0,5,41,187,0,0]),
    (811008,[435,41,0,0,185,0,0,1110,0,0,0,0,0,185,1051,58,0,0,0,0,186]),
    (815104,[226,0,58,0,0,0,0,1237,0,59,0,0,0,1237,1074,0]),
    (819200,[8,1102,0,197,0,65,0,183,850,199,66,0,182,850]),
    (823296,[70,961,0,0,0,0,30,0,303,0,0,960,0,0,0,31,0,304,0,0,958,0,0,0]),
    (827392,[842,380,919,0,380,919,381,0,0]),
    (831488,[1033,0,0,1301,1301]),
    (839680,[161,0,1300,0,465,834,466,834]),
    (843776,[438,945,0,0,0,0,189,0,0,159,0,0,944,0,0,0,189,0,0,161,0,0,942,0,0,0]),
    (847872,[86,0,0,1105,253,142,903,0,252,0,142,903,253,0]),
    (851968,[99,0,0,1155,143,0,0,1301,1301]),
    (856064,[1019,1263,37,10,40,0,0,1082,0,125,37,9,0,40,0,0]),
    (860160,[513,0,148,0,125,0,36,0,9,41,0,0,931,0,312,0,0,166,818,387,0,93]),
    (864256,[323,386,0,94,929,0,0,0,0,182,0,183,0,0,928,0,0,0,183,0,25,0,0,156,0,0]),
    (868352,[245,0,0,0,211,0,1084,215,0,195,887,0,412]),
    (872448,[53,413,0,0,1299,0,0,1301]),
    (876544,[279,1054,1301,87,0,1211,0,86,0]),
    (880640,[865,0,276,0,1022,0,497,802,498]),
    (884736,[675,308,189,913,0,0,0,0,193,80,0,107,0,0,912,0,0,0,193,81,0,108,0,0]),
    (888832,[597,0,0,0,193,1103,94,102,230,871,0,93,0,102,230]),
    (892928,[405,91,0,0,0,0,102,97,132,0,0,1166,0,131,0,0,1166,134]),
    (897024,[512,134]),
    (901120,[1217,0,1300,0,513,786]),
    (905216,[240,786,514,897,0,0,0,0,281,117,0,0,896,0,0,0,280,0]),
    (909312,[52,0,0,894,0,0,0,280,1016,94,349,855,0,93,0,349]),
    (913408,[757,91,0,0,0,0,349,0,0,1299,0,0,1301]),
    (917504,[721,0,292,1008,0]),
    (921600,[1569,0,218,1081,0,217,0,310]),
    (925696,[77,218,0,310,770,218,311,881,0,0,0,0,415,0,0,880]),
    (929792,[0,0,0,417,0,0,878,0,0,0,1297,94,18,0,345,839,0,93,0,17,0,68,0,0]),
    (933888,[269,839,91,0,0,0,0,87,0,0,275,0,0,1015,5,0,0,108,166,0,0,1014,0,64,0,50,0]),
    (937984,[81,1014,64,0,52,10,156,1143,0,1204,0,94]),
    (942080,[940,0,979,0,445,854,0,445,99]),
    (946176,[429,446,99,754,446,99,865,0,0,0,0,331,99,0,0]),
    (950272,[351,0,0,0,331,101,0,0,862,0,0,0,331,965,94,240,140]),
    (954368,[159,0,93,0,240,140,823,91,0,0,0,0,89,0,0,148,140,0,0,890,117,0,0,88,199,0,0]),
    (958464,[38,160,0,46,0,200,890,161,0,46,200,890,0,0,1299,0,0,120,0,0]),
    (962560,[113,1037,121,0,0,139,0,856,0,300,0,0,140,856,0]),
    (966656,[42,738,562,738,562,849,0,0,0,0,447,0,0]),
    (970752,[703,0,0,0,449,0,0,846,0,0,0,1297,94,397]),
    (974848,[511,0,93,0,397,807,91,0,0,0,0,397,0,0,1299,0,0]),
    (978944,[817,1133,167,1051,81,0,0]),
    (983040,[375,0,0,80,0,0,1216,0,0,945,0,352,0,0,945,0]),
    (987136,[185,224,722,578,722,348,229,833,0,0,0,0,233,0]),
    (991232,[220,0,0,832,0,0,0,210,22,0,230,0,0,830,0,0,0,209,0,23,1062,94,118]),
    (995328,[71,791,0,93,0,413,791,91,0,0,0,0,413,0,0,1299,0,0]),
    (999424,[709,475,824,0,307,167,824,0,0,306,0,0]),
    (1003520,[518,232,0,0,72,0,0,1224,0,0,921,0,376,0,0]),
    (1007616,[183,0,593,706,151,143,298,706,151,0,140,0,0,298]),
    (1011712,[104,0,0,0,0,37,141,0,0,297,0,0,816,0,0,0,481,0,0,814,0,0,0,1297]),
    (1015808,[9,429,775,0,93,0,143,0,26,257,775,91,0,0,0,0,85,0,0,56,0,25,257,0,0,815,139,0,0,83]),
    (1019904,[249,0,0,815,139,0,0,343,815,317,167,1133,0,0]),
    (1024000,[1194,0,0,1195,0,0,934,0,365,0]),
    (1028096,[535,0,365,0,26,215,690,394,215,690,394,8,206]),
    (1032192,[456,0,0,0,0,279,7,0,206,0,0,800,0,0,0,279,7,209,0,0,798,0,0,0,279]),
    (1036288,[266,94,187,0,256,759,0,93,0,187,257,759,91,0,0,0,0,183,0,0,0,0,257,0,0]),
    (1040384,[355,0,0,259,0,0,1301,813,0,0,317,167,815]),
    (1044480,[156,0,103,0,0,1195,0,101,0,0,1224,891,0,408]),
    (1048576,[887,0,153,0,253,216,674,155,244,8,216,674,155,243,0]),
    (1052672,[22,785,0,0,0,0,284,226,0,0,784,0,0,0,513,0,0,782,0,0,0]),
    (1056768,[618,94,461,743,0,93,0,461,743,91,0,0,0,0,461,0,0]),
    (1060864,[985,0,0,1018,282,1017,0,114,167]),
    (1064960,[513,115,0,0,1298,0,0,2100,0]),
    (1069056,[1239,0,438,202,658,439,0,201,658]),
    (1073152,[118,0,68,201,769,0,0,0,0,254,0,271,0,0,768,0,0,0,529,0,0,766,0,0,0]),
    (1077248,[970,94,477,727,0,93,0,477,727,91,0,0,0,0]),
    (1081344,[51,0,0,1299,0,0,1301,1133,167]),
    (1085440,[844,0,151,0,0,1146,0,150,0,0,1146,0,0]),
    (1089536,[289,0,362,937,0,361,0,294,642,362,0,294]),
    (1093632,[99,658,753,0,0,0,0,234,0,307,0,0,752,0,0,0,233,0,310,0,0]),
    (1097728,[21,0,0,0,1297,94,493,711,0,93,0,139,0,0,0,350,711,91,0,0,0,0]),
    (1101824,[67,0,350,0,0,1299,0,0,913,387,913,0]),
    (1105920,[63,167,914,218,0,0,1298,0,0]),
    (1110016,[641,0,1300,0,673,626,674]),
    (1114112,[451,674,737,0,0,0,0,559,0,0,736,0,0,0,246,0,313,0,0]),
    (1118208,[373,0,0,0,245,0,1050,94,509,695,0,93,0,509]),
    (1122304,[181,91,0,0,0,0,204,0,303,0,0,979,13,0,304,0,0,979,0,320]),
    (1126400,[30,247,9,142,167,732,0,20,235,0,0,140,0,0,899,20,0,0,232,0,0,140,0,0,920,0,0]),
    (1130496,[993,0,1300,0,689,610]),
    (1134592,[192,610,356,333,721,0,0,0,0,241,0,332,0,0,720,0,0,0,241,0]),
    (1138688,[4,0,0,718,0,0,0,242,1054,94,525,679,0,93,0,525]),
    (1142784,[533,91,0,0,0,0,220,0,303,0,0,864,0,113,13,0,304,0,0,864,114,0,320]),
    (1146880,[528,0,116,9,142,167,862,127,0,0,140,0,0,895,0,258,0,0,140,0,0]),
    (1150976,[204,0,310,828,0,471,0,827,0,141,0,328,0,232,594,143,0]),
    (1155072,[327,232,594,706,705,0,0,0,0,591,0,0,704,0,0,0,33,0,0]),
    (1159168,[372,0,0,702,0,0,0,34,0,0,1260,94,541,663,0,93,0]),
    (1163264,[221,663,91,0,0,0,0,236,0,303,0,0,979,13,0,304,0,0,979,0]),
    (1167360,[33,980,9,142,167,990,0,0,140,0,0,1155,0,0,140,0,0]),
    (1171456,[884,812,0,487,0,811,0,170,316,0,232]),
    (1175552,[205,171,0,316,232,578,172,549,689,0,0,0,0,607,0,0]),
    (1179648,[127,0,0,0,38,570,0,0,686,0,0,0,37,0,1258,41,0,51,557,647,0,41]),
    (1183744,[30,0,557,647,91,0,0,0,0,252,0,303,0,0,979,13,0,304,0,0]),
    (1187840,[79,0,320,980,9,142,167,990,0,0,140,0,0,1155,0,0]),
    (1191936,[42,0,0,1207,796,0,503,0,795,0,503,0,232]),
    (1196032,[557,505,232,562,151,586,673,0,0,0,0,35,0,152,433,0,0]),
    (1200128,[479,0,0,0,35,153,435,0,0,670,0,0,0,189,0,0,1105,94,98,0,0,472]),
    (1204224,[287,0,93,0,100,472,631,91,0,0,0,0,100,167,0,303,0,0,979,13,0,304,0,0]),
    (1208320,[166,0,279,0,320,699,0,279,9,142,167,990,0,0,140,0,0]),
    (1212416,[267,0,0,140,0,0,1207,780,0,519,0,779,0]),
    (1216512,[128,0,232,546,521,232,546,754,657,0,0,0,0]),
    (1220608,[172,0,0,656,0,0,0,641,0,0,654,0,0,0,1297,94]),
    (1224704,[23,615,0,44,48,0,589,615,43,0,0,45,0,0,0,0,284,0,303,0,0,657,0,0,319,13,0,304,0,0]),
    (1228800,[493,0,0,319,0,320,657,322,9,142,167,990,0,0,140,0,0]),
    (1232896,[299,0,0,333,0,0,140,0,0,1207,764,0,535,0,763,0]),
    (1236992,[496,0,232,530,537,232,530,770,641,0,0,0,0]),
    (1241088,[540,0,0,640,0,0,0,188,0,467,0,0,638,0,0,0,187,0,0,1107,94,97,0]),
    (1245184,[391,599,0,93,0,98,506,599,91,0,0,0,0,110,189,0,303,0,0,804,0,173,13,0]),
    (1249280,[201,0,0,804,174,0,320,980,9,142,167,990,0,0,140,0,0]),
    (1253376,[1003,0,0,140,0,0,1207,748,0,551,0]),
    (1257472,[311,0,551,0,232,514,313,239,232,514,313,0,471]),
    (1261568,[232,0,0,0,0,199,471,0,0,624,0,0,0,673,0,0,622,0,0,0]),
    (1265664,[42,94,621,583,0,93,0,621,583,91,0,0,0,0,316,0,303,0,0]),
    (1269760,[249,13,0,304,0,0,979,0,320,980,9,142,167]),
    (1273856,[70,0,0,140,0,0,1155,0,0,140,0,0,1207,732,0,567,0]),
    (1277952,[663,0,567,0,232,498,569,232,498,802]),
    (1282048,[584,0,0,0,0,687,0,0,608,0,0,0,689,0,0,606,0,0,0]),
    (1286144,[394,94,637,567,0,93,0,637,567,91,0,0,0,0,332,0,303,0,0]),
    (1290240,[617,13,0,304,0,0,979,0,320,980,9,142,167]),
    (1294336,[438,0,0,140,0,0,1155,0,0,140,0,0,1207,716,0]),
    (1298432,[298,0,715,0,583,0,232,482,585,232,482]),
    (1302528,[342,593,0,0,0,0,703,0,0,592,0,0,0,705,0,0,590,0,0,0]),
    (1306624,[746,94,653,551,0,93,0,653,551,91,0,0,0,0,348,0]),
    (1310720,[3,0,0,979,13,0,304,0,0,979,0,320,980,9,142,167]),
    (1314816,[806,0,0,140,0,0,1155,0,0,140,0,0,1207]),
    (1318912,[65,0,599,0,699,0,599,0,232,466,601,232,466]),
    (1323008,[710,577,0,0,0,0,719,0,0,576,0,0,0,721,0,0,574,0,0,0]),
    (1327104,[1098,94,669,535,0,93,0,669,535,91,0,0,0,0]),
    (1331200,[66,0,303,0,0,979,13,0,304,0,0,979,0,320,980,9]),
    (1335296,[15,167,990,0,0,140,0,0,1155,0,0,140,0,0,1207]),
    (1339392,[417,0,615,0,683,0,150,0,0,0,461,0,232,450,151,0,0,0,462,232]),
    (1343488,[227,150,0,0,0,0,695,561,0,0,0,0,35,0,0,697,0,0,560,0,0,0,737,0,0]),
    (1347584,[149,0,0,0,1297,94,685,519,0,93,0,685,519]),
    (1351680,[49,0,0,0,0,100,0,0,277,0,303,0,0,556,0,0,0,154,0,0,262,13,0,304,0,0,557,0,0,154,264,0,320,557,0,0,0]),
    (1355776,[230,9,142,167,990,0,0,140,0,0,1155,0,0,140,0,0]),
    (1359872,[100,668,0,631,0,667,0,631,0,232,434,633]),
    (1363968,[144,434,866,545,0,0,0,0,751,0,0,544,0,0,0,753,0,0]),
    (1368064,[501,0,0,0,1297,94,701,503,0,93,0,701]),
    (1372160,[309,91,0,0,0,0,396,0,303,0,0,540,0,0,0,154,280,13,0,304,0,0,541,0,0,152,0,0,280,0,320]),
    (1376256,[159,0,0,0,151,0,0,281,9,142,167,696,0,0,291,0,0,140,0,0,862,0,0,290,0,0,140,0,0]),
    (1380352,[124,0,0,341,652,0,305,341,0,651,0,647,0,232,418]),
    (1384448,[279,232,418,882,529,0,0,0,0,767,0,0,528,0,0,0]),
    (1388544,[324,0,0,526,0,0,0,1297,94,717,487,0,93,0]),
    (1392640,[173,487,91,0,0,0,0,412,0,303,0,0,524,0,0,0,146,0,303,13,0,304,0,0,525,0,0,145,0,7,0,0,294,0,320]),
    (1396736,[511,0,0,0,451,9,142,167,990,0,0,140,0,0,1155,0,0,140,0,0]),
    (1400832,[836,636,0,663,0,635,0,663,0,232,402]),
    (1404928,[647,232,402,898,513,0,0,0,0,783,0,0,512,0,0,0]),
    (1409024,[692,0,0,510,0,0,0,1297,94,733,471,0,93,0]),
    (1413120,[541,471,91,0,0,0,0,428,0,303,0,0,508,0,0,0,146,0,319,13,0,304,0,0,509,0,0,145,0,7,0,0]),
    (1417216,[31,0,320,509,0,0,0,467,9,142,167,990,0,0,140,0,0,1155,0,0,140,0,0]),
    (1421312,[1204,620,0,679,0,619,0,679,0,232]),
    (1425408,[333,681,232,386,914,497,0,0,0,0,799,0,0]),
    (1429504,[255,0,0,0,801,0,0,494,0,0,0,1297,94,749]),
    (1433600,[63,0,93,0,749,455,91,0,0,0,0,444,0,303,0,0,492,0,0,0,146,0,335,13,0,304,0,0,493,0,0]),
    (1437696,[61,0,7,0,0,326,0,320,493,0,0,0,483,9,142,167,990,0,0,140,0,0]),
    (1441792,[219,0,0,140,0,0,1207,604,0,695,0,603,0]),
    (1445888,[80,0,232,370,697,232,370,930,481,0,0,0,0]),
    (1449984,[124,0,0,480,0,0,0,817,0,0,478,0,0,0,1297,94,765]),
    (1454080,[415,0,93,0,765,439,91,0,0,0,0,460,0,303,0,0,476,0,0,0,146,0,351,13,0,304,0,0]),
    (1458176,[265,0,0,145,0,7,0,0,342,0,320,477,0,0,0,499,9,142,167,990,0,0,140,0,0]),
    (1462272,[587,0,0,140,0,0,1207,588,0,711,0,587,0]),
    (1466368,[448,0,232,354,713,232,354,946,465,0,0,0,0]),
    (1470464,[492,0,0,464,0,0,0,833,0,0,462,0,0,0,1297,94]),
    (1474560,[343,423,0,93,0,781,423,91,0,0,0,0,476,0,303,0,0,460,0,0,0,146,0,367,13,0]),
    (1478656,[153,0,0,461,0,0,145,0,7,0,0,358,0,320,461,0,0,0,515,9,142,167,990,0,0,140,0,0]),
    (1482752,[955,0,0,140,0,0,1207,572,0,727,0]),
    (1486848,[87,0,727,0,232,338,729,232,338,962]),
    (1490944,[8,0,0,0,0,847,0,0,448,0,0,0,849,0,0,446,0,0,0,1297,94]),
    (1495040,[711,407,0,93,0,797,407,91,0,0,0,0,492,0,303,0,0,444,0,0,0,146,0]),
    (1499136,[201,13,0,304,0,0,445,0,0,145,0,7,0,0,374,0,320,445,0,0,0,531,9,142,167]),
    (1503232,[22,0,0,140,0,0,1155,0,0,140,0,0,1207,556,0,743,0]),
    (1507328,[439,0,743,0,232,322,745,232,322,978]),
    (1511424,[360,0,0,0,0,863,0,0,432,0,0,0,865,0,0,430,0,0,0]),
    (1515520,[170,94,813,391,0,93,0,813,391,91,0,0,0,0,508,0,303,0,0]),
    (1519616,[18,0,0,0,146,0,399,13,0,304,0,0,429,0,0,145,0,7,0,0,390,0,320,429,0,0,0,547,9,142,167]),
    (1523712,[390,0,0,140,0,0,1155,0,0,140,0,0,1207,540,0]),
    (1527808,[250,0,539,0,759,0,232,306,761,232,306]),
    (1531904,[294,417,0,0,0,0,879,0,0,416,0,0,0,881,0,0,414,0,0,0]),
    (1536000,[522,94,829,375,0,93,0,829,375,91,0,0,0,0,524,0,303,0,0]),
    (1540096,[370,0,0,0,146,0,415,13,0,304,0,0,413,0,0,145,0,7,0,0,406,0,320,413,0,0,0,563,9,142,167]),
    (1544192,[758,0,0,140,0,0,1155,0,0,140,0,0,1207,524,0]),
    (1548288,[618,0,523,0,775,0,232,290,777,232,290]),
    (1552384,[662,401,0,0,0,0,895,0,0,400,0,0,0,897,0,0,398,0,0,0]),
    (1556480,[874,94,845,359,0,93,0,845,359,91,0,0,0,0]),
    (1560576,[18,0,303,0,0,396,0,0,0,146,0,431,13,0,304,0,0,397,0,0,145,0,7,0,0,422,0,320,397,0,0,0,579,9,142]),
    (1564672,[135,990,0,0,140,0,0,1155,0,0,140,0,0,1207]),
    (1568768,[193,0,791,0,507,0,791,0,232,274,793,232]),
    (1572864,[3,1026,385,0,0,0,0,911,0,0,384,0,0,0,913,0,0,382,0,0,0]),
    (1576960,[1226,94,861,343,0,93,0,861,343,91,0,0,0,0]),
    (1581056,[386,0,303,0,0,380,0,0,0,146,0,447,13,0,304,0,0,381,0,0,145,0,7,0,0,438,0,320,381,0,0,0]),
    (1585152,[182,9,142,167,990,0,0,140,0,0,1155,0,0,140,0,0]),
    (1589248,[52,492,0,807,0,491,0,807,0,232,258,809]),
    (1593344,[96,258,1042,369,0,0,0,0,927,0,0,368,0,0,0,929,0,0]),
    (1597440,[277,0,0,0,1297,94,877,327,0,93,0,877]),
    (1601536,[85,91,0,0,0,0,572,0,303,0,0,364,0,0,0,146,0,463,13,0,304,0,0,365,0,0,145,0,7,0,0,454,0,320,365,0,0,0]),
    (1605632,[550,9,142,167,990,0,0,140,0,0,1155,0,0,140,0,0]),
    (1609728,[420,476,0,823,0,475,0,823,0,232,242]),
    (1613824,[231,232,242,1058,353,0,0,0,0,943,0,0,352,0,0,0]),
    (1617920,[276,0,0,350,0,0,0,1297,94,893,311,0,93,0]),
    (1622016,[125,311,91,0,0,0,0,588,0,303,0,0,348,0,0,0,146,0,479,13,0,304,0,0,349,0,0,145,0,7,0,0,470,0,320]),
    (1626112,[287,0,0,0,627,9,142,167,990,0,0,140,0,0,1155,0,0,140,0,0]),
    (1630208,[788,460,0,839,0,459,0,839,0,232,226]),
    (1634304,[599,232,226,1074,337,0,0,0,0,959,0,0,336,0,0,0]),
    (1638400,[644,0,0,334,0,0,0,1297,94,909,295,0,93,0]),
    (1642496,[493,295,91,0,0,0,0,604,0,303,0,0,332,0,0,0,146,0,495,13,0,304,0,0,333,0,0,145,0,7,0,0,486,0]),
    (1646592,[305,333,0,0,0,643,9,142,167,990,0,0,140,0,0,1155,0,0,140,0,0]),
    (1650688,[1156,444,0,855,0,443,0,855,0,232]),
    (1654784,[109,857,232,210,1090,321,0,0,0,0,975,0,0]),
    (1658880,[31,0,0,0,977,0,0,318,0,0,0,1297,94,925,279,0,93,0]),
    (1662976,[861,279,91,0,0,0,0,620,0,303,0,0,316,0,0,0,146,0,511,13,0,304,0,0,317,0,0,145,0,7,0,0]),
    (1667072,[351,0,320,317,0,0,0,659,9,142,167,990,0,0,140,0,0]),
    (1671168,[171,0,0,140,0,0,1207,428,0,871,0,427,0]),
    (1675264,[32,0,232,194,873,232,194,1106,305,0,0,0,0]),
    (1679360,[76,0,0,304,0,0,0,993,0,0,302,0,0,0,1297,94,941]),
    (1683456,[191,0,93,0,941,263,91,0,0,0,0,636,0,303,0,0,300,0,0,0,146,0,527,13,0,304,0,0]),
    (1687552,[41,0,0,145,0,7,0,0,518,0,320,301,0,0,0,675,9,142,167,990,0,0,140,0,0]),
    (1691648,[539,0,0,140,0,0,1207])]} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def active100 : {n : ℕ // n = maskPieces [
    (413696,[1773,1301]),
    (417792,[281,1301,0,0,1299,0,0]),
    (421888,[91,0,0,1299,0,0,1301,1301]),
    (425984,[1205]),
    (458752,[3634,0]),
    (462848,[840,0,1300,0,1300,0]),
    (827392,[929,0,0,0,1299,0,0,0,1298,0,0,0]),
    (831488,[2109,0,0,0,1297,0,0,0]),
    (835584,[616,0,0,0]),
    (958464,[2916,0,0,0,0]),
    (962560,[122,0,0,0,0,1297,0,0,0,0]),
    (974848,[866,0,1300,0,0,1125,0,0,171,0,0]),
    (978944,[503,0,171,0,0,1126,0,0,0,0,170,1129,0]),
    (995328,[1234,0,1300,0,0,1299,0,0]),
    (999424,[1044,0,0,1301]),
    (1015808,[176,0,0,1299,0,0,121,0,1176,0,0,121,0,0]),
    (1019904,[110,0,0,1299,0,0,1301]),
    (1036288,[1970,0,1300,0,0]),
    (1040384,[478,0,0,1299,0,0,1301]),
    (1056768,[2338,0,1300,0,0]),
    (1060864,[846,0,0,1299,0,0,1301]),
    (1077248,[2706,0,1300,0,0]),
    (1081344,[1214,0,0,1299,0,0,1301]),
    (1097728,[3074,0]),
    (1101824,[280,0,0,1299,0,0,1299,0,0]),
    (1105920,[92,3637,0,0]),
    (1110016,[936,0,0,1299,0,0,1299,0,0]),
    (1114112,[746,0,0]),
    (1118208,[3442,0]),
    (1122304,[648,0,0,1299,0,0,1299,0,0]),
    (1126400,[460]),
    (1138688,[3810,0]),
    (1142784,[1016,0,0,1299,0,0,1299,0,0]),
    (1146880,[828]),
    (1163264,[82,0,999,0,299,0,0,998,0,299,0,0,997,0,0,299,0,0]),
    (1167360,[892,0,0,301,997,0,0,1299]),
    (1171456,[702]),
    (1183744,[450,0,1300,0,0,1299,0,0]),
    (1187840,[260,0,0,1301]),
    (1204224,[818,0,1300,0,0,1299,0,0]),
    (1208320,[628,0,0,1301]),
    (1216512,[2536,0,0,0,1298,0,0,0]),
    (1220608,[1045,1301]),
    (1224704,[1186,0,1300,0,0,1299,0,0]),
    (1228800,[996,0,0,1301]),
    (1245184,[1554,0,1300,0,0]),
    (1249280,[62,0,0,1299,0,0,1301]),
    (1265664,[1922,0,1300,0,0]),
    (1269760,[430,0,0,1299,0,0,1301]),
    (1286144,[2290,0,1300,0,0]),
    (1290240,[798,0,0,1299,0,0,1301]),
    (1306624,[2658,0,1300,0,0]),
    (1310720,[1166,0,0,1299,0,0,1301]),
    (1327104,[3026,0]),
    (1331200,[232,0,0,1299,0,0,1299,0,0]),
    (1335296,[44]),
    (1347584,[3394,0]),
    (1351680,[600,0,0,1299,0,0,1299,0,0]),
    (1355776,[412]),
    (1368064,[3762,0]),
    (1372160,[968,0,0,1299,0,0,1299,0,0]),
    (1376256,[780]),
    (1392640,[34,0,1300,0,0,1299,0,0,1299,0,0]),
    (1396736,[1148]),
    (1413120,[402,0,1300,0,0,1299,0,0]),
    (1417216,[212,0,0,1301]),
    (1433600,[770,0,1300,0,0,1299,0,0]),
    (1437696,[580,0,0,1301]),
    (1454080,[1138,0,1300,0,0,1299,0,0]),
    (1458176,[948,0,0,1301]),
    (1474560,[1506,0,1300,0,0]),
    (1478656,[14,0,0,1299,0,0,1301]),
    (1495040,[1874,0,1300,0,0]),
    (1499136,[382,0,0,1299,0,0,1301]),
    (1515520,[2242,0,1300,0,0]),
    (1519616,[750,0,0,1299,0,0,1301]),
    (1536000,[2610,0,1300,0,0]),
    (1540096,[1118,0,0,1299,0,0,1301]),
    (1556480,[2978,0]),
    (1560576,[184,0,0,1299,0,0,1299,0,0,1301]),
    (1576960,[3346,0]),
    (1581056,[552,0,0,1299,0,0,1299,0,0]),
    (1585152,[364]),
    (1597440,[3714,0]),
    (1601536,[920,0,0,1299,0,0,1299,0,0]),
    (1605632,[732]),
    (1617920,[4082,0]),
    (1622016,[1288,0,0,1299,0,0,1299,0,0]),
    (1626112,[1100]),
    (1642496,[354,0,1300,0,0,1299,0,0]),
    (1646592,[164,0,0,1301]),
    (1662976,[722,0,1300,0,0,1299,0,0]),
    (1667072,[532,0,0,1301]),
    (1683456,[1090,0,1300,0,0,1299,0,0]),
    (1687552,[900,0,0,1301])]} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def active28 : {n : ℕ // n = maskPieces [
    (331776,[1673,0,0,1298,0,0,0]),
    (335872,[182,0,1225,0,73,0,1225,0,1300,0]),
    (450560,[3988,0,0]),
    (454656,[1194,0,0]),
    (479232,[1479,0,0,0,1298,0,0,0,1300,0]),
    (483328,[1291]),
    (569344,[2377,0,0,0,1298,0,0,0]),
    (573440,[886,0,0,1299,0,0]),
    (733184,[2588,0,1300,0]),
    (737280,[1094,0,0,0,1299,0,0]),
    (757760,[218,0,0,1299,0,0]),
    (765952,[3715,0,0]),
    (770048,[921,0,0]),
    (790528,[102,0,1300,0,1300,0]),
    (811008,[542,0,0,1299,0,0,1299,0,0]),
    (815104,[352,0,0,3731,0,0,0]),
    (819200,[1292,0,0,0,1298,0,1301]),
    (864256,[3269,0]),
    (868352,[475,0,0,0,1297,0,0,0,0,1297,0,0,0]),
    (872448,[286,0]),
    (917504,[685,0,0,1299,0,0]),
    (987136,[1599,0,0,1299,0,0]),
    (1007616,[1967,0,0,1299,0,0]),
    (1015808,[199,0,0,0,1298,0,0,0,1298,0]),
    (1019904,[10]),
    (1028096,[2335,0,0,1299,0,0]),
    (1048576,[2703,0,0,1299,0,0]),
    (1052672,[3463,0]),
    (1056768,[669,0,1300,0]),
    (1069056,[3071,0,0]),
    (1073152,[277,0,0]),
    (1089536,[3439,0,0]),
    (1093632,[645,0,0]),
    (1110016,[3807,0,0]),
    (1114112,[1013,0,0]),
    (1134592,[79,0,0,1299,0,0]),
    (1155072,[447,0,0,1299,0,0]),
    (1175552,[815,0,0,1299,0,0]),
    (1196032,[1183,0,0,1299,0,0]),
    (1216512,[1551,0,0,1299,0,0]),
    (1236992,[1919,0,0,1299,0,0]),
    (1257472,[2287,0,0,1299,0,0]),
    (1265664,[1390,0,0,1299,0,0]),
    (1277952,[2655,0,0,1299,0,0]),
    (1298432,[3023,0,0]),
    (1302528,[229,0,0]),
    (1318912,[3391,0,0]),
    (1323008,[597,0,0]),
    (1339392,[3759,0,0]),
    (1343488,[965,0,0]),
    (1363968,[31,0,0,1299,0,0]),
    (1384448,[399,0,0,1299,0,0]),
    (1404928,[767,0,0,1299,0,0]),
    (1425408,[1135,0,0,1299,0,0]),
    (1445888,[1503,0,0,1299,0,0]),
    (1466368,[1871,0,0,1299,0,0]),
    (1486848,[2239,0,0,1299,0,0]),
    (1507328,[2607,0,0,1299,0,0]),
    (1527808,[2975,0,0]),
    (1531904,[181,0,0]),
    (1548288,[3343,0,0]),
    (1552384,[549,0,0]),
    (1568768,[3711,0,0]),
    (1572864,[917,0,0]),
    (1589248,[4079,0,0]),
    (1593344,[1285,0,0]),
    (1613824,[351,0,0,1299,0,0]),
    (1634304,[719,0,0,1299,0,0]),
    (1654784,[1087,0,0,1299,0,0]),
    (1675264,[1455,0,0,1299,0,0])]} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def active44 : {n : ℕ // n = maskPieces [
    (716800,[2084,0,1300,0]),
    (720896,[592,0,0,1300,0,1300,0,0]),
    (724992,[3096,0,0,0,0,0,0]),
    (729088,[302,0,0,0,0,0,1295,0,0,0,0,0,0]),
    (937984,[2337,1301,0,0]),
    (942080,[845,0,0,0,0,1299,0,0])]} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def mG4 : {n : ℕ // n = trif 1301 ^^^ (active144.1 ||| active100.1 ||| active28.1 ||| active44.1)} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def mG144 : {n : ℕ // n = mG4.1 ||| active144.1} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def mG100 : {n : ℕ // n = mG4.1 ||| active100.1} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def mG28 : {n : ℕ // n = mG4.1 ||| active28.1} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def mG44 : {n : ℕ // n = mG4.1 ||| active44.1} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def mN4 : {n : ℕ // n = trif 1301 ^^^ (readers (trif 1301 ^^^ mG4.1) &&& trif 1301)} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def mN144 : {n : ℕ // n = trif 1301 ^^^ (readers (trif 1301 ^^^ mG144.1) &&& trif 1301)} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def mN100 : {n : ℕ // n = trif 1301 ^^^ (readers (trif 1301 ^^^ mG100.1) &&& trif 1301)} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def mN28 : {n : ℕ // n = trif 1301 ^^^ (readers (trif 1301 ^^^ mG28.1) &&& trif 1301)} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def mN44 : {n : ℕ // n = trif 1301 ^^^ (readers (trif 1301 ^^^ mG44.1) &&& trif 1301)} := ⟨_, by conv => rhs; whnf⟩

/-- Check a bounded block against a periodicity mask from a concrete state. -/
def periodBlock (d c t mask : ℕ) (s : S3) : Prop :=
  ∀ j < d, ((iter3 j t s).g ^^^ (iter3 (j+c) t s).g) &&& mask = 0

lemma period_from_block (d c t mask : ℕ) (s : S3)
    (hs : st t = s) (h : periodBlock d c t mask s) (j : ℕ) (hj : j < d) :
    (G (t+j) ^^^ G (t+j+c)) &&& mask = 0 := by
  rw [G_iter t j s hs, Nat.add_assoc, G_iter t (j+c) s hs]
  exact h j hj

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma bp4_0 : periodBlock 100 4 3500 mG4.1 (S3.mk ckg35.1 ckre35.1 ckrd35.1) := by
  unfold periodBlock
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma bp4_100 : periodBlock 100 4 3600 mG4.1 (S3.mk ckg36.1 ckre36.1 ckrd36.1) := by
  unfold periodBlock
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma bp4_200 : periodBlock 89 4 3700 mG4.1 (S3.mk ckg37.1 ckre37.1 ckrd37.1) := by
  unfold periodBlock
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma allp4 (k : ℕ) (hk : k < 289) : ((iter3 k 3500 s0).g ^^^ (iter3 (k+4) 3500 s0).g) &&& mG4.1 = 0 := by
  rw [← G_iter 3500 k s0 st_s0, ← G_iter 3500 (k+4) s0 st_s0, ← Nat.add_assoc]
  by_cases h0 : k < 100
  · have he := period_from_block 100 4 3500 mG4.1 _ st_3500 bp4_0 (k-0) (by omega)
    have eq : 3500+(k-0)=3500+k := by omega
    rwa [eq] at he
  by_cases h100 : k < 200
  · have he := period_from_block 100 4 3600 mG4.1 _ st_3600 bp4_100 (k-100) (by omega)
    have eq : 3600+(k-100)=3500+k := by omega
    rwa [eq] at he
  have he := period_from_block 89 4 3700 mG4.1 _ st_3700 bp4_200 (k-200) (by omega)
  have eq : 3700+(k-200)=3500+k := by omega
  rwa [eq] at he

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma bp144_0 : periodBlock 100 144 3500 mG144.1 (S3.mk ckg35.1 ckre35.1 ckrd35.1) := by
  unfold periodBlock
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma bp144_100 : periodBlock 49 144 3600 mG144.1 (S3.mk ckg36.1 ckre36.1 ckrd36.1) := by
  unfold periodBlock
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma allp144 (k : ℕ) (hk : k < 149) : ((iter3 k 3500 s0).g ^^^ (iter3 (k+144) 3500 s0).g) &&& mG144.1 = 0 := by
  rw [← G_iter 3500 k s0 st_s0, ← G_iter 3500 (k+144) s0 st_s0, ← Nat.add_assoc]
  by_cases h0 : k < 100
  · have he := period_from_block 100 144 3500 mG144.1 _ st_3500 bp144_0 (k-0) (by omega)
    have eq : 3500+(k-0)=3500+k := by omega
    rwa [eq] at he
  have he := period_from_block 49 144 3600 mG144.1 _ st_3600 bp144_100 (k-100) (by omega)
  have eq : 3600+(k-100)=3500+k := by omega
  rwa [eq] at he

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma bp100_0 : periodBlock 100 100 3500 mG100.1 (S3.mk ckg35.1 ckre35.1 ckrd35.1) := by
  unfold periodBlock
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma bp100_100 : periodBlock 93 100 3600 mG100.1 (S3.mk ckg36.1 ckre36.1 ckrd36.1) := by
  unfold periodBlock
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma allp100 (k : ℕ) (hk : k < 193) : ((iter3 k 3500 s0).g ^^^ (iter3 (k+100) 3500 s0).g) &&& mG100.1 = 0 := by
  rw [← G_iter 3500 k s0 st_s0, ← G_iter 3500 (k+100) s0 st_s0, ← Nat.add_assoc]
  by_cases h0 : k < 100
  · have he := period_from_block 100 100 3500 mG100.1 _ st_3500 bp100_0 (k-0) (by omega)
    have eq : 3500+(k-0)=3500+k := by omega
    rwa [eq] at he
  have he := period_from_block 93 100 3600 mG100.1 _ st_3600 bp100_100 (k-100) (by omega)
  have eq : 3600+(k-100)=3500+k := by omega
  rwa [eq] at he

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma bp28_0 : periodBlock 100 28 3500 mG28.1 (S3.mk ckg35.1 ckre35.1 ckrd35.1) := by
  unfold periodBlock
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma bp28_100 : periodBlock 100 28 3600 mG28.1 (S3.mk ckg36.1 ckre36.1 ckrd36.1) := by
  unfold periodBlock
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma bp28_200 : periodBlock 65 28 3700 mG28.1 (S3.mk ckg37.1 ckre37.1 ckrd37.1) := by
  unfold periodBlock
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma allp28 (k : ℕ) (hk : k < 265) : ((iter3 k 3500 s0).g ^^^ (iter3 (k+28) 3500 s0).g) &&& mG28.1 = 0 := by
  rw [← G_iter 3500 k s0 st_s0, ← G_iter 3500 (k+28) s0 st_s0, ← Nat.add_assoc]
  by_cases h0 : k < 100
  · have he := period_from_block 100 28 3500 mG28.1 _ st_3500 bp28_0 (k-0) (by omega)
    have eq : 3500+(k-0)=3500+k := by omega
    rwa [eq] at he
  by_cases h100 : k < 200
  · have he := period_from_block 100 28 3600 mG28.1 _ st_3600 bp28_100 (k-100) (by omega)
    have eq : 3600+(k-100)=3500+k := by omega
    rwa [eq] at he
  have he := period_from_block 65 28 3700 mG28.1 _ st_3700 bp28_200 (k-200) (by omega)
  have eq : 3700+(k-200)=3500+k := by omega
  rwa [eq] at he

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma bp44_0 : periodBlock 100 44 3500 mG44.1 (S3.mk ckg35.1 ckre35.1 ckrd35.1) := by
  unfold periodBlock
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma bp44_100 : periodBlock 100 44 3600 mG44.1 (S3.mk ckg36.1 ckre36.1 ckrd36.1) := by
  unfold periodBlock
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma bp44_200 : periodBlock 49 44 3700 mG44.1 (S3.mk ckg37.1 ckre37.1 ckrd37.1) := by
  unfold periodBlock
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma allp44 (k : ℕ) (hk : k < 249) : ((iter3 k 3500 s0).g ^^^ (iter3 (k+44) 3500 s0).g) &&& mG44.1 = 0 := by
  rw [← G_iter 3500 k s0 st_s0, ← G_iter 3500 (k+44) s0 st_s0, ← Nat.add_assoc]
  by_cases h0 : k < 100
  · have he := period_from_block 100 44 3500 mG44.1 _ st_3500 bp44_0 (k-0) (by omega)
    have eq : 3500+(k-0)=3500+k := by omega
    rwa [eq] at he
  by_cases h100 : k < 200
  · have he := period_from_block 100 44 3600 mG44.1 _ st_3600 bp44_100 (k-100) (by omega)
    have eq : 3600+(k-100)=3500+k := by omega
    rwa [eq] at he
  have he := period_from_block 49 44 3700 mG44.1 _ st_3700 bp44_200 (k-200) (by omega)
  have eq : 3700+(k-200)=3500+k := by omega
  rwa [eq] at he

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def certC : Cert 3500 s0 where
  G4 := mG4.1
  G144 := mG144.1
  G100 := mG100.1
  G28 := mG28.1
  G44 := mG44.1
  N4 := mN4.1
  N144 := mN144.1
  N100 := mN100.1
  N28 := mN28.1
  N44 := mN44.1
  sup4 := by decide +kernel
  sup144 := by decide +kernel
  sup100 := by decide +kernel
  sup28 := by decide +kernel
  sup44 := by decide +kernel
  per4 := allp4
  per144 := allp144
  per100 := allp100
  per28 := allp28
  per44 := allp44
  cov := by decide +kernel
  rd4 := by decide +kernel
  rd144 := by decide +kernel
  rd100 := by decide +kernel
  rd28 := by decide +kernel
  rd44 := by decide +kernel
  x1 := by decide +kernel
  x2 := by decide +kernel
  x3 := by decide +kernel
  x4 := by decide +kernel
  x5 := by decide +kernel
  x6 := by decide +kernel
  covN := by decide +kernel
  idA := by decide +kernel
  idB := by decide +kernel
  idC := by decide +kernel
  idD380 := by decide +kernel
  idD381 := by decide +kernel
  idD428 := by decide +kernel
  idD429 := by decide +kernel
  hc1 := by decide +kernel
  hc2 := by decide +kernel
  hc3 := by decide +kernel
  hc4 := by decide +kernel

/-- H1, H2, H3 of the reduction for every `t ≥ 30`. -/
theorem H123_all :
    (∀ t : ℕ, 30 ≤ t → t % 2 = 1 → ¬ (cell 541 t 7 2 = true ∧ cell 541 t 8 3 = true)) ∧
    (∀ t : ℕ, 30 ≤ t → t % 2 = 1 → cell 541 t 11 3 = false) ∧
    (∀ t : ℕ, 30 ≤ t → t % 2 = 0 → (cell 541 t 11 3 = true ∨ cell 541 t 12 4 = true)) :=
  H123_cert 3500 s0 (by norm_num) st_s0 certC
    (fun n h1 h2 => (ok_all n h1 (by omega)).1)
    (fun T hT => by
      by_cases h0 : T = 0
      · rw [h0]
        unfold hok
        rw [decide_eq_true (show (0 : ℕ) < 30 by norm_num), Bool.true_or]
      · exact (ok_all T (by omega) (by omega)).2)

end A282985ED


theorem OMA.solution : type_of% @OMA.S_oeis_a282984.main := by
  have K := A282985ED.H123_all
  have center := A282985Aux.axisH1_of_corner K.1 K.2.1 K.2.2
  have shift := A282985Aux.axisH2_of_mid (A282985Aux.axisH2mid_of_corner K.1 K.2.1 K.2.2)
  apply OMA.R_oeis_a282984_R1.main
  · intro t x ht hx
    exact center t ht x hx
  · intro t x ht hx hxt
    simpa only [Nat.cast_add,Nat.cast_ofNat] using shift t ht x hx hxt
