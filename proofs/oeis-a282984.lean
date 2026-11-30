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


/-! The 16-step checkpoints and three boundary tests of mw079's companion full left-axis certificate keep each kernel reduction small. The exception masks and independent integer replay use the window starting at time 3500. -/

def ini : S3 := ⟨2 ^ 0, 0, 0⟩

lemma st_0 : st 0 = ini := rfl

lemma st_next (d t : ℕ) (s : S3) (hs : st t = s) (s' : S3) (h : s' = iter3 d t s) : st (t + d) = s' := by
  rw [st_add d t, hs]
  exact h.symm

/-- the identities with lag 144, lag 48 and lag 96 -/
def idA (g0 g144 : ℕ) : Bool := decide (rowp g144 1300 0 429 = rowp g0 1156 0 429)
def idB (g0 g48 : ℕ) : Bool :=
  decide (segp g48 1253 381 48 = segp g0 1157 429 48) && decide (segp g0 1157 428 48 = segp g48 1253 380 48)
def idC (g0 g96 : ℕ) : Bool :=
  decide (segp g0 1157 381 96 = segp g96 1205 429 96) && decide (rowp g96 1300 429 872 = rowp g0 1252 381 872) &&
  decide (segp g96 1205 428 96 = segp g0 1157 380 96)

lemma idok_of (g0 g48 g96 g144 : ℕ) (a : idA g0 g144 = true) (b : idB g0 g48 = true) (c : idC g0 g96 = true) :
    idok g0 g48 g96 g144 = true := by
  unfold idok
  unfold idA at a
  unfold idB at b
  unfold idC at c
  rw [Bool.and_eq_true] at b
  rw [Bool.and_eq_true, Bool.and_eq_true] at c
  rw [a, b.1, b.2, c.1.1, c.1.2, c.2]
  rfl

def chA (d t : ℕ) (s0 s3 : S3) : Prop :=
  ∀ j, j < d → (decide (t + j = 0) || idA (iter3 j t s0).g (iter3 j (t + 144) s3).g) = true
def chB (d t : ℕ) (s0 s1 : S3) : Prop :=
  ∀ j, j < d → (decide (t + j = 0) || idB (iter3 j t s0).g (iter3 j (t + 48) s1).g) = true
def chC (d t : ℕ) (s0 s2 : S3) : Prop :=
  ∀ j, j < d → (decide (t + j = 0) ||
    (idC (iter3 j t s0).g (iter3 j (t + 96) s2).g && hok (t + j) (iter3 j t s0).g)) = true

lemma chunk_ids3 (d t : ℕ) (s0 s1 s2 s3 : S3) (h0 : st t = s0) (h1 : st (t + 48) = s1) (h2 : st (t + 96) = s2)
    (h3 : st (t + 144) = s3) (ha : chA d t s0 s3) (hb : chB d t s0 s1) (hc : chC d t s0 s2) :
    ∀ n, 1 ≤ n → t ≤ n → n < t + d → IdsQ n ∧ hok n (G n) = true := by
  intro n hn1 hn2 hn3
  obtain ⟨j, rfl⟩ : ∃ j, n = t + j := ⟨n - t, by omega⟩
  have hj : j < d := by omega
  have ha' := ha j hj
  have hb' := hb j hj
  have hc' := hc j hj
  rw [Bool.or_eq_true] at ha' hb' hc'
  have nz : ¬ (t + j = 0) := by omega
  have ha2 := ha'.resolve_left (fun h => nz (of_decide_eq_true h))
  have hb2 := hb'.resolve_left (fun h => nz (of_decide_eq_true h))
  have hc2 := hc'.resolve_left (fun h => nz (of_decide_eq_true h))
  rw [Bool.and_eq_true] at hc2
  have hc3 := hc2.1
  have hc4 := hc2.2
  rw [← G_iter t j s0 h0, ← G_iter (t + 144) j s3 h3] at ha2
  rw [← G_iter t j s0 h0, ← G_iter (t + 48) j s1 h1] at hb2
  rw [← G_iter t j s0 h0, ← G_iter (t + 96) j s2 h2] at hc3
  rw [← G_iter t j s0 h0] at hc4
  refine ⟨IdsQ_of_idok (t + j) ?_, hc4⟩
  rw [show t + j + 48 = t + 48 + j by omega, show t + j + 96 = t + 96 + j by omega,
    show t + j + 144 = t + 144 + j by omega]
  exact idok_of _ _ _ _ ha2 hb2 hc3

set_option maxRecDepth 1000000 in
def c1 : {s : S3 // s = iter3 16 0 ini} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t1 : st 16 = c1.1 := st_next 16 0 ini st_0 c1.1 c1.2
set_option maxRecDepth 1000000 in
def c2 : {s : S3 // s = iter3 16 16 c1.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t2 : st 32 = c2.1 := st_next 16 16 c1.1 t1 c2.1 c2.2
set_option maxRecDepth 1000000 in
def c3 : {s : S3 // s = iter3 16 32 c2.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t3 : st 48 = c3.1 := st_next 16 32 c2.1 t2 c3.1 c3.2
set_option maxRecDepth 1000000 in
def c4 : {s : S3 // s = iter3 16 48 c3.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t4 : st 64 = c4.1 := st_next 16 48 c3.1 t3 c4.1 c4.2
set_option maxRecDepth 1000000 in
def c5 : {s : S3 // s = iter3 16 64 c4.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t5 : st 80 = c5.1 := st_next 16 64 c4.1 t4 c5.1 c5.2
set_option maxRecDepth 1000000 in
def c6 : {s : S3 // s = iter3 16 80 c5.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t6 : st 96 = c6.1 := st_next 16 80 c5.1 t5 c6.1 c6.2
set_option maxRecDepth 1000000 in
def c7 : {s : S3 // s = iter3 16 96 c6.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t7 : st 112 = c7.1 := st_next 16 96 c6.1 t6 c7.1 c7.2
set_option maxRecDepth 1000000 in
def c8 : {s : S3 // s = iter3 16 112 c7.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t8 : st 128 = c8.1 := st_next 16 112 c7.1 t7 c8.1 c8.2
set_option maxRecDepth 1000000 in
def c9 : {s : S3 // s = iter3 16 128 c8.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t9 : st 144 = c9.1 := st_next 16 128 c8.1 t8 c9.1 c9.2
set_option maxRecDepth 1000000 in
def c10 : {s : S3 // s = iter3 16 144 c9.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t10 : st 160 = c10.1 := st_next 16 144 c9.1 t9 c10.1 c10.2
set_option maxRecDepth 1000000 in
def c11 : {s : S3 // s = iter3 16 160 c10.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t11 : st 176 = c11.1 := st_next 16 160 c10.1 t10 c11.1 c11.2
set_option maxRecDepth 1000000 in
def c12 : {s : S3 // s = iter3 16 176 c11.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t12 : st 192 = c12.1 := st_next 16 176 c11.1 t11 c12.1 c12.2
set_option maxRecDepth 1000000 in
def c13 : {s : S3 // s = iter3 16 192 c12.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t13 : st 208 = c13.1 := st_next 16 192 c12.1 t12 c13.1 c13.2
set_option maxRecDepth 1000000 in
def c14 : {s : S3 // s = iter3 16 208 c13.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t14 : st 224 = c14.1 := st_next 16 208 c13.1 t13 c14.1 c14.2
set_option maxRecDepth 1000000 in
def c15 : {s : S3 // s = iter3 16 224 c14.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t15 : st 240 = c15.1 := st_next 16 224 c14.1 t14 c15.1 c15.2
set_option maxRecDepth 1000000 in
def c16 : {s : S3 // s = iter3 16 240 c15.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t16 : st 256 = c16.1 := st_next 16 240 c15.1 t15 c16.1 c16.2
set_option maxRecDepth 1000000 in
def c17 : {s : S3 // s = iter3 16 256 c16.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t17 : st 272 = c17.1 := st_next 16 256 c16.1 t16 c17.1 c17.2
set_option maxRecDepth 1000000 in
def c18 : {s : S3 // s = iter3 16 272 c17.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t18 : st 288 = c18.1 := st_next 16 272 c17.1 t17 c18.1 c18.2
set_option maxRecDepth 1000000 in
def c19 : {s : S3 // s = iter3 16 288 c18.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t19 : st 304 = c19.1 := st_next 16 288 c18.1 t18 c19.1 c19.2
set_option maxRecDepth 1000000 in
def c20 : {s : S3 // s = iter3 16 304 c19.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t20 : st 320 = c20.1 := st_next 16 304 c19.1 t19 c20.1 c20.2
set_option maxRecDepth 1000000 in
def c21 : {s : S3 // s = iter3 16 320 c20.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t21 : st 336 = c21.1 := st_next 16 320 c20.1 t20 c21.1 c21.2
set_option maxRecDepth 1000000 in
def c22 : {s : S3 // s = iter3 16 336 c21.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t22 : st 352 = c22.1 := st_next 16 336 c21.1 t21 c22.1 c22.2
set_option maxRecDepth 1000000 in
def c23 : {s : S3 // s = iter3 16 352 c22.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t23 : st 368 = c23.1 := st_next 16 352 c22.1 t22 c23.1 c23.2
set_option maxRecDepth 1000000 in
def c24 : {s : S3 // s = iter3 16 368 c23.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t24 : st 384 = c24.1 := st_next 16 368 c23.1 t23 c24.1 c24.2
set_option maxRecDepth 1000000 in
def c25 : {s : S3 // s = iter3 16 384 c24.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t25 : st 400 = c25.1 := st_next 16 384 c24.1 t24 c25.1 c25.2
set_option maxRecDepth 1000000 in
def c26 : {s : S3 // s = iter3 16 400 c25.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t26 : st 416 = c26.1 := st_next 16 400 c25.1 t25 c26.1 c26.2
set_option maxRecDepth 1000000 in
def c27 : {s : S3 // s = iter3 16 416 c26.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t27 : st 432 = c27.1 := st_next 16 416 c26.1 t26 c27.1 c27.2
set_option maxRecDepth 1000000 in
def c28 : {s : S3 // s = iter3 16 432 c27.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t28 : st 448 = c28.1 := st_next 16 432 c27.1 t27 c28.1 c28.2
set_option maxRecDepth 1000000 in
def c29 : {s : S3 // s = iter3 16 448 c28.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t29 : st 464 = c29.1 := st_next 16 448 c28.1 t28 c29.1 c29.2
set_option maxRecDepth 1000000 in
def c30 : {s : S3 // s = iter3 16 464 c29.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t30 : st 480 = c30.1 := st_next 16 464 c29.1 t29 c30.1 c30.2
set_option maxRecDepth 1000000 in
def c31 : {s : S3 // s = iter3 16 480 c30.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t31 : st 496 = c31.1 := st_next 16 480 c30.1 t30 c31.1 c31.2
set_option maxRecDepth 1000000 in
def c32 : {s : S3 // s = iter3 16 496 c31.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t32 : st 512 = c32.1 := st_next 16 496 c31.1 t31 c32.1 c32.2
set_option maxRecDepth 1000000 in
def c33 : {s : S3 // s = iter3 16 512 c32.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t33 : st 528 = c33.1 := st_next 16 512 c32.1 t32 c33.1 c33.2
set_option maxRecDepth 1000000 in
def c34 : {s : S3 // s = iter3 16 528 c33.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t34 : st 544 = c34.1 := st_next 16 528 c33.1 t33 c34.1 c34.2
set_option maxRecDepth 1000000 in
def c35 : {s : S3 // s = iter3 16 544 c34.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t35 : st 560 = c35.1 := st_next 16 544 c34.1 t34 c35.1 c35.2
set_option maxRecDepth 1000000 in
def c36 : {s : S3 // s = iter3 16 560 c35.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t36 : st 576 = c36.1 := st_next 16 560 c35.1 t35 c36.1 c36.2
set_option maxRecDepth 1000000 in
def c37 : {s : S3 // s = iter3 16 576 c36.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t37 : st 592 = c37.1 := st_next 16 576 c36.1 t36 c37.1 c37.2
set_option maxRecDepth 1000000 in
def c38 : {s : S3 // s = iter3 16 592 c37.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t38 : st 608 = c38.1 := st_next 16 592 c37.1 t37 c38.1 c38.2
set_option maxRecDepth 1000000 in
def c39 : {s : S3 // s = iter3 16 608 c38.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t39 : st 624 = c39.1 := st_next 16 608 c38.1 t38 c39.1 c39.2
set_option maxRecDepth 1000000 in
def c40 : {s : S3 // s = iter3 16 624 c39.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t40 : st 640 = c40.1 := st_next 16 624 c39.1 t39 c40.1 c40.2
set_option maxRecDepth 1000000 in
def c41 : {s : S3 // s = iter3 16 640 c40.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t41 : st 656 = c41.1 := st_next 16 640 c40.1 t40 c41.1 c41.2
set_option maxRecDepth 1000000 in
def c42 : {s : S3 // s = iter3 16 656 c41.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t42 : st 672 = c42.1 := st_next 16 656 c41.1 t41 c42.1 c42.2
set_option maxRecDepth 1000000 in
def c43 : {s : S3 // s = iter3 16 672 c42.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t43 : st 688 = c43.1 := st_next 16 672 c42.1 t42 c43.1 c43.2
set_option maxRecDepth 1000000 in
def c44 : {s : S3 // s = iter3 16 688 c43.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t44 : st 704 = c44.1 := st_next 16 688 c43.1 t43 c44.1 c44.2
set_option maxRecDepth 1000000 in
def c45 : {s : S3 // s = iter3 16 704 c44.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t45 : st 720 = c45.1 := st_next 16 704 c44.1 t44 c45.1 c45.2
set_option maxRecDepth 1000000 in
def c46 : {s : S3 // s = iter3 16 720 c45.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t46 : st 736 = c46.1 := st_next 16 720 c45.1 t45 c46.1 c46.2
set_option maxRecDepth 1000000 in
def c47 : {s : S3 // s = iter3 16 736 c46.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t47 : st 752 = c47.1 := st_next 16 736 c46.1 t46 c47.1 c47.2
set_option maxRecDepth 1000000 in
def c48 : {s : S3 // s = iter3 16 752 c47.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t48 : st 768 = c48.1 := st_next 16 752 c47.1 t47 c48.1 c48.2
set_option maxRecDepth 1000000 in
def c49 : {s : S3 // s = iter3 16 768 c48.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t49 : st 784 = c49.1 := st_next 16 768 c48.1 t48 c49.1 c49.2
set_option maxRecDepth 1000000 in
def c50 : {s : S3 // s = iter3 16 784 c49.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t50 : st 800 = c50.1 := st_next 16 784 c49.1 t49 c50.1 c50.2
set_option maxRecDepth 1000000 in
def c51 : {s : S3 // s = iter3 16 800 c50.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t51 : st 816 = c51.1 := st_next 16 800 c50.1 t50 c51.1 c51.2
set_option maxRecDepth 1000000 in
def c52 : {s : S3 // s = iter3 16 816 c51.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t52 : st 832 = c52.1 := st_next 16 816 c51.1 t51 c52.1 c52.2
set_option maxRecDepth 1000000 in
def c53 : {s : S3 // s = iter3 16 832 c52.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t53 : st 848 = c53.1 := st_next 16 832 c52.1 t52 c53.1 c53.2
set_option maxRecDepth 1000000 in
def c54 : {s : S3 // s = iter3 16 848 c53.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t54 : st 864 = c54.1 := st_next 16 848 c53.1 t53 c54.1 c54.2
set_option maxRecDepth 1000000 in
def c55 : {s : S3 // s = iter3 16 864 c54.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t55 : st 880 = c55.1 := st_next 16 864 c54.1 t54 c55.1 c55.2
set_option maxRecDepth 1000000 in
def c56 : {s : S3 // s = iter3 16 880 c55.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t56 : st 896 = c56.1 := st_next 16 880 c55.1 t55 c56.1 c56.2
set_option maxRecDepth 1000000 in
def c57 : {s : S3 // s = iter3 16 896 c56.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t57 : st 912 = c57.1 := st_next 16 896 c56.1 t56 c57.1 c57.2
set_option maxRecDepth 1000000 in
def c58 : {s : S3 // s = iter3 16 912 c57.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t58 : st 928 = c58.1 := st_next 16 912 c57.1 t57 c58.1 c58.2
set_option maxRecDepth 1000000 in
def c59 : {s : S3 // s = iter3 16 928 c58.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t59 : st 944 = c59.1 := st_next 16 928 c58.1 t58 c59.1 c59.2
set_option maxRecDepth 1000000 in
def c60 : {s : S3 // s = iter3 16 944 c59.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t60 : st 960 = c60.1 := st_next 16 944 c59.1 t59 c60.1 c60.2
set_option maxRecDepth 1000000 in
def c61 : {s : S3 // s = iter3 16 960 c60.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t61 : st 976 = c61.1 := st_next 16 960 c60.1 t60 c61.1 c61.2
set_option maxRecDepth 1000000 in
def c62 : {s : S3 // s = iter3 16 976 c61.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t62 : st 992 = c62.1 := st_next 16 976 c61.1 t61 c62.1 c62.2
set_option maxRecDepth 1000000 in
def c63 : {s : S3 // s = iter3 16 992 c62.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t63 : st 1008 = c63.1 := st_next 16 992 c62.1 t62 c63.1 c63.2
set_option maxRecDepth 1000000 in
def c64 : {s : S3 // s = iter3 16 1008 c63.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t64 : st 1024 = c64.1 := st_next 16 1008 c63.1 t63 c64.1 c64.2
set_option maxRecDepth 1000000 in
def c65 : {s : S3 // s = iter3 16 1024 c64.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t65 : st 1040 = c65.1 := st_next 16 1024 c64.1 t64 c65.1 c65.2
set_option maxRecDepth 1000000 in
def c66 : {s : S3 // s = iter3 16 1040 c65.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t66 : st 1056 = c66.1 := st_next 16 1040 c65.1 t65 c66.1 c66.2
set_option maxRecDepth 1000000 in
def c67 : {s : S3 // s = iter3 16 1056 c66.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t67 : st 1072 = c67.1 := st_next 16 1056 c66.1 t66 c67.1 c67.2
set_option maxRecDepth 1000000 in
def c68 : {s : S3 // s = iter3 16 1072 c67.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t68 : st 1088 = c68.1 := st_next 16 1072 c67.1 t67 c68.1 c68.2
set_option maxRecDepth 1000000 in
def c69 : {s : S3 // s = iter3 16 1088 c68.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t69 : st 1104 = c69.1 := st_next 16 1088 c68.1 t68 c69.1 c69.2
set_option maxRecDepth 1000000 in
def c70 : {s : S3 // s = iter3 16 1104 c69.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t70 : st 1120 = c70.1 := st_next 16 1104 c69.1 t69 c70.1 c70.2
set_option maxRecDepth 1000000 in
def c71 : {s : S3 // s = iter3 16 1120 c70.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t71 : st 1136 = c71.1 := st_next 16 1120 c70.1 t70 c71.1 c71.2
set_option maxRecDepth 1000000 in
def c72 : {s : S3 // s = iter3 16 1136 c71.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t72 : st 1152 = c72.1 := st_next 16 1136 c71.1 t71 c72.1 c72.2
set_option maxRecDepth 1000000 in
def c73 : {s : S3 // s = iter3 16 1152 c72.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t73 : st 1168 = c73.1 := st_next 16 1152 c72.1 t72 c73.1 c73.2
set_option maxRecDepth 1000000 in
def c74 : {s : S3 // s = iter3 16 1168 c73.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t74 : st 1184 = c74.1 := st_next 16 1168 c73.1 t73 c74.1 c74.2
set_option maxRecDepth 1000000 in
def c75 : {s : S3 // s = iter3 16 1184 c74.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t75 : st 1200 = c75.1 := st_next 16 1184 c74.1 t74 c75.1 c75.2
set_option maxRecDepth 1000000 in
def c76 : {s : S3 // s = iter3 16 1200 c75.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t76 : st 1216 = c76.1 := st_next 16 1200 c75.1 t75 c76.1 c76.2
set_option maxRecDepth 1000000 in
def c77 : {s : S3 // s = iter3 16 1216 c76.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t77 : st 1232 = c77.1 := st_next 16 1216 c76.1 t76 c77.1 c77.2
set_option maxRecDepth 1000000 in
def c78 : {s : S3 // s = iter3 16 1232 c77.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t78 : st 1248 = c78.1 := st_next 16 1232 c77.1 t77 c78.1 c78.2
set_option maxRecDepth 1000000 in
def c79 : {s : S3 // s = iter3 16 1248 c78.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t79 : st 1264 = c79.1 := st_next 16 1248 c78.1 t78 c79.1 c79.2
set_option maxRecDepth 1000000 in
def c80 : {s : S3 // s = iter3 16 1264 c79.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t80 : st 1280 = c80.1 := st_next 16 1264 c79.1 t79 c80.1 c80.2
set_option maxRecDepth 1000000 in
def c81 : {s : S3 // s = iter3 16 1280 c80.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t81 : st 1296 = c81.1 := st_next 16 1280 c80.1 t80 c81.1 c81.2
set_option maxRecDepth 1000000 in
def c82 : {s : S3 // s = iter3 16 1296 c81.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t82 : st 1312 = c82.1 := st_next 16 1296 c81.1 t81 c82.1 c82.2
set_option maxRecDepth 1000000 in
def c83 : {s : S3 // s = iter3 16 1312 c82.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t83 : st 1328 = c83.1 := st_next 16 1312 c82.1 t82 c83.1 c83.2
set_option maxRecDepth 1000000 in
def c84 : {s : S3 // s = iter3 16 1328 c83.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t84 : st 1344 = c84.1 := st_next 16 1328 c83.1 t83 c84.1 c84.2
set_option maxRecDepth 1000000 in
def c85 : {s : S3 // s = iter3 16 1344 c84.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t85 : st 1360 = c85.1 := st_next 16 1344 c84.1 t84 c85.1 c85.2
set_option maxRecDepth 1000000 in
def c86 : {s : S3 // s = iter3 16 1360 c85.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t86 : st 1376 = c86.1 := st_next 16 1360 c85.1 t85 c86.1 c86.2
set_option maxRecDepth 1000000 in
def c87 : {s : S3 // s = iter3 16 1376 c86.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t87 : st 1392 = c87.1 := st_next 16 1376 c86.1 t86 c87.1 c87.2
set_option maxRecDepth 1000000 in
def c88 : {s : S3 // s = iter3 16 1392 c87.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t88 : st 1408 = c88.1 := st_next 16 1392 c87.1 t87 c88.1 c88.2
set_option maxRecDepth 1000000 in
def c89 : {s : S3 // s = iter3 16 1408 c88.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t89 : st 1424 = c89.1 := st_next 16 1408 c88.1 t88 c89.1 c89.2
set_option maxRecDepth 1000000 in
def c90 : {s : S3 // s = iter3 16 1424 c89.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t90 : st 1440 = c90.1 := st_next 16 1424 c89.1 t89 c90.1 c90.2
set_option maxRecDepth 1000000 in
def c91 : {s : S3 // s = iter3 16 1440 c90.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t91 : st 1456 = c91.1 := st_next 16 1440 c90.1 t90 c91.1 c91.2
set_option maxRecDepth 1000000 in
def c92 : {s : S3 // s = iter3 16 1456 c91.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t92 : st 1472 = c92.1 := st_next 16 1456 c91.1 t91 c92.1 c92.2
set_option maxRecDepth 1000000 in
def c93 : {s : S3 // s = iter3 16 1472 c92.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t93 : st 1488 = c93.1 := st_next 16 1472 c92.1 t92 c93.1 c93.2
set_option maxRecDepth 1000000 in
def c94 : {s : S3 // s = iter3 16 1488 c93.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t94 : st 1504 = c94.1 := st_next 16 1488 c93.1 t93 c94.1 c94.2
set_option maxRecDepth 1000000 in
def c95 : {s : S3 // s = iter3 16 1504 c94.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t95 : st 1520 = c95.1 := st_next 16 1504 c94.1 t94 c95.1 c95.2
set_option maxRecDepth 1000000 in
def c96 : {s : S3 // s = iter3 16 1520 c95.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t96 : st 1536 = c96.1 := st_next 16 1520 c95.1 t95 c96.1 c96.2
set_option maxRecDepth 1000000 in
def c97 : {s : S3 // s = iter3 16 1536 c96.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t97 : st 1552 = c97.1 := st_next 16 1536 c96.1 t96 c97.1 c97.2
set_option maxRecDepth 1000000 in
def c98 : {s : S3 // s = iter3 16 1552 c97.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t98 : st 1568 = c98.1 := st_next 16 1552 c97.1 t97 c98.1 c98.2
set_option maxRecDepth 1000000 in
def c99 : {s : S3 // s = iter3 16 1568 c98.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t99 : st 1584 = c99.1 := st_next 16 1568 c98.1 t98 c99.1 c99.2
set_option maxRecDepth 1000000 in
def c100 : {s : S3 // s = iter3 16 1584 c99.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t100 : st 1600 = c100.1 := st_next 16 1584 c99.1 t99 c100.1 c100.2
set_option maxRecDepth 1000000 in
def c101 : {s : S3 // s = iter3 16 1600 c100.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t101 : st 1616 = c101.1 := st_next 16 1600 c100.1 t100 c101.1 c101.2
set_option maxRecDepth 1000000 in
def c102 : {s : S3 // s = iter3 16 1616 c101.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t102 : st 1632 = c102.1 := st_next 16 1616 c101.1 t101 c102.1 c102.2
set_option maxRecDepth 1000000 in
def c103 : {s : S3 // s = iter3 16 1632 c102.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t103 : st 1648 = c103.1 := st_next 16 1632 c102.1 t102 c103.1 c103.2
set_option maxRecDepth 1000000 in
def c104 : {s : S3 // s = iter3 16 1648 c103.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t104 : st 1664 = c104.1 := st_next 16 1648 c103.1 t103 c104.1 c104.2
set_option maxRecDepth 1000000 in
def c105 : {s : S3 // s = iter3 16 1664 c104.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t105 : st 1680 = c105.1 := st_next 16 1664 c104.1 t104 c105.1 c105.2
set_option maxRecDepth 1000000 in
def c106 : {s : S3 // s = iter3 16 1680 c105.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t106 : st 1696 = c106.1 := st_next 16 1680 c105.1 t105 c106.1 c106.2
set_option maxRecDepth 1000000 in
def c107 : {s : S3 // s = iter3 16 1696 c106.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t107 : st 1712 = c107.1 := st_next 16 1696 c106.1 t106 c107.1 c107.2
set_option maxRecDepth 1000000 in
def c108 : {s : S3 // s = iter3 16 1712 c107.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t108 : st 1728 = c108.1 := st_next 16 1712 c107.1 t107 c108.1 c108.2
set_option maxRecDepth 1000000 in
def c109 : {s : S3 // s = iter3 16 1728 c108.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t109 : st 1744 = c109.1 := st_next 16 1728 c108.1 t108 c109.1 c109.2
set_option maxRecDepth 1000000 in
def c110 : {s : S3 // s = iter3 16 1744 c109.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t110 : st 1760 = c110.1 := st_next 16 1744 c109.1 t109 c110.1 c110.2
set_option maxRecDepth 1000000 in
def c111 : {s : S3 // s = iter3 16 1760 c110.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t111 : st 1776 = c111.1 := st_next 16 1760 c110.1 t110 c111.1 c111.2
set_option maxRecDepth 1000000 in
def c112 : {s : S3 // s = iter3 16 1776 c111.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t112 : st 1792 = c112.1 := st_next 16 1776 c111.1 t111 c112.1 c112.2
set_option maxRecDepth 1000000 in
def c113 : {s : S3 // s = iter3 16 1792 c112.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t113 : st 1808 = c113.1 := st_next 16 1792 c112.1 t112 c113.1 c113.2
set_option maxRecDepth 1000000 in
def c114 : {s : S3 // s = iter3 16 1808 c113.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t114 : st 1824 = c114.1 := st_next 16 1808 c113.1 t113 c114.1 c114.2
set_option maxRecDepth 1000000 in
def c115 : {s : S3 // s = iter3 16 1824 c114.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t115 : st 1840 = c115.1 := st_next 16 1824 c114.1 t114 c115.1 c115.2
set_option maxRecDepth 1000000 in
def c116 : {s : S3 // s = iter3 16 1840 c115.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t116 : st 1856 = c116.1 := st_next 16 1840 c115.1 t115 c116.1 c116.2
set_option maxRecDepth 1000000 in
def c117 : {s : S3 // s = iter3 16 1856 c116.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t117 : st 1872 = c117.1 := st_next 16 1856 c116.1 t116 c117.1 c117.2
set_option maxRecDepth 1000000 in
def c118 : {s : S3 // s = iter3 16 1872 c117.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t118 : st 1888 = c118.1 := st_next 16 1872 c117.1 t117 c118.1 c118.2
set_option maxRecDepth 1000000 in
def c119 : {s : S3 // s = iter3 16 1888 c118.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t119 : st 1904 = c119.1 := st_next 16 1888 c118.1 t118 c119.1 c119.2
set_option maxRecDepth 1000000 in
def c120 : {s : S3 // s = iter3 16 1904 c119.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t120 : st 1920 = c120.1 := st_next 16 1904 c119.1 t119 c120.1 c120.2
set_option maxRecDepth 1000000 in
def c121 : {s : S3 // s = iter3 16 1920 c120.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t121 : st 1936 = c121.1 := st_next 16 1920 c120.1 t120 c121.1 c121.2
set_option maxRecDepth 1000000 in
def c122 : {s : S3 // s = iter3 16 1936 c121.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t122 : st 1952 = c122.1 := st_next 16 1936 c121.1 t121 c122.1 c122.2
set_option maxRecDepth 1000000 in
def c123 : {s : S3 // s = iter3 16 1952 c122.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t123 : st 1968 = c123.1 := st_next 16 1952 c122.1 t122 c123.1 c123.2
set_option maxRecDepth 1000000 in
def c124 : {s : S3 // s = iter3 16 1968 c123.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t124 : st 1984 = c124.1 := st_next 16 1968 c123.1 t123 c124.1 c124.2
set_option maxRecDepth 1000000 in
def c125 : {s : S3 // s = iter3 16 1984 c124.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t125 : st 2000 = c125.1 := st_next 16 1984 c124.1 t124 c125.1 c125.2
set_option maxRecDepth 1000000 in
def c126 : {s : S3 // s = iter3 16 2000 c125.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t126 : st 2016 = c126.1 := st_next 16 2000 c125.1 t125 c126.1 c126.2
set_option maxRecDepth 1000000 in
def c127 : {s : S3 // s = iter3 16 2016 c126.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t127 : st 2032 = c127.1 := st_next 16 2016 c126.1 t126 c127.1 c127.2
set_option maxRecDepth 1000000 in
def c128 : {s : S3 // s = iter3 16 2032 c127.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t128 : st 2048 = c128.1 := st_next 16 2032 c127.1 t127 c128.1 c128.2
set_option maxRecDepth 1000000 in
def c129 : {s : S3 // s = iter3 16 2048 c128.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t129 : st 2064 = c129.1 := st_next 16 2048 c128.1 t128 c129.1 c129.2
set_option maxRecDepth 1000000 in
def c130 : {s : S3 // s = iter3 16 2064 c129.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t130 : st 2080 = c130.1 := st_next 16 2064 c129.1 t129 c130.1 c130.2
set_option maxRecDepth 1000000 in
def c131 : {s : S3 // s = iter3 16 2080 c130.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t131 : st 2096 = c131.1 := st_next 16 2080 c130.1 t130 c131.1 c131.2
set_option maxRecDepth 1000000 in
def c132 : {s : S3 // s = iter3 16 2096 c131.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t132 : st 2112 = c132.1 := st_next 16 2096 c131.1 t131 c132.1 c132.2
set_option maxRecDepth 1000000 in
def c133 : {s : S3 // s = iter3 16 2112 c132.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t133 : st 2128 = c133.1 := st_next 16 2112 c132.1 t132 c133.1 c133.2
set_option maxRecDepth 1000000 in
def c134 : {s : S3 // s = iter3 16 2128 c133.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t134 : st 2144 = c134.1 := st_next 16 2128 c133.1 t133 c134.1 c134.2
set_option maxRecDepth 1000000 in
def c135 : {s : S3 // s = iter3 16 2144 c134.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t135 : st 2160 = c135.1 := st_next 16 2144 c134.1 t134 c135.1 c135.2
set_option maxRecDepth 1000000 in
def c136 : {s : S3 // s = iter3 16 2160 c135.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t136 : st 2176 = c136.1 := st_next 16 2160 c135.1 t135 c136.1 c136.2
set_option maxRecDepth 1000000 in
def c137 : {s : S3 // s = iter3 16 2176 c136.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t137 : st 2192 = c137.1 := st_next 16 2176 c136.1 t136 c137.1 c137.2
set_option maxRecDepth 1000000 in
def c138 : {s : S3 // s = iter3 16 2192 c137.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t138 : st 2208 = c138.1 := st_next 16 2192 c137.1 t137 c138.1 c138.2
set_option maxRecDepth 1000000 in
def c139 : {s : S3 // s = iter3 16 2208 c138.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t139 : st 2224 = c139.1 := st_next 16 2208 c138.1 t138 c139.1 c139.2
set_option maxRecDepth 1000000 in
def c140 : {s : S3 // s = iter3 16 2224 c139.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t140 : st 2240 = c140.1 := st_next 16 2224 c139.1 t139 c140.1 c140.2
set_option maxRecDepth 1000000 in
def c141 : {s : S3 // s = iter3 16 2240 c140.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t141 : st 2256 = c141.1 := st_next 16 2240 c140.1 t140 c141.1 c141.2
set_option maxRecDepth 1000000 in
def c142 : {s : S3 // s = iter3 16 2256 c141.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t142 : st 2272 = c142.1 := st_next 16 2256 c141.1 t141 c142.1 c142.2
set_option maxRecDepth 1000000 in
def c143 : {s : S3 // s = iter3 16 2272 c142.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t143 : st 2288 = c143.1 := st_next 16 2272 c142.1 t142 c143.1 c143.2
set_option maxRecDepth 1000000 in
def c144 : {s : S3 // s = iter3 16 2288 c143.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t144 : st 2304 = c144.1 := st_next 16 2288 c143.1 t143 c144.1 c144.2
set_option maxRecDepth 1000000 in
def c145 : {s : S3 // s = iter3 16 2304 c144.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t145 : st 2320 = c145.1 := st_next 16 2304 c144.1 t144 c145.1 c145.2
set_option maxRecDepth 1000000 in
def c146 : {s : S3 // s = iter3 16 2320 c145.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t146 : st 2336 = c146.1 := st_next 16 2320 c145.1 t145 c146.1 c146.2
set_option maxRecDepth 1000000 in
def c147 : {s : S3 // s = iter3 16 2336 c146.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t147 : st 2352 = c147.1 := st_next 16 2336 c146.1 t146 c147.1 c147.2
set_option maxRecDepth 1000000 in
def c148 : {s : S3 // s = iter3 16 2352 c147.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t148 : st 2368 = c148.1 := st_next 16 2352 c147.1 t147 c148.1 c148.2
set_option maxRecDepth 1000000 in
def c149 : {s : S3 // s = iter3 16 2368 c148.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t149 : st 2384 = c149.1 := st_next 16 2368 c148.1 t148 c149.1 c149.2
set_option maxRecDepth 1000000 in
def c150 : {s : S3 // s = iter3 16 2384 c149.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t150 : st 2400 = c150.1 := st_next 16 2384 c149.1 t149 c150.1 c150.2
set_option maxRecDepth 1000000 in
def c151 : {s : S3 // s = iter3 16 2400 c150.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t151 : st 2416 = c151.1 := st_next 16 2400 c150.1 t150 c151.1 c151.2
set_option maxRecDepth 1000000 in
def c152 : {s : S3 // s = iter3 16 2416 c151.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t152 : st 2432 = c152.1 := st_next 16 2416 c151.1 t151 c152.1 c152.2
set_option maxRecDepth 1000000 in
def c153 : {s : S3 // s = iter3 16 2432 c152.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t153 : st 2448 = c153.1 := st_next 16 2432 c152.1 t152 c153.1 c153.2
set_option maxRecDepth 1000000 in
def c154 : {s : S3 // s = iter3 16 2448 c153.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t154 : st 2464 = c154.1 := st_next 16 2448 c153.1 t153 c154.1 c154.2
set_option maxRecDepth 1000000 in
def c155 : {s : S3 // s = iter3 16 2464 c154.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t155 : st 2480 = c155.1 := st_next 16 2464 c154.1 t154 c155.1 c155.2
set_option maxRecDepth 1000000 in
def c156 : {s : S3 // s = iter3 16 2480 c155.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t156 : st 2496 = c156.1 := st_next 16 2480 c155.1 t155 c156.1 c156.2
set_option maxRecDepth 1000000 in
def c157 : {s : S3 // s = iter3 16 2496 c156.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t157 : st 2512 = c157.1 := st_next 16 2496 c156.1 t156 c157.1 c157.2
set_option maxRecDepth 1000000 in
def c158 : {s : S3 // s = iter3 16 2512 c157.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t158 : st 2528 = c158.1 := st_next 16 2512 c157.1 t157 c158.1 c158.2
set_option maxRecDepth 1000000 in
def c159 : {s : S3 // s = iter3 16 2528 c158.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t159 : st 2544 = c159.1 := st_next 16 2528 c158.1 t158 c159.1 c159.2
set_option maxRecDepth 1000000 in
def c160 : {s : S3 // s = iter3 16 2544 c159.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t160 : st 2560 = c160.1 := st_next 16 2544 c159.1 t159 c160.1 c160.2
set_option maxRecDepth 1000000 in
def c161 : {s : S3 // s = iter3 16 2560 c160.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t161 : st 2576 = c161.1 := st_next 16 2560 c160.1 t160 c161.1 c161.2
set_option maxRecDepth 1000000 in
def c162 : {s : S3 // s = iter3 16 2576 c161.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t162 : st 2592 = c162.1 := st_next 16 2576 c161.1 t161 c162.1 c162.2
set_option maxRecDepth 1000000 in
def c163 : {s : S3 // s = iter3 16 2592 c162.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t163 : st 2608 = c163.1 := st_next 16 2592 c162.1 t162 c163.1 c163.2
set_option maxRecDepth 1000000 in
def c164 : {s : S3 // s = iter3 16 2608 c163.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t164 : st 2624 = c164.1 := st_next 16 2608 c163.1 t163 c164.1 c164.2
set_option maxRecDepth 1000000 in
def c165 : {s : S3 // s = iter3 16 2624 c164.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t165 : st 2640 = c165.1 := st_next 16 2624 c164.1 t164 c165.1 c165.2
set_option maxRecDepth 1000000 in
def c166 : {s : S3 // s = iter3 16 2640 c165.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t166 : st 2656 = c166.1 := st_next 16 2640 c165.1 t165 c166.1 c166.2
set_option maxRecDepth 1000000 in
def c167 : {s : S3 // s = iter3 16 2656 c166.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t167 : st 2672 = c167.1 := st_next 16 2656 c166.1 t166 c167.1 c167.2
set_option maxRecDepth 1000000 in
def c168 : {s : S3 // s = iter3 16 2672 c167.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t168 : st 2688 = c168.1 := st_next 16 2672 c167.1 t167 c168.1 c168.2
set_option maxRecDepth 1000000 in
def c169 : {s : S3 // s = iter3 16 2688 c168.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t169 : st 2704 = c169.1 := st_next 16 2688 c168.1 t168 c169.1 c169.2
set_option maxRecDepth 1000000 in
def c170 : {s : S3 // s = iter3 16 2704 c169.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t170 : st 2720 = c170.1 := st_next 16 2704 c169.1 t169 c170.1 c170.2
set_option maxRecDepth 1000000 in
def c171 : {s : S3 // s = iter3 16 2720 c170.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t171 : st 2736 = c171.1 := st_next 16 2720 c170.1 t170 c171.1 c171.2
set_option maxRecDepth 1000000 in
def c172 : {s : S3 // s = iter3 16 2736 c171.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t172 : st 2752 = c172.1 := st_next 16 2736 c171.1 t171 c172.1 c172.2
set_option maxRecDepth 1000000 in
def c173 : {s : S3 // s = iter3 16 2752 c172.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t173 : st 2768 = c173.1 := st_next 16 2752 c172.1 t172 c173.1 c173.2
set_option maxRecDepth 1000000 in
def c174 : {s : S3 // s = iter3 16 2768 c173.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t174 : st 2784 = c174.1 := st_next 16 2768 c173.1 t173 c174.1 c174.2
set_option maxRecDepth 1000000 in
def c175 : {s : S3 // s = iter3 16 2784 c174.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t175 : st 2800 = c175.1 := st_next 16 2784 c174.1 t174 c175.1 c175.2
set_option maxRecDepth 1000000 in
def c176 : {s : S3 // s = iter3 16 2800 c175.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t176 : st 2816 = c176.1 := st_next 16 2800 c175.1 t175 c176.1 c176.2
set_option maxRecDepth 1000000 in
def c177 : {s : S3 // s = iter3 16 2816 c176.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t177 : st 2832 = c177.1 := st_next 16 2816 c176.1 t176 c177.1 c177.2
set_option maxRecDepth 1000000 in
def c178 : {s : S3 // s = iter3 16 2832 c177.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t178 : st 2848 = c178.1 := st_next 16 2832 c177.1 t177 c178.1 c178.2
set_option maxRecDepth 1000000 in
def c179 : {s : S3 // s = iter3 16 2848 c178.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t179 : st 2864 = c179.1 := st_next 16 2848 c178.1 t178 c179.1 c179.2
set_option maxRecDepth 1000000 in
def c180 : {s : S3 // s = iter3 16 2864 c179.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t180 : st 2880 = c180.1 := st_next 16 2864 c179.1 t179 c180.1 c180.2
set_option maxRecDepth 1000000 in
def c181 : {s : S3 // s = iter3 16 2880 c180.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t181 : st 2896 = c181.1 := st_next 16 2880 c180.1 t180 c181.1 c181.2
set_option maxRecDepth 1000000 in
def c182 : {s : S3 // s = iter3 16 2896 c181.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t182 : st 2912 = c182.1 := st_next 16 2896 c181.1 t181 c182.1 c182.2
set_option maxRecDepth 1000000 in
def c183 : {s : S3 // s = iter3 16 2912 c182.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t183 : st 2928 = c183.1 := st_next 16 2912 c182.1 t182 c183.1 c183.2
set_option maxRecDepth 1000000 in
def c184 : {s : S3 // s = iter3 16 2928 c183.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t184 : st 2944 = c184.1 := st_next 16 2928 c183.1 t183 c184.1 c184.2
set_option maxRecDepth 1000000 in
def c185 : {s : S3 // s = iter3 16 2944 c184.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t185 : st 2960 = c185.1 := st_next 16 2944 c184.1 t184 c185.1 c185.2
set_option maxRecDepth 1000000 in
def c186 : {s : S3 // s = iter3 16 2960 c185.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t186 : st 2976 = c186.1 := st_next 16 2960 c185.1 t185 c186.1 c186.2
set_option maxRecDepth 1000000 in
def c187 : {s : S3 // s = iter3 16 2976 c186.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t187 : st 2992 = c187.1 := st_next 16 2976 c186.1 t186 c187.1 c187.2
set_option maxRecDepth 1000000 in
def c188 : {s : S3 // s = iter3 16 2992 c187.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t188 : st 3008 = c188.1 := st_next 16 2992 c187.1 t187 c188.1 c188.2
set_option maxRecDepth 1000000 in
def c189 : {s : S3 // s = iter3 16 3008 c188.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t189 : st 3024 = c189.1 := st_next 16 3008 c188.1 t188 c189.1 c189.2
set_option maxRecDepth 1000000 in
def c190 : {s : S3 // s = iter3 16 3024 c189.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t190 : st 3040 = c190.1 := st_next 16 3024 c189.1 t189 c190.1 c190.2
set_option maxRecDepth 1000000 in
def c191 : {s : S3 // s = iter3 16 3040 c190.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t191 : st 3056 = c191.1 := st_next 16 3040 c190.1 t190 c191.1 c191.2
set_option maxRecDepth 1000000 in
def c192 : {s : S3 // s = iter3 16 3056 c191.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t192 : st 3072 = c192.1 := st_next 16 3056 c191.1 t191 c192.1 c192.2
set_option maxRecDepth 1000000 in
def c193 : {s : S3 // s = iter3 16 3072 c192.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t193 : st 3088 = c193.1 := st_next 16 3072 c192.1 t192 c193.1 c193.2
set_option maxRecDepth 1000000 in
def c194 : {s : S3 // s = iter3 16 3088 c193.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t194 : st 3104 = c194.1 := st_next 16 3088 c193.1 t193 c194.1 c194.2
set_option maxRecDepth 1000000 in
def c195 : {s : S3 // s = iter3 16 3104 c194.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t195 : st 3120 = c195.1 := st_next 16 3104 c194.1 t194 c195.1 c195.2
set_option maxRecDepth 1000000 in
def c196 : {s : S3 // s = iter3 16 3120 c195.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t196 : st 3136 = c196.1 := st_next 16 3120 c195.1 t195 c196.1 c196.2
set_option maxRecDepth 1000000 in
def c197 : {s : S3 // s = iter3 16 3136 c196.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t197 : st 3152 = c197.1 := st_next 16 3136 c196.1 t196 c197.1 c197.2
set_option maxRecDepth 1000000 in
def c198 : {s : S3 // s = iter3 16 3152 c197.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t198 : st 3168 = c198.1 := st_next 16 3152 c197.1 t197 c198.1 c198.2
set_option maxRecDepth 1000000 in
def c199 : {s : S3 // s = iter3 16 3168 c198.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t199 : st 3184 = c199.1 := st_next 16 3168 c198.1 t198 c199.1 c199.2
set_option maxRecDepth 1000000 in
def c200 : {s : S3 // s = iter3 16 3184 c199.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t200 : st 3200 = c200.1 := st_next 16 3184 c199.1 t199 c200.1 c200.2
set_option maxRecDepth 1000000 in
def c201 : {s : S3 // s = iter3 16 3200 c200.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t201 : st 3216 = c201.1 := st_next 16 3200 c200.1 t200 c201.1 c201.2
set_option maxRecDepth 1000000 in
def c202 : {s : S3 // s = iter3 16 3216 c201.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t202 : st 3232 = c202.1 := st_next 16 3216 c201.1 t201 c202.1 c202.2
set_option maxRecDepth 1000000 in
def c203 : {s : S3 // s = iter3 16 3232 c202.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t203 : st 3248 = c203.1 := st_next 16 3232 c202.1 t202 c203.1 c203.2
set_option maxRecDepth 1000000 in
def c204 : {s : S3 // s = iter3 16 3248 c203.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t204 : st 3264 = c204.1 := st_next 16 3248 c203.1 t203 c204.1 c204.2
set_option maxRecDepth 1000000 in
def c205 : {s : S3 // s = iter3 16 3264 c204.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t205 : st 3280 = c205.1 := st_next 16 3264 c204.1 t204 c205.1 c205.2
set_option maxRecDepth 1000000 in
def c206 : {s : S3 // s = iter3 16 3280 c205.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t206 : st 3296 = c206.1 := st_next 16 3280 c205.1 t205 c206.1 c206.2
set_option maxRecDepth 1000000 in
def c207 : {s : S3 // s = iter3 16 3296 c206.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t207 : st 3312 = c207.1 := st_next 16 3296 c206.1 t206 c207.1 c207.2
set_option maxRecDepth 1000000 in
def c208 : {s : S3 // s = iter3 16 3312 c207.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t208 : st 3328 = c208.1 := st_next 16 3312 c207.1 t207 c208.1 c208.2
set_option maxRecDepth 1000000 in
def c209 : {s : S3 // s = iter3 16 3328 c208.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t209 : st 3344 = c209.1 := st_next 16 3328 c208.1 t208 c209.1 c209.2
set_option maxRecDepth 1000000 in
def c210 : {s : S3 // s = iter3 16 3344 c209.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t210 : st 3360 = c210.1 := st_next 16 3344 c209.1 t209 c210.1 c210.2
set_option maxRecDepth 1000000 in
def c211 : {s : S3 // s = iter3 16 3360 c210.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t211 : st 3376 = c211.1 := st_next 16 3360 c210.1 t210 c211.1 c211.2
set_option maxRecDepth 1000000 in
def c212 : {s : S3 // s = iter3 16 3376 c211.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t212 : st 3392 = c212.1 := st_next 16 3376 c211.1 t211 c212.1 c212.2
set_option maxRecDepth 1000000 in
def c213 : {s : S3 // s = iter3 16 3392 c212.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t213 : st 3408 = c213.1 := st_next 16 3392 c212.1 t212 c213.1 c213.2
set_option maxRecDepth 1000000 in
def c214 : {s : S3 // s = iter3 16 3408 c213.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t214 : st 3424 = c214.1 := st_next 16 3408 c213.1 t213 c214.1 c214.2
set_option maxRecDepth 1000000 in
def c215 : {s : S3 // s = iter3 16 3424 c214.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t215 : st 3440 = c215.1 := st_next 16 3424 c214.1 t214 c215.1 c215.2
set_option maxRecDepth 1000000 in
def c216 : {s : S3 // s = iter3 16 3440 c215.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t216 : st 3456 = c216.1 := st_next 16 3440 c215.1 t215 c216.1 c216.2
set_option maxRecDepth 1000000 in
def c217 : {s : S3 // s = iter3 16 3456 c216.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t217 : st 3472 = c217.1 := st_next 16 3456 c216.1 t216 c217.1 c217.2
set_option maxRecDepth 1000000 in
def c218 : {s : S3 // s = iter3 16 3472 c217.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t218 : st 3488 = c218.1 := st_next 16 3472 c217.1 t217 c218.1 c218.2
set_option maxRecDepth 1000000 in
def c219 : {s : S3 // s = iter3 16 3488 c218.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t219 : st 3504 = c219.1 := st_next 16 3488 c218.1 t218 c219.1 c219.2
set_option maxRecDepth 1000000 in
def c220 : {s : S3 // s = iter3 16 3504 c219.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t220 : st 3520 = c220.1 := st_next 16 3504 c219.1 t219 c220.1 c220.2
set_option maxRecDepth 1000000 in
def c221 : {s : S3 // s = iter3 16 3520 c220.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t221 : st 3536 = c221.1 := st_next 16 3520 c220.1 t220 c221.1 c221.2
set_option maxRecDepth 1000000 in
def c222 : {s : S3 // s = iter3 16 3536 c221.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t222 : st 3552 = c222.1 := st_next 16 3536 c221.1 t221 c222.1 c222.2
set_option maxRecDepth 1000000 in
def c223 : {s : S3 // s = iter3 16 3552 c222.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t223 : st 3568 = c223.1 := st_next 16 3552 c222.1 t222 c223.1 c223.2
set_option maxRecDepth 1000000 in
def c224 : {s : S3 // s = iter3 16 3568 c223.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t224 : st 3584 = c224.1 := st_next 16 3568 c223.1 t223 c224.1 c224.2
set_option maxRecDepth 1000000 in
def c225 : {s : S3 // s = iter3 16 3584 c224.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t225 : st 3600 = c225.1 := st_next 16 3584 c224.1 t224 c225.1 c225.2
set_option maxRecDepth 1000000 in
def c226 : {s : S3 // s = iter3 16 3600 c225.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t226 : st 3616 = c226.1 := st_next 16 3600 c225.1 t225 c226.1 c226.2
set_option maxRecDepth 1000000 in
def c227 : {s : S3 // s = iter3 16 3616 c226.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t227 : st 3632 = c227.1 := st_next 16 3616 c226.1 t226 c227.1 c227.2
set_option maxRecDepth 1000000 in
def c228 : {s : S3 // s = iter3 16 3632 c227.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t228 : st 3648 = c228.1 := st_next 16 3632 c227.1 t227 c228.1 c228.2
set_option maxRecDepth 1000000 in
def c229 : {s : S3 // s = iter3 16 3648 c228.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t229 : st 3664 = c229.1 := st_next 16 3648 c228.1 t228 c229.1 c229.2
set_option maxRecDepth 1000000 in
def c230 : {s : S3 // s = iter3 16 3664 c229.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t230 : st 3680 = c230.1 := st_next 16 3664 c229.1 t229 c230.1 c230.2
set_option maxRecDepth 1000000 in
def c231 : {s : S3 // s = iter3 16 3680 c230.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t231 : st 3696 = c231.1 := st_next 16 3680 c230.1 t230 c231.1 c231.2
set_option maxRecDepth 1000000 in
def c232 : {s : S3 // s = iter3 16 3696 c231.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t232 : st 3712 = c232.1 := st_next 16 3696 c231.1 t231 c232.1 c232.2
set_option maxRecDepth 1000000 in
def c233 : {s : S3 // s = iter3 16 3712 c232.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t233 : st 3728 = c233.1 := st_next 16 3712 c232.1 t232 c233.1 c233.2
set_option maxRecDepth 1000000 in
def c234 : {s : S3 // s = iter3 16 3728 c233.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t234 : st 3744 = c234.1 := st_next 16 3728 c233.1 t233 c234.1 c234.2
set_option maxRecDepth 1000000 in
def c235 : {s : S3 // s = iter3 16 3744 c234.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t235 : st 3760 = c235.1 := st_next 16 3744 c234.1 t234 c235.1 c235.2
set_option maxRecDepth 1000000 in
def c236 : {s : S3 // s = iter3 16 3760 c235.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t236 : st 3776 = c236.1 := st_next 16 3760 c235.1 t235 c236.1 c236.2
set_option maxRecDepth 1000000 in
def c237 : {s : S3 // s = iter3 16 3776 c236.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t237 : st 3792 = c237.1 := st_next 16 3776 c236.1 t236 c237.1 c237.2
set_option maxRecDepth 1000000 in
def c238 : {s : S3 // s = iter3 16 3792 c237.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t238 : st 3808 = c238.1 := st_next 16 3792 c237.1 t237 c238.1 c238.2
set_option maxRecDepth 1000000 in
def c239 : {s : S3 // s = iter3 16 3808 c238.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t239 : st 3824 = c239.1 := st_next 16 3808 c238.1 t238 c239.1 c239.2
set_option maxRecDepth 1000000 in
def c240 : {s : S3 // s = iter3 16 3824 c239.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t240 : st 3840 = c240.1 := st_next 16 3824 c239.1 t239 c240.1 c240.2
set_option maxRecDepth 1000000 in
def c241 : {s : S3 // s = iter3 16 3840 c240.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t241 : st 3856 = c241.1 := st_next 16 3840 c240.1 t240 c241.1 c241.2
set_option maxRecDepth 1000000 in
def c242 : {s : S3 // s = iter3 16 3856 c241.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t242 : st 3872 = c242.1 := st_next 16 3856 c241.1 t241 c242.1 c242.2
set_option maxRecDepth 1000000 in
def c243 : {s : S3 // s = iter3 16 3872 c242.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t243 : st 3888 = c243.1 := st_next 16 3872 c242.1 t242 c243.1 c243.2
set_option maxRecDepth 1000000 in
def c244 : {s : S3 // s = iter3 16 3888 c243.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t244 : st 3904 = c244.1 := st_next 16 3888 c243.1 t243 c244.1 c244.2
set_option maxRecDepth 1000000 in
def c245 : {s : S3 // s = iter3 16 3904 c244.1} := ⟨_, by
  conv =>
    rhs
    whnf
    congr
    · whnf
    · whnf
    · whnf⟩
lemma t245 : st 3920 = c245.1 := st_next 16 3904 c244.1 t244 c245.1 c245.2
/-- The three kernel-checked relations for one checkpoint interval. -/
structure CheckedWindow (A B C : Prop) : Type where
  first : A
  second : B
  third : C

set_option maxRecDepth 1000000 in
def checkedWindow0 : CheckedWindow (chA 16 0 ini c9.1) (chB 16 0 ini c3.1) (chC 16 0 ini c6.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow1 : CheckedWindow (chA 16 16 c1.1 c10.1) (chB 16 16 c1.1 c4.1) (chC 16 16 c1.1 c7.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow2 : CheckedWindow (chA 16 32 c2.1 c11.1) (chB 16 32 c2.1 c5.1) (chC 16 32 c2.1 c8.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow3 : CheckedWindow (chA 16 48 c3.1 c12.1) (chB 16 48 c3.1 c6.1) (chC 16 48 c3.1 c9.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow4 : CheckedWindow (chA 16 64 c4.1 c13.1) (chB 16 64 c4.1 c7.1) (chC 16 64 c4.1 c10.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow5 : CheckedWindow (chA 16 80 c5.1 c14.1) (chB 16 80 c5.1 c8.1) (chC 16 80 c5.1 c11.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow6 : CheckedWindow (chA 16 96 c6.1 c15.1) (chB 16 96 c6.1 c9.1) (chC 16 96 c6.1 c12.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow7 : CheckedWindow (chA 16 112 c7.1 c16.1) (chB 16 112 c7.1 c10.1) (chC 16 112 c7.1 c13.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow8 : CheckedWindow (chA 16 128 c8.1 c17.1) (chB 16 128 c8.1 c11.1) (chC 16 128 c8.1 c14.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow9 : CheckedWindow (chA 16 144 c9.1 c18.1) (chB 16 144 c9.1 c12.1) (chC 16 144 c9.1 c15.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow10 : CheckedWindow (chA 16 160 c10.1 c19.1) (chB 16 160 c10.1 c13.1) (chC 16 160 c10.1 c16.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow11 : CheckedWindow (chA 16 176 c11.1 c20.1) (chB 16 176 c11.1 c14.1) (chC 16 176 c11.1 c17.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow12 : CheckedWindow (chA 16 192 c12.1 c21.1) (chB 16 192 c12.1 c15.1) (chC 16 192 c12.1 c18.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow13 : CheckedWindow (chA 16 208 c13.1 c22.1) (chB 16 208 c13.1 c16.1) (chC 16 208 c13.1 c19.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow14 : CheckedWindow (chA 16 224 c14.1 c23.1) (chB 16 224 c14.1 c17.1) (chC 16 224 c14.1 c20.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow15 : CheckedWindow (chA 16 240 c15.1 c24.1) (chB 16 240 c15.1 c18.1) (chC 16 240 c15.1 c21.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow16 : CheckedWindow (chA 16 256 c16.1 c25.1) (chB 16 256 c16.1 c19.1) (chC 16 256 c16.1 c22.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow17 : CheckedWindow (chA 16 272 c17.1 c26.1) (chB 16 272 c17.1 c20.1) (chC 16 272 c17.1 c23.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow18 : CheckedWindow (chA 16 288 c18.1 c27.1) (chB 16 288 c18.1 c21.1) (chC 16 288 c18.1 c24.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow19 : CheckedWindow (chA 16 304 c19.1 c28.1) (chB 16 304 c19.1 c22.1) (chC 16 304 c19.1 c25.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow20 : CheckedWindow (chA 16 320 c20.1 c29.1) (chB 16 320 c20.1 c23.1) (chC 16 320 c20.1 c26.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow21 : CheckedWindow (chA 16 336 c21.1 c30.1) (chB 16 336 c21.1 c24.1) (chC 16 336 c21.1 c27.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow22 : CheckedWindow (chA 16 352 c22.1 c31.1) (chB 16 352 c22.1 c25.1) (chC 16 352 c22.1 c28.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow23 : CheckedWindow (chA 16 368 c23.1 c32.1) (chB 16 368 c23.1 c26.1) (chC 16 368 c23.1 c29.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow24 : CheckedWindow (chA 16 384 c24.1 c33.1) (chB 16 384 c24.1 c27.1) (chC 16 384 c24.1 c30.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow25 : CheckedWindow (chA 16 400 c25.1 c34.1) (chB 16 400 c25.1 c28.1) (chC 16 400 c25.1 c31.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow26 : CheckedWindow (chA 16 416 c26.1 c35.1) (chB 16 416 c26.1 c29.1) (chC 16 416 c26.1 c32.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow27 : CheckedWindow (chA 16 432 c27.1 c36.1) (chB 16 432 c27.1 c30.1) (chC 16 432 c27.1 c33.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow28 : CheckedWindow (chA 16 448 c28.1 c37.1) (chB 16 448 c28.1 c31.1) (chC 16 448 c28.1 c34.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow29 : CheckedWindow (chA 16 464 c29.1 c38.1) (chB 16 464 c29.1 c32.1) (chC 16 464 c29.1 c35.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow30 : CheckedWindow (chA 16 480 c30.1 c39.1) (chB 16 480 c30.1 c33.1) (chC 16 480 c30.1 c36.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow31 : CheckedWindow (chA 16 496 c31.1 c40.1) (chB 16 496 c31.1 c34.1) (chC 16 496 c31.1 c37.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow32 : CheckedWindow (chA 16 512 c32.1 c41.1) (chB 16 512 c32.1 c35.1) (chC 16 512 c32.1 c38.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow33 : CheckedWindow (chA 16 528 c33.1 c42.1) (chB 16 528 c33.1 c36.1) (chC 16 528 c33.1 c39.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow34 : CheckedWindow (chA 16 544 c34.1 c43.1) (chB 16 544 c34.1 c37.1) (chC 16 544 c34.1 c40.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow35 : CheckedWindow (chA 16 560 c35.1 c44.1) (chB 16 560 c35.1 c38.1) (chC 16 560 c35.1 c41.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow36 : CheckedWindow (chA 16 576 c36.1 c45.1) (chB 16 576 c36.1 c39.1) (chC 16 576 c36.1 c42.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow37 : CheckedWindow (chA 16 592 c37.1 c46.1) (chB 16 592 c37.1 c40.1) (chC 16 592 c37.1 c43.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow38 : CheckedWindow (chA 16 608 c38.1 c47.1) (chB 16 608 c38.1 c41.1) (chC 16 608 c38.1 c44.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow39 : CheckedWindow (chA 16 624 c39.1 c48.1) (chB 16 624 c39.1 c42.1) (chC 16 624 c39.1 c45.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow40 : CheckedWindow (chA 16 640 c40.1 c49.1) (chB 16 640 c40.1 c43.1) (chC 16 640 c40.1 c46.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow41 : CheckedWindow (chA 16 656 c41.1 c50.1) (chB 16 656 c41.1 c44.1) (chC 16 656 c41.1 c47.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow42 : CheckedWindow (chA 16 672 c42.1 c51.1) (chB 16 672 c42.1 c45.1) (chC 16 672 c42.1 c48.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow43 : CheckedWindow (chA 16 688 c43.1 c52.1) (chB 16 688 c43.1 c46.1) (chC 16 688 c43.1 c49.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow44 : CheckedWindow (chA 16 704 c44.1 c53.1) (chB 16 704 c44.1 c47.1) (chC 16 704 c44.1 c50.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow45 : CheckedWindow (chA 16 720 c45.1 c54.1) (chB 16 720 c45.1 c48.1) (chC 16 720 c45.1 c51.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow46 : CheckedWindow (chA 16 736 c46.1 c55.1) (chB 16 736 c46.1 c49.1) (chC 16 736 c46.1 c52.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow47 : CheckedWindow (chA 16 752 c47.1 c56.1) (chB 16 752 c47.1 c50.1) (chC 16 752 c47.1 c53.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow48 : CheckedWindow (chA 16 768 c48.1 c57.1) (chB 16 768 c48.1 c51.1) (chC 16 768 c48.1 c54.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow49 : CheckedWindow (chA 16 784 c49.1 c58.1) (chB 16 784 c49.1 c52.1) (chC 16 784 c49.1 c55.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow50 : CheckedWindow (chA 16 800 c50.1 c59.1) (chB 16 800 c50.1 c53.1) (chC 16 800 c50.1 c56.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow51 : CheckedWindow (chA 16 816 c51.1 c60.1) (chB 16 816 c51.1 c54.1) (chC 16 816 c51.1 c57.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow52 : CheckedWindow (chA 16 832 c52.1 c61.1) (chB 16 832 c52.1 c55.1) (chC 16 832 c52.1 c58.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow53 : CheckedWindow (chA 16 848 c53.1 c62.1) (chB 16 848 c53.1 c56.1) (chC 16 848 c53.1 c59.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow54 : CheckedWindow (chA 16 864 c54.1 c63.1) (chB 16 864 c54.1 c57.1) (chC 16 864 c54.1 c60.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow55 : CheckedWindow (chA 16 880 c55.1 c64.1) (chB 16 880 c55.1 c58.1) (chC 16 880 c55.1 c61.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow56 : CheckedWindow (chA 16 896 c56.1 c65.1) (chB 16 896 c56.1 c59.1) (chC 16 896 c56.1 c62.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow57 : CheckedWindow (chA 16 912 c57.1 c66.1) (chB 16 912 c57.1 c60.1) (chC 16 912 c57.1 c63.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow58 : CheckedWindow (chA 16 928 c58.1 c67.1) (chB 16 928 c58.1 c61.1) (chC 16 928 c58.1 c64.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow59 : CheckedWindow (chA 16 944 c59.1 c68.1) (chB 16 944 c59.1 c62.1) (chC 16 944 c59.1 c65.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow60 : CheckedWindow (chA 16 960 c60.1 c69.1) (chB 16 960 c60.1 c63.1) (chC 16 960 c60.1 c66.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow61 : CheckedWindow (chA 16 976 c61.1 c70.1) (chB 16 976 c61.1 c64.1) (chC 16 976 c61.1 c67.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow62 : CheckedWindow (chA 16 992 c62.1 c71.1) (chB 16 992 c62.1 c65.1) (chC 16 992 c62.1 c68.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow63 : CheckedWindow (chA 16 1008 c63.1 c72.1) (chB 16 1008 c63.1 c66.1) (chC 16 1008 c63.1 c69.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow64 : CheckedWindow (chA 16 1024 c64.1 c73.1) (chB 16 1024 c64.1 c67.1) (chC 16 1024 c64.1 c70.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow65 : CheckedWindow (chA 16 1040 c65.1 c74.1) (chB 16 1040 c65.1 c68.1) (chC 16 1040 c65.1 c71.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow66 : CheckedWindow (chA 16 1056 c66.1 c75.1) (chB 16 1056 c66.1 c69.1) (chC 16 1056 c66.1 c72.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow67 : CheckedWindow (chA 16 1072 c67.1 c76.1) (chB 16 1072 c67.1 c70.1) (chC 16 1072 c67.1 c73.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow68 : CheckedWindow (chA 16 1088 c68.1 c77.1) (chB 16 1088 c68.1 c71.1) (chC 16 1088 c68.1 c74.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow69 : CheckedWindow (chA 16 1104 c69.1 c78.1) (chB 16 1104 c69.1 c72.1) (chC 16 1104 c69.1 c75.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow70 : CheckedWindow (chA 16 1120 c70.1 c79.1) (chB 16 1120 c70.1 c73.1) (chC 16 1120 c70.1 c76.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow71 : CheckedWindow (chA 16 1136 c71.1 c80.1) (chB 16 1136 c71.1 c74.1) (chC 16 1136 c71.1 c77.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow72 : CheckedWindow (chA 16 1152 c72.1 c81.1) (chB 16 1152 c72.1 c75.1) (chC 16 1152 c72.1 c78.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow73 : CheckedWindow (chA 16 1168 c73.1 c82.1) (chB 16 1168 c73.1 c76.1) (chC 16 1168 c73.1 c79.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow74 : CheckedWindow (chA 16 1184 c74.1 c83.1) (chB 16 1184 c74.1 c77.1) (chC 16 1184 c74.1 c80.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow75 : CheckedWindow (chA 16 1200 c75.1 c84.1) (chB 16 1200 c75.1 c78.1) (chC 16 1200 c75.1 c81.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow76 : CheckedWindow (chA 16 1216 c76.1 c85.1) (chB 16 1216 c76.1 c79.1) (chC 16 1216 c76.1 c82.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow77 : CheckedWindow (chA 16 1232 c77.1 c86.1) (chB 16 1232 c77.1 c80.1) (chC 16 1232 c77.1 c83.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow78 : CheckedWindow (chA 16 1248 c78.1 c87.1) (chB 16 1248 c78.1 c81.1) (chC 16 1248 c78.1 c84.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow79 : CheckedWindow (chA 16 1264 c79.1 c88.1) (chB 16 1264 c79.1 c82.1) (chC 16 1264 c79.1 c85.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow80 : CheckedWindow (chA 16 1280 c80.1 c89.1) (chB 16 1280 c80.1 c83.1) (chC 16 1280 c80.1 c86.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow81 : CheckedWindow (chA 16 1296 c81.1 c90.1) (chB 16 1296 c81.1 c84.1) (chC 16 1296 c81.1 c87.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow82 : CheckedWindow (chA 16 1312 c82.1 c91.1) (chB 16 1312 c82.1 c85.1) (chC 16 1312 c82.1 c88.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow83 : CheckedWindow (chA 16 1328 c83.1 c92.1) (chB 16 1328 c83.1 c86.1) (chC 16 1328 c83.1 c89.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow84 : CheckedWindow (chA 16 1344 c84.1 c93.1) (chB 16 1344 c84.1 c87.1) (chC 16 1344 c84.1 c90.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow85 : CheckedWindow (chA 16 1360 c85.1 c94.1) (chB 16 1360 c85.1 c88.1) (chC 16 1360 c85.1 c91.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow86 : CheckedWindow (chA 16 1376 c86.1 c95.1) (chB 16 1376 c86.1 c89.1) (chC 16 1376 c86.1 c92.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow87 : CheckedWindow (chA 16 1392 c87.1 c96.1) (chB 16 1392 c87.1 c90.1) (chC 16 1392 c87.1 c93.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow88 : CheckedWindow (chA 16 1408 c88.1 c97.1) (chB 16 1408 c88.1 c91.1) (chC 16 1408 c88.1 c94.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow89 : CheckedWindow (chA 16 1424 c89.1 c98.1) (chB 16 1424 c89.1 c92.1) (chC 16 1424 c89.1 c95.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow90 : CheckedWindow (chA 16 1440 c90.1 c99.1) (chB 16 1440 c90.1 c93.1) (chC 16 1440 c90.1 c96.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow91 : CheckedWindow (chA 16 1456 c91.1 c100.1) (chB 16 1456 c91.1 c94.1) (chC 16 1456 c91.1 c97.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow92 : CheckedWindow (chA 16 1472 c92.1 c101.1) (chB 16 1472 c92.1 c95.1) (chC 16 1472 c92.1 c98.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow93 : CheckedWindow (chA 16 1488 c93.1 c102.1) (chB 16 1488 c93.1 c96.1) (chC 16 1488 c93.1 c99.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow94 : CheckedWindow (chA 16 1504 c94.1 c103.1) (chB 16 1504 c94.1 c97.1) (chC 16 1504 c94.1 c100.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow95 : CheckedWindow (chA 16 1520 c95.1 c104.1) (chB 16 1520 c95.1 c98.1) (chC 16 1520 c95.1 c101.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow96 : CheckedWindow (chA 16 1536 c96.1 c105.1) (chB 16 1536 c96.1 c99.1) (chC 16 1536 c96.1 c102.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow97 : CheckedWindow (chA 16 1552 c97.1 c106.1) (chB 16 1552 c97.1 c100.1) (chC 16 1552 c97.1 c103.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow98 : CheckedWindow (chA 16 1568 c98.1 c107.1) (chB 16 1568 c98.1 c101.1) (chC 16 1568 c98.1 c104.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow99 : CheckedWindow (chA 16 1584 c99.1 c108.1) (chB 16 1584 c99.1 c102.1) (chC 16 1584 c99.1 c105.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow100 : CheckedWindow (chA 16 1600 c100.1 c109.1) (chB 16 1600 c100.1 c103.1) (chC 16 1600 c100.1 c106.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow101 : CheckedWindow (chA 16 1616 c101.1 c110.1) (chB 16 1616 c101.1 c104.1) (chC 16 1616 c101.1 c107.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow102 : CheckedWindow (chA 16 1632 c102.1 c111.1) (chB 16 1632 c102.1 c105.1) (chC 16 1632 c102.1 c108.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow103 : CheckedWindow (chA 16 1648 c103.1 c112.1) (chB 16 1648 c103.1 c106.1) (chC 16 1648 c103.1 c109.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow104 : CheckedWindow (chA 16 1664 c104.1 c113.1) (chB 16 1664 c104.1 c107.1) (chC 16 1664 c104.1 c110.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow105 : CheckedWindow (chA 16 1680 c105.1 c114.1) (chB 16 1680 c105.1 c108.1) (chC 16 1680 c105.1 c111.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow106 : CheckedWindow (chA 16 1696 c106.1 c115.1) (chB 16 1696 c106.1 c109.1) (chC 16 1696 c106.1 c112.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow107 : CheckedWindow (chA 16 1712 c107.1 c116.1) (chB 16 1712 c107.1 c110.1) (chC 16 1712 c107.1 c113.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow108 : CheckedWindow (chA 16 1728 c108.1 c117.1) (chB 16 1728 c108.1 c111.1) (chC 16 1728 c108.1 c114.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow109 : CheckedWindow (chA 16 1744 c109.1 c118.1) (chB 16 1744 c109.1 c112.1) (chC 16 1744 c109.1 c115.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow110 : CheckedWindow (chA 16 1760 c110.1 c119.1) (chB 16 1760 c110.1 c113.1) (chC 16 1760 c110.1 c116.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow111 : CheckedWindow (chA 16 1776 c111.1 c120.1) (chB 16 1776 c111.1 c114.1) (chC 16 1776 c111.1 c117.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow112 : CheckedWindow (chA 16 1792 c112.1 c121.1) (chB 16 1792 c112.1 c115.1) (chC 16 1792 c112.1 c118.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow113 : CheckedWindow (chA 16 1808 c113.1 c122.1) (chB 16 1808 c113.1 c116.1) (chC 16 1808 c113.1 c119.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow114 : CheckedWindow (chA 16 1824 c114.1 c123.1) (chB 16 1824 c114.1 c117.1) (chC 16 1824 c114.1 c120.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow115 : CheckedWindow (chA 16 1840 c115.1 c124.1) (chB 16 1840 c115.1 c118.1) (chC 16 1840 c115.1 c121.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow116 : CheckedWindow (chA 16 1856 c116.1 c125.1) (chB 16 1856 c116.1 c119.1) (chC 16 1856 c116.1 c122.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow117 : CheckedWindow (chA 16 1872 c117.1 c126.1) (chB 16 1872 c117.1 c120.1) (chC 16 1872 c117.1 c123.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow118 : CheckedWindow (chA 16 1888 c118.1 c127.1) (chB 16 1888 c118.1 c121.1) (chC 16 1888 c118.1 c124.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow119 : CheckedWindow (chA 16 1904 c119.1 c128.1) (chB 16 1904 c119.1 c122.1) (chC 16 1904 c119.1 c125.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow120 : CheckedWindow (chA 16 1920 c120.1 c129.1) (chB 16 1920 c120.1 c123.1) (chC 16 1920 c120.1 c126.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow121 : CheckedWindow (chA 16 1936 c121.1 c130.1) (chB 16 1936 c121.1 c124.1) (chC 16 1936 c121.1 c127.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow122 : CheckedWindow (chA 16 1952 c122.1 c131.1) (chB 16 1952 c122.1 c125.1) (chC 16 1952 c122.1 c128.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow123 : CheckedWindow (chA 16 1968 c123.1 c132.1) (chB 16 1968 c123.1 c126.1) (chC 16 1968 c123.1 c129.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow124 : CheckedWindow (chA 16 1984 c124.1 c133.1) (chB 16 1984 c124.1 c127.1) (chC 16 1984 c124.1 c130.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow125 : CheckedWindow (chA 16 2000 c125.1 c134.1) (chB 16 2000 c125.1 c128.1) (chC 16 2000 c125.1 c131.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow126 : CheckedWindow (chA 16 2016 c126.1 c135.1) (chB 16 2016 c126.1 c129.1) (chC 16 2016 c126.1 c132.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow127 : CheckedWindow (chA 16 2032 c127.1 c136.1) (chB 16 2032 c127.1 c130.1) (chC 16 2032 c127.1 c133.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow128 : CheckedWindow (chA 16 2048 c128.1 c137.1) (chB 16 2048 c128.1 c131.1) (chC 16 2048 c128.1 c134.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow129 : CheckedWindow (chA 16 2064 c129.1 c138.1) (chB 16 2064 c129.1 c132.1) (chC 16 2064 c129.1 c135.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow130 : CheckedWindow (chA 16 2080 c130.1 c139.1) (chB 16 2080 c130.1 c133.1) (chC 16 2080 c130.1 c136.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow131 : CheckedWindow (chA 16 2096 c131.1 c140.1) (chB 16 2096 c131.1 c134.1) (chC 16 2096 c131.1 c137.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow132 : CheckedWindow (chA 16 2112 c132.1 c141.1) (chB 16 2112 c132.1 c135.1) (chC 16 2112 c132.1 c138.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow133 : CheckedWindow (chA 16 2128 c133.1 c142.1) (chB 16 2128 c133.1 c136.1) (chC 16 2128 c133.1 c139.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow134 : CheckedWindow (chA 16 2144 c134.1 c143.1) (chB 16 2144 c134.1 c137.1) (chC 16 2144 c134.1 c140.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow135 : CheckedWindow (chA 16 2160 c135.1 c144.1) (chB 16 2160 c135.1 c138.1) (chC 16 2160 c135.1 c141.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow136 : CheckedWindow (chA 16 2176 c136.1 c145.1) (chB 16 2176 c136.1 c139.1) (chC 16 2176 c136.1 c142.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow137 : CheckedWindow (chA 16 2192 c137.1 c146.1) (chB 16 2192 c137.1 c140.1) (chC 16 2192 c137.1 c143.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow138 : CheckedWindow (chA 16 2208 c138.1 c147.1) (chB 16 2208 c138.1 c141.1) (chC 16 2208 c138.1 c144.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow139 : CheckedWindow (chA 16 2224 c139.1 c148.1) (chB 16 2224 c139.1 c142.1) (chC 16 2224 c139.1 c145.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow140 : CheckedWindow (chA 16 2240 c140.1 c149.1) (chB 16 2240 c140.1 c143.1) (chC 16 2240 c140.1 c146.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow141 : CheckedWindow (chA 16 2256 c141.1 c150.1) (chB 16 2256 c141.1 c144.1) (chC 16 2256 c141.1 c147.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow142 : CheckedWindow (chA 16 2272 c142.1 c151.1) (chB 16 2272 c142.1 c145.1) (chC 16 2272 c142.1 c148.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow143 : CheckedWindow (chA 16 2288 c143.1 c152.1) (chB 16 2288 c143.1 c146.1) (chC 16 2288 c143.1 c149.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow144 : CheckedWindow (chA 16 2304 c144.1 c153.1) (chB 16 2304 c144.1 c147.1) (chC 16 2304 c144.1 c150.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow145 : CheckedWindow (chA 16 2320 c145.1 c154.1) (chB 16 2320 c145.1 c148.1) (chC 16 2320 c145.1 c151.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow146 : CheckedWindow (chA 16 2336 c146.1 c155.1) (chB 16 2336 c146.1 c149.1) (chC 16 2336 c146.1 c152.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow147 : CheckedWindow (chA 16 2352 c147.1 c156.1) (chB 16 2352 c147.1 c150.1) (chC 16 2352 c147.1 c153.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow148 : CheckedWindow (chA 16 2368 c148.1 c157.1) (chB 16 2368 c148.1 c151.1) (chC 16 2368 c148.1 c154.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow149 : CheckedWindow (chA 16 2384 c149.1 c158.1) (chB 16 2384 c149.1 c152.1) (chC 16 2384 c149.1 c155.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow150 : CheckedWindow (chA 16 2400 c150.1 c159.1) (chB 16 2400 c150.1 c153.1) (chC 16 2400 c150.1 c156.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow151 : CheckedWindow (chA 16 2416 c151.1 c160.1) (chB 16 2416 c151.1 c154.1) (chC 16 2416 c151.1 c157.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow152 : CheckedWindow (chA 16 2432 c152.1 c161.1) (chB 16 2432 c152.1 c155.1) (chC 16 2432 c152.1 c158.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow153 : CheckedWindow (chA 16 2448 c153.1 c162.1) (chB 16 2448 c153.1 c156.1) (chC 16 2448 c153.1 c159.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow154 : CheckedWindow (chA 16 2464 c154.1 c163.1) (chB 16 2464 c154.1 c157.1) (chC 16 2464 c154.1 c160.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow155 : CheckedWindow (chA 16 2480 c155.1 c164.1) (chB 16 2480 c155.1 c158.1) (chC 16 2480 c155.1 c161.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow156 : CheckedWindow (chA 16 2496 c156.1 c165.1) (chB 16 2496 c156.1 c159.1) (chC 16 2496 c156.1 c162.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow157 : CheckedWindow (chA 16 2512 c157.1 c166.1) (chB 16 2512 c157.1 c160.1) (chC 16 2512 c157.1 c163.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow158 : CheckedWindow (chA 16 2528 c158.1 c167.1) (chB 16 2528 c158.1 c161.1) (chC 16 2528 c158.1 c164.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow159 : CheckedWindow (chA 16 2544 c159.1 c168.1) (chB 16 2544 c159.1 c162.1) (chC 16 2544 c159.1 c165.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow160 : CheckedWindow (chA 16 2560 c160.1 c169.1) (chB 16 2560 c160.1 c163.1) (chC 16 2560 c160.1 c166.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow161 : CheckedWindow (chA 16 2576 c161.1 c170.1) (chB 16 2576 c161.1 c164.1) (chC 16 2576 c161.1 c167.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow162 : CheckedWindow (chA 16 2592 c162.1 c171.1) (chB 16 2592 c162.1 c165.1) (chC 16 2592 c162.1 c168.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow163 : CheckedWindow (chA 16 2608 c163.1 c172.1) (chB 16 2608 c163.1 c166.1) (chC 16 2608 c163.1 c169.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow164 : CheckedWindow (chA 16 2624 c164.1 c173.1) (chB 16 2624 c164.1 c167.1) (chC 16 2624 c164.1 c170.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow165 : CheckedWindow (chA 16 2640 c165.1 c174.1) (chB 16 2640 c165.1 c168.1) (chC 16 2640 c165.1 c171.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow166 : CheckedWindow (chA 16 2656 c166.1 c175.1) (chB 16 2656 c166.1 c169.1) (chC 16 2656 c166.1 c172.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow167 : CheckedWindow (chA 16 2672 c167.1 c176.1) (chB 16 2672 c167.1 c170.1) (chC 16 2672 c167.1 c173.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow168 : CheckedWindow (chA 16 2688 c168.1 c177.1) (chB 16 2688 c168.1 c171.1) (chC 16 2688 c168.1 c174.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow169 : CheckedWindow (chA 16 2704 c169.1 c178.1) (chB 16 2704 c169.1 c172.1) (chC 16 2704 c169.1 c175.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow170 : CheckedWindow (chA 16 2720 c170.1 c179.1) (chB 16 2720 c170.1 c173.1) (chC 16 2720 c170.1 c176.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow171 : CheckedWindow (chA 16 2736 c171.1 c180.1) (chB 16 2736 c171.1 c174.1) (chC 16 2736 c171.1 c177.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow172 : CheckedWindow (chA 16 2752 c172.1 c181.1) (chB 16 2752 c172.1 c175.1) (chC 16 2752 c172.1 c178.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow173 : CheckedWindow (chA 16 2768 c173.1 c182.1) (chB 16 2768 c173.1 c176.1) (chC 16 2768 c173.1 c179.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow174 : CheckedWindow (chA 16 2784 c174.1 c183.1) (chB 16 2784 c174.1 c177.1) (chC 16 2784 c174.1 c180.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow175 : CheckedWindow (chA 16 2800 c175.1 c184.1) (chB 16 2800 c175.1 c178.1) (chC 16 2800 c175.1 c181.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow176 : CheckedWindow (chA 16 2816 c176.1 c185.1) (chB 16 2816 c176.1 c179.1) (chC 16 2816 c176.1 c182.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow177 : CheckedWindow (chA 16 2832 c177.1 c186.1) (chB 16 2832 c177.1 c180.1) (chC 16 2832 c177.1 c183.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow178 : CheckedWindow (chA 16 2848 c178.1 c187.1) (chB 16 2848 c178.1 c181.1) (chC 16 2848 c178.1 c184.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow179 : CheckedWindow (chA 16 2864 c179.1 c188.1) (chB 16 2864 c179.1 c182.1) (chC 16 2864 c179.1 c185.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow180 : CheckedWindow (chA 16 2880 c180.1 c189.1) (chB 16 2880 c180.1 c183.1) (chC 16 2880 c180.1 c186.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow181 : CheckedWindow (chA 16 2896 c181.1 c190.1) (chB 16 2896 c181.1 c184.1) (chC 16 2896 c181.1 c187.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow182 : CheckedWindow (chA 16 2912 c182.1 c191.1) (chB 16 2912 c182.1 c185.1) (chC 16 2912 c182.1 c188.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow183 : CheckedWindow (chA 16 2928 c183.1 c192.1) (chB 16 2928 c183.1 c186.1) (chC 16 2928 c183.1 c189.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow184 : CheckedWindow (chA 16 2944 c184.1 c193.1) (chB 16 2944 c184.1 c187.1) (chC 16 2944 c184.1 c190.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow185 : CheckedWindow (chA 16 2960 c185.1 c194.1) (chB 16 2960 c185.1 c188.1) (chC 16 2960 c185.1 c191.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow186 : CheckedWindow (chA 16 2976 c186.1 c195.1) (chB 16 2976 c186.1 c189.1) (chC 16 2976 c186.1 c192.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow187 : CheckedWindow (chA 16 2992 c187.1 c196.1) (chB 16 2992 c187.1 c190.1) (chC 16 2992 c187.1 c193.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow188 : CheckedWindow (chA 16 3008 c188.1 c197.1) (chB 16 3008 c188.1 c191.1) (chC 16 3008 c188.1 c194.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow189 : CheckedWindow (chA 16 3024 c189.1 c198.1) (chB 16 3024 c189.1 c192.1) (chC 16 3024 c189.1 c195.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow190 : CheckedWindow (chA 16 3040 c190.1 c199.1) (chB 16 3040 c190.1 c193.1) (chC 16 3040 c190.1 c196.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow191 : CheckedWindow (chA 16 3056 c191.1 c200.1) (chB 16 3056 c191.1 c194.1) (chC 16 3056 c191.1 c197.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow192 : CheckedWindow (chA 16 3072 c192.1 c201.1) (chB 16 3072 c192.1 c195.1) (chC 16 3072 c192.1 c198.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow193 : CheckedWindow (chA 16 3088 c193.1 c202.1) (chB 16 3088 c193.1 c196.1) (chC 16 3088 c193.1 c199.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow194 : CheckedWindow (chA 16 3104 c194.1 c203.1) (chB 16 3104 c194.1 c197.1) (chC 16 3104 c194.1 c200.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow195 : CheckedWindow (chA 16 3120 c195.1 c204.1) (chB 16 3120 c195.1 c198.1) (chC 16 3120 c195.1 c201.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow196 : CheckedWindow (chA 16 3136 c196.1 c205.1) (chB 16 3136 c196.1 c199.1) (chC 16 3136 c196.1 c202.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow197 : CheckedWindow (chA 16 3152 c197.1 c206.1) (chB 16 3152 c197.1 c200.1) (chC 16 3152 c197.1 c203.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow198 : CheckedWindow (chA 16 3168 c198.1 c207.1) (chB 16 3168 c198.1 c201.1) (chC 16 3168 c198.1 c204.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow199 : CheckedWindow (chA 16 3184 c199.1 c208.1) (chB 16 3184 c199.1 c202.1) (chC 16 3184 c199.1 c205.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow200 : CheckedWindow (chA 16 3200 c200.1 c209.1) (chB 16 3200 c200.1 c203.1) (chC 16 3200 c200.1 c206.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow201 : CheckedWindow (chA 16 3216 c201.1 c210.1) (chB 16 3216 c201.1 c204.1) (chC 16 3216 c201.1 c207.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow202 : CheckedWindow (chA 16 3232 c202.1 c211.1) (chB 16 3232 c202.1 c205.1) (chC 16 3232 c202.1 c208.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow203 : CheckedWindow (chA 16 3248 c203.1 c212.1) (chB 16 3248 c203.1 c206.1) (chC 16 3248 c203.1 c209.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow204 : CheckedWindow (chA 16 3264 c204.1 c213.1) (chB 16 3264 c204.1 c207.1) (chC 16 3264 c204.1 c210.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow205 : CheckedWindow (chA 16 3280 c205.1 c214.1) (chB 16 3280 c205.1 c208.1) (chC 16 3280 c205.1 c211.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow206 : CheckedWindow (chA 16 3296 c206.1 c215.1) (chB 16 3296 c206.1 c209.1) (chC 16 3296 c206.1 c212.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow207 : CheckedWindow (chA 16 3312 c207.1 c216.1) (chB 16 3312 c207.1 c210.1) (chC 16 3312 c207.1 c213.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow208 : CheckedWindow (chA 16 3328 c208.1 c217.1) (chB 16 3328 c208.1 c211.1) (chC 16 3328 c208.1 c214.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow209 : CheckedWindow (chA 16 3344 c209.1 c218.1) (chB 16 3344 c209.1 c212.1) (chC 16 3344 c209.1 c215.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow210 : CheckedWindow (chA 16 3360 c210.1 c219.1) (chB 16 3360 c210.1 c213.1) (chC 16 3360 c210.1 c216.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow211 : CheckedWindow (chA 16 3376 c211.1 c220.1) (chB 16 3376 c211.1 c214.1) (chC 16 3376 c211.1 c217.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow212 : CheckedWindow (chA 16 3392 c212.1 c221.1) (chB 16 3392 c212.1 c215.1) (chC 16 3392 c212.1 c218.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow213 : CheckedWindow (chA 16 3408 c213.1 c222.1) (chB 16 3408 c213.1 c216.1) (chC 16 3408 c213.1 c219.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow214 : CheckedWindow (chA 16 3424 c214.1 c223.1) (chB 16 3424 c214.1 c217.1) (chC 16 3424 c214.1 c220.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow215 : CheckedWindow (chA 16 3440 c215.1 c224.1) (chB 16 3440 c215.1 c218.1) (chC 16 3440 c215.1 c221.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow216 : CheckedWindow (chA 16 3456 c216.1 c225.1) (chB 16 3456 c216.1 c219.1) (chC 16 3456 c216.1 c222.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow217 : CheckedWindow (chA 16 3472 c217.1 c226.1) (chB 16 3472 c217.1 c220.1) (chC 16 3472 c217.1 c223.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow218 : CheckedWindow (chA 16 3488 c218.1 c227.1) (chB 16 3488 c218.1 c221.1) (chC 16 3488 c218.1 c224.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow219 : CheckedWindow (chA 16 3504 c219.1 c228.1) (chB 16 3504 c219.1 c222.1) (chC 16 3504 c219.1 c225.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow220 : CheckedWindow (chA 16 3520 c220.1 c229.1) (chB 16 3520 c220.1 c223.1) (chC 16 3520 c220.1 c226.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow221 : CheckedWindow (chA 16 3536 c221.1 c230.1) (chB 16 3536 c221.1 c224.1) (chC 16 3536 c221.1 c227.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow222 : CheckedWindow (chA 16 3552 c222.1 c231.1) (chB 16 3552 c222.1 c225.1) (chC 16 3552 c222.1 c228.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow223 : CheckedWindow (chA 16 3568 c223.1 c232.1) (chB 16 3568 c223.1 c226.1) (chC 16 3568 c223.1 c229.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow224 : CheckedWindow (chA 16 3584 c224.1 c233.1) (chB 16 3584 c224.1 c227.1) (chC 16 3584 c224.1 c230.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow225 : CheckedWindow (chA 16 3600 c225.1 c234.1) (chB 16 3600 c225.1 c228.1) (chC 16 3600 c225.1 c231.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow226 : CheckedWindow (chA 16 3616 c226.1 c235.1) (chB 16 3616 c226.1 c229.1) (chC 16 3616 c226.1 c232.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow227 : CheckedWindow (chA 16 3632 c227.1 c236.1) (chB 16 3632 c227.1 c230.1) (chC 16 3632 c227.1 c233.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow228 : CheckedWindow (chA 16 3648 c228.1 c237.1) (chB 16 3648 c228.1 c231.1) (chC 16 3648 c228.1 c234.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow229 : CheckedWindow (chA 16 3664 c229.1 c238.1) (chB 16 3664 c229.1 c232.1) (chC 16 3664 c229.1 c235.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow230 : CheckedWindow (chA 16 3680 c230.1 c239.1) (chB 16 3680 c230.1 c233.1) (chC 16 3680 c230.1 c236.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow231 : CheckedWindow (chA 16 3696 c231.1 c240.1) (chB 16 3696 c231.1 c234.1) (chC 16 3696 c231.1 c237.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow232 : CheckedWindow (chA 16 3712 c232.1 c241.1) (chB 16 3712 c232.1 c235.1) (chC 16 3712 c232.1 c238.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow233 : CheckedWindow (chA 16 3728 c233.1 c242.1) (chB 16 3728 c233.1 c236.1) (chC 16 3728 c233.1 c239.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow234 : CheckedWindow (chA 16 3744 c234.1 c243.1) (chB 16 3744 c234.1 c237.1) (chC 16 3744 c234.1 c240.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow235 : CheckedWindow (chA 16 3760 c235.1 c244.1) (chB 16 3760 c235.1 c238.1) (chC 16 3760 c235.1 c241.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

set_option maxRecDepth 1000000 in
def checkedWindow236 : CheckedWindow (chA 16 3776 c236.1 c245.1) (chB 16 3776 c236.1 c239.1) (chC 16 3776 c236.1 c242.1) where
  first := by unfold chA; decide +kernel
  second := by unfold chB; decide +kernel
  third := by unfold chC; decide +kernel

lemma ok_all : ∀ n, 1 ≤ n → n < 3792 → IdsQ n ∧ hok n (G n) = true := by
  intro n h1 h2
  by_cases c0 : n < 16
  · exact chunk_ids3 16 0 _ _ _ _ st_0 t3 t6 t9 checkedWindow0.first checkedWindow0.second checkedWindow0.third n h1 (Nat.zero_le n) c0
  have g0 : 16 ≤ n := Nat.le_of_not_lt c0
  clear c0
  by_cases c1 : n < 32
  · exact chunk_ids3 16 16 _ _ _ _ t1 t4 t7 t10 checkedWindow1.first checkedWindow1.second checkedWindow1.third n h1 (g0) c1
  have g1 : 32 ≤ n := Nat.le_of_not_lt c1
  clear c1 g0
  by_cases c2 : n < 48
  · exact chunk_ids3 16 32 _ _ _ _ t2 t5 t8 t11 checkedWindow2.first checkedWindow2.second checkedWindow2.third n h1 (g1) c2
  have g2 : 48 ≤ n := Nat.le_of_not_lt c2
  clear c2 g1
  by_cases c3 : n < 64
  · exact chunk_ids3 16 48 _ _ _ _ t3 t6 t9 t12 checkedWindow3.first checkedWindow3.second checkedWindow3.third n h1 (g2) c3
  have g3 : 64 ≤ n := Nat.le_of_not_lt c3
  clear c3 g2
  by_cases c4 : n < 80
  · exact chunk_ids3 16 64 _ _ _ _ t4 t7 t10 t13 checkedWindow4.first checkedWindow4.second checkedWindow4.third n h1 (g3) c4
  have g4 : 80 ≤ n := Nat.le_of_not_lt c4
  clear c4 g3
  by_cases c5 : n < 96
  · exact chunk_ids3 16 80 _ _ _ _ t5 t8 t11 t14 checkedWindow5.first checkedWindow5.second checkedWindow5.third n h1 (g4) c5
  have g5 : 96 ≤ n := Nat.le_of_not_lt c5
  clear c5 g4
  by_cases c6 : n < 112
  · exact chunk_ids3 16 96 _ _ _ _ t6 t9 t12 t15 checkedWindow6.first checkedWindow6.second checkedWindow6.third n h1 (g5) c6
  have g6 : 112 ≤ n := Nat.le_of_not_lt c6
  clear c6 g5
  by_cases c7 : n < 128
  · exact chunk_ids3 16 112 _ _ _ _ t7 t10 t13 t16 checkedWindow7.first checkedWindow7.second checkedWindow7.third n h1 (g6) c7
  have g7 : 128 ≤ n := Nat.le_of_not_lt c7
  clear c7 g6
  by_cases c8 : n < 144
  · exact chunk_ids3 16 128 _ _ _ _ t8 t11 t14 t17 checkedWindow8.first checkedWindow8.second checkedWindow8.third n h1 (g7) c8
  have g8 : 144 ≤ n := Nat.le_of_not_lt c8
  clear c8 g7
  by_cases c9 : n < 160
  · exact chunk_ids3 16 144 _ _ _ _ t9 t12 t15 t18 checkedWindow9.first checkedWindow9.second checkedWindow9.third n h1 (g8) c9
  have g9 : 160 ≤ n := Nat.le_of_not_lt c9
  clear c9 g8
  by_cases c10 : n < 176
  · exact chunk_ids3 16 160 _ _ _ _ t10 t13 t16 t19 checkedWindow10.first checkedWindow10.second checkedWindow10.third n h1 (g9) c10
  have g10 : 176 ≤ n := Nat.le_of_not_lt c10
  clear c10 g9
  by_cases c11 : n < 192
  · exact chunk_ids3 16 176 _ _ _ _ t11 t14 t17 t20 checkedWindow11.first checkedWindow11.second checkedWindow11.third n h1 (g10) c11
  have g11 : 192 ≤ n := Nat.le_of_not_lt c11
  clear c11 g10
  by_cases c12 : n < 208
  · exact chunk_ids3 16 192 _ _ _ _ t12 t15 t18 t21 checkedWindow12.first checkedWindow12.second checkedWindow12.third n h1 (g11) c12
  have g12 : 208 ≤ n := Nat.le_of_not_lt c12
  clear c12 g11
  by_cases c13 : n < 224
  · exact chunk_ids3 16 208 _ _ _ _ t13 t16 t19 t22 checkedWindow13.first checkedWindow13.second checkedWindow13.third n h1 (g12) c13
  have g13 : 224 ≤ n := Nat.le_of_not_lt c13
  clear c13 g12
  by_cases c14 : n < 240
  · exact chunk_ids3 16 224 _ _ _ _ t14 t17 t20 t23 checkedWindow14.first checkedWindow14.second checkedWindow14.third n h1 (g13) c14
  have g14 : 240 ≤ n := Nat.le_of_not_lt c14
  clear c14 g13
  by_cases c15 : n < 256
  · exact chunk_ids3 16 240 _ _ _ _ t15 t18 t21 t24 checkedWindow15.first checkedWindow15.second checkedWindow15.third n h1 (g14) c15
  have g15 : 256 ≤ n := Nat.le_of_not_lt c15
  clear c15 g14
  by_cases c16 : n < 272
  · exact chunk_ids3 16 256 _ _ _ _ t16 t19 t22 t25 checkedWindow16.first checkedWindow16.second checkedWindow16.third n h1 (g15) c16
  have g16 : 272 ≤ n := Nat.le_of_not_lt c16
  clear c16 g15
  by_cases c17 : n < 288
  · exact chunk_ids3 16 272 _ _ _ _ t17 t20 t23 t26 checkedWindow17.first checkedWindow17.second checkedWindow17.third n h1 (g16) c17
  have g17 : 288 ≤ n := Nat.le_of_not_lt c17
  clear c17 g16
  by_cases c18 : n < 304
  · exact chunk_ids3 16 288 _ _ _ _ t18 t21 t24 t27 checkedWindow18.first checkedWindow18.second checkedWindow18.third n h1 (g17) c18
  have g18 : 304 ≤ n := Nat.le_of_not_lt c18
  clear c18 g17
  by_cases c19 : n < 320
  · exact chunk_ids3 16 304 _ _ _ _ t19 t22 t25 t28 checkedWindow19.first checkedWindow19.second checkedWindow19.third n h1 (g18) c19
  have g19 : 320 ≤ n := Nat.le_of_not_lt c19
  clear c19 g18
  by_cases c20 : n < 336
  · exact chunk_ids3 16 320 _ _ _ _ t20 t23 t26 t29 checkedWindow20.first checkedWindow20.second checkedWindow20.third n h1 (g19) c20
  have g20 : 336 ≤ n := Nat.le_of_not_lt c20
  clear c20 g19
  by_cases c21 : n < 352
  · exact chunk_ids3 16 336 _ _ _ _ t21 t24 t27 t30 checkedWindow21.first checkedWindow21.second checkedWindow21.third n h1 (g20) c21
  have g21 : 352 ≤ n := Nat.le_of_not_lt c21
  clear c21 g20
  by_cases c22 : n < 368
  · exact chunk_ids3 16 352 _ _ _ _ t22 t25 t28 t31 checkedWindow22.first checkedWindow22.second checkedWindow22.third n h1 (g21) c22
  have g22 : 368 ≤ n := Nat.le_of_not_lt c22
  clear c22 g21
  by_cases c23 : n < 384
  · exact chunk_ids3 16 368 _ _ _ _ t23 t26 t29 t32 checkedWindow23.first checkedWindow23.second checkedWindow23.third n h1 (g22) c23
  have g23 : 384 ≤ n := Nat.le_of_not_lt c23
  clear c23 g22
  by_cases c24 : n < 400
  · exact chunk_ids3 16 384 _ _ _ _ t24 t27 t30 t33 checkedWindow24.first checkedWindow24.second checkedWindow24.third n h1 (g23) c24
  have g24 : 400 ≤ n := Nat.le_of_not_lt c24
  clear c24 g23
  by_cases c25 : n < 416
  · exact chunk_ids3 16 400 _ _ _ _ t25 t28 t31 t34 checkedWindow25.first checkedWindow25.second checkedWindow25.third n h1 (g24) c25
  have g25 : 416 ≤ n := Nat.le_of_not_lt c25
  clear c25 g24
  by_cases c26 : n < 432
  · exact chunk_ids3 16 416 _ _ _ _ t26 t29 t32 t35 checkedWindow26.first checkedWindow26.second checkedWindow26.third n h1 (g25) c26
  have g26 : 432 ≤ n := Nat.le_of_not_lt c26
  clear c26 g25
  by_cases c27 : n < 448
  · exact chunk_ids3 16 432 _ _ _ _ t27 t30 t33 t36 checkedWindow27.first checkedWindow27.second checkedWindow27.third n h1 (g26) c27
  have g27 : 448 ≤ n := Nat.le_of_not_lt c27
  clear c27 g26
  by_cases c28 : n < 464
  · exact chunk_ids3 16 448 _ _ _ _ t28 t31 t34 t37 checkedWindow28.first checkedWindow28.second checkedWindow28.third n h1 (g27) c28
  have g28 : 464 ≤ n := Nat.le_of_not_lt c28
  clear c28 g27
  by_cases c29 : n < 480
  · exact chunk_ids3 16 464 _ _ _ _ t29 t32 t35 t38 checkedWindow29.first checkedWindow29.second checkedWindow29.third n h1 (g28) c29
  have g29 : 480 ≤ n := Nat.le_of_not_lt c29
  clear c29 g28
  by_cases c30 : n < 496
  · exact chunk_ids3 16 480 _ _ _ _ t30 t33 t36 t39 checkedWindow30.first checkedWindow30.second checkedWindow30.third n h1 (g29) c30
  have g30 : 496 ≤ n := Nat.le_of_not_lt c30
  clear c30 g29
  by_cases c31 : n < 512
  · exact chunk_ids3 16 496 _ _ _ _ t31 t34 t37 t40 checkedWindow31.first checkedWindow31.second checkedWindow31.third n h1 (g30) c31
  have g31 : 512 ≤ n := Nat.le_of_not_lt c31
  clear c31 g30
  by_cases c32 : n < 528
  · exact chunk_ids3 16 512 _ _ _ _ t32 t35 t38 t41 checkedWindow32.first checkedWindow32.second checkedWindow32.third n h1 (g31) c32
  have g32 : 528 ≤ n := Nat.le_of_not_lt c32
  clear c32 g31
  by_cases c33 : n < 544
  · exact chunk_ids3 16 528 _ _ _ _ t33 t36 t39 t42 checkedWindow33.first checkedWindow33.second checkedWindow33.third n h1 (g32) c33
  have g33 : 544 ≤ n := Nat.le_of_not_lt c33
  clear c33 g32
  by_cases c34 : n < 560
  · exact chunk_ids3 16 544 _ _ _ _ t34 t37 t40 t43 checkedWindow34.first checkedWindow34.second checkedWindow34.third n h1 (g33) c34
  have g34 : 560 ≤ n := Nat.le_of_not_lt c34
  clear c34 g33
  by_cases c35 : n < 576
  · exact chunk_ids3 16 560 _ _ _ _ t35 t38 t41 t44 checkedWindow35.first checkedWindow35.second checkedWindow35.third n h1 (g34) c35
  have g35 : 576 ≤ n := Nat.le_of_not_lt c35
  clear c35 g34
  by_cases c36 : n < 592
  · exact chunk_ids3 16 576 _ _ _ _ t36 t39 t42 t45 checkedWindow36.first checkedWindow36.second checkedWindow36.third n h1 (g35) c36
  have g36 : 592 ≤ n := Nat.le_of_not_lt c36
  clear c36 g35
  by_cases c37 : n < 608
  · exact chunk_ids3 16 592 _ _ _ _ t37 t40 t43 t46 checkedWindow37.first checkedWindow37.second checkedWindow37.third n h1 (g36) c37
  have g37 : 608 ≤ n := Nat.le_of_not_lt c37
  clear c37 g36
  by_cases c38 : n < 624
  · exact chunk_ids3 16 608 _ _ _ _ t38 t41 t44 t47 checkedWindow38.first checkedWindow38.second checkedWindow38.third n h1 (g37) c38
  have g38 : 624 ≤ n := Nat.le_of_not_lt c38
  clear c38 g37
  by_cases c39 : n < 640
  · exact chunk_ids3 16 624 _ _ _ _ t39 t42 t45 t48 checkedWindow39.first checkedWindow39.second checkedWindow39.third n h1 (g38) c39
  have g39 : 640 ≤ n := Nat.le_of_not_lt c39
  clear c39 g38
  by_cases c40 : n < 656
  · exact chunk_ids3 16 640 _ _ _ _ t40 t43 t46 t49 checkedWindow40.first checkedWindow40.second checkedWindow40.third n h1 (g39) c40
  have g40 : 656 ≤ n := Nat.le_of_not_lt c40
  clear c40 g39
  by_cases c41 : n < 672
  · exact chunk_ids3 16 656 _ _ _ _ t41 t44 t47 t50 checkedWindow41.first checkedWindow41.second checkedWindow41.third n h1 (g40) c41
  have g41 : 672 ≤ n := Nat.le_of_not_lt c41
  clear c41 g40
  by_cases c42 : n < 688
  · exact chunk_ids3 16 672 _ _ _ _ t42 t45 t48 t51 checkedWindow42.first checkedWindow42.second checkedWindow42.third n h1 (g41) c42
  have g42 : 688 ≤ n := Nat.le_of_not_lt c42
  clear c42 g41
  by_cases c43 : n < 704
  · exact chunk_ids3 16 688 _ _ _ _ t43 t46 t49 t52 checkedWindow43.first checkedWindow43.second checkedWindow43.third n h1 (g42) c43
  have g43 : 704 ≤ n := Nat.le_of_not_lt c43
  clear c43 g42
  by_cases c44 : n < 720
  · exact chunk_ids3 16 704 _ _ _ _ t44 t47 t50 t53 checkedWindow44.first checkedWindow44.second checkedWindow44.third n h1 (g43) c44
  have g44 : 720 ≤ n := Nat.le_of_not_lt c44
  clear c44 g43
  by_cases c45 : n < 736
  · exact chunk_ids3 16 720 _ _ _ _ t45 t48 t51 t54 checkedWindow45.first checkedWindow45.second checkedWindow45.third n h1 (g44) c45
  have g45 : 736 ≤ n := Nat.le_of_not_lt c45
  clear c45 g44
  by_cases c46 : n < 752
  · exact chunk_ids3 16 736 _ _ _ _ t46 t49 t52 t55 checkedWindow46.first checkedWindow46.second checkedWindow46.third n h1 (g45) c46
  have g46 : 752 ≤ n := Nat.le_of_not_lt c46
  clear c46 g45
  by_cases c47 : n < 768
  · exact chunk_ids3 16 752 _ _ _ _ t47 t50 t53 t56 checkedWindow47.first checkedWindow47.second checkedWindow47.third n h1 (g46) c47
  have g47 : 768 ≤ n := Nat.le_of_not_lt c47
  clear c47 g46
  by_cases c48 : n < 784
  · exact chunk_ids3 16 768 _ _ _ _ t48 t51 t54 t57 checkedWindow48.first checkedWindow48.second checkedWindow48.third n h1 (g47) c48
  have g48 : 784 ≤ n := Nat.le_of_not_lt c48
  clear c48 g47
  by_cases c49 : n < 800
  · exact chunk_ids3 16 784 _ _ _ _ t49 t52 t55 t58 checkedWindow49.first checkedWindow49.second checkedWindow49.third n h1 (g48) c49
  have g49 : 800 ≤ n := Nat.le_of_not_lt c49
  clear c49 g48
  by_cases c50 : n < 816
  · exact chunk_ids3 16 800 _ _ _ _ t50 t53 t56 t59 checkedWindow50.first checkedWindow50.second checkedWindow50.third n h1 (g49) c50
  have g50 : 816 ≤ n := Nat.le_of_not_lt c50
  clear c50 g49
  by_cases c51 : n < 832
  · exact chunk_ids3 16 816 _ _ _ _ t51 t54 t57 t60 checkedWindow51.first checkedWindow51.second checkedWindow51.third n h1 (g50) c51
  have g51 : 832 ≤ n := Nat.le_of_not_lt c51
  clear c51 g50
  by_cases c52 : n < 848
  · exact chunk_ids3 16 832 _ _ _ _ t52 t55 t58 t61 checkedWindow52.first checkedWindow52.second checkedWindow52.third n h1 (g51) c52
  have g52 : 848 ≤ n := Nat.le_of_not_lt c52
  clear c52 g51
  by_cases c53 : n < 864
  · exact chunk_ids3 16 848 _ _ _ _ t53 t56 t59 t62 checkedWindow53.first checkedWindow53.second checkedWindow53.third n h1 (g52) c53
  have g53 : 864 ≤ n := Nat.le_of_not_lt c53
  clear c53 g52
  by_cases c54 : n < 880
  · exact chunk_ids3 16 864 _ _ _ _ t54 t57 t60 t63 checkedWindow54.first checkedWindow54.second checkedWindow54.third n h1 (g53) c54
  have g54 : 880 ≤ n := Nat.le_of_not_lt c54
  clear c54 g53
  by_cases c55 : n < 896
  · exact chunk_ids3 16 880 _ _ _ _ t55 t58 t61 t64 checkedWindow55.first checkedWindow55.second checkedWindow55.third n h1 (g54) c55
  have g55 : 896 ≤ n := Nat.le_of_not_lt c55
  clear c55 g54
  by_cases c56 : n < 912
  · exact chunk_ids3 16 896 _ _ _ _ t56 t59 t62 t65 checkedWindow56.first checkedWindow56.second checkedWindow56.third n h1 (g55) c56
  have g56 : 912 ≤ n := Nat.le_of_not_lt c56
  clear c56 g55
  by_cases c57 : n < 928
  · exact chunk_ids3 16 912 _ _ _ _ t57 t60 t63 t66 checkedWindow57.first checkedWindow57.second checkedWindow57.third n h1 (g56) c57
  have g57 : 928 ≤ n := Nat.le_of_not_lt c57
  clear c57 g56
  by_cases c58 : n < 944
  · exact chunk_ids3 16 928 _ _ _ _ t58 t61 t64 t67 checkedWindow58.first checkedWindow58.second checkedWindow58.third n h1 (g57) c58
  have g58 : 944 ≤ n := Nat.le_of_not_lt c58
  clear c58 g57
  by_cases c59 : n < 960
  · exact chunk_ids3 16 944 _ _ _ _ t59 t62 t65 t68 checkedWindow59.first checkedWindow59.second checkedWindow59.third n h1 (g58) c59
  have g59 : 960 ≤ n := Nat.le_of_not_lt c59
  clear c59 g58
  by_cases c60 : n < 976
  · exact chunk_ids3 16 960 _ _ _ _ t60 t63 t66 t69 checkedWindow60.first checkedWindow60.second checkedWindow60.third n h1 (g59) c60
  have g60 : 976 ≤ n := Nat.le_of_not_lt c60
  clear c60 g59
  by_cases c61 : n < 992
  · exact chunk_ids3 16 976 _ _ _ _ t61 t64 t67 t70 checkedWindow61.first checkedWindow61.second checkedWindow61.third n h1 (g60) c61
  have g61 : 992 ≤ n := Nat.le_of_not_lt c61
  clear c61 g60
  by_cases c62 : n < 1008
  · exact chunk_ids3 16 992 _ _ _ _ t62 t65 t68 t71 checkedWindow62.first checkedWindow62.second checkedWindow62.third n h1 (g61) c62
  have g62 : 1008 ≤ n := Nat.le_of_not_lt c62
  clear c62 g61
  by_cases c63 : n < 1024
  · exact chunk_ids3 16 1008 _ _ _ _ t63 t66 t69 t72 checkedWindow63.first checkedWindow63.second checkedWindow63.third n h1 (g62) c63
  have g63 : 1024 ≤ n := Nat.le_of_not_lt c63
  clear c63 g62
  by_cases c64 : n < 1040
  · exact chunk_ids3 16 1024 _ _ _ _ t64 t67 t70 t73 checkedWindow64.first checkedWindow64.second checkedWindow64.third n h1 (g63) c64
  have g64 : 1040 ≤ n := Nat.le_of_not_lt c64
  clear c64 g63
  by_cases c65 : n < 1056
  · exact chunk_ids3 16 1040 _ _ _ _ t65 t68 t71 t74 checkedWindow65.first checkedWindow65.second checkedWindow65.third n h1 (g64) c65
  have g65 : 1056 ≤ n := Nat.le_of_not_lt c65
  clear c65 g64
  by_cases c66 : n < 1072
  · exact chunk_ids3 16 1056 _ _ _ _ t66 t69 t72 t75 checkedWindow66.first checkedWindow66.second checkedWindow66.third n h1 (g65) c66
  have g66 : 1072 ≤ n := Nat.le_of_not_lt c66
  clear c66 g65
  by_cases c67 : n < 1088
  · exact chunk_ids3 16 1072 _ _ _ _ t67 t70 t73 t76 checkedWindow67.first checkedWindow67.second checkedWindow67.third n h1 (g66) c67
  have g67 : 1088 ≤ n := Nat.le_of_not_lt c67
  clear c67 g66
  by_cases c68 : n < 1104
  · exact chunk_ids3 16 1088 _ _ _ _ t68 t71 t74 t77 checkedWindow68.first checkedWindow68.second checkedWindow68.third n h1 (g67) c68
  have g68 : 1104 ≤ n := Nat.le_of_not_lt c68
  clear c68 g67
  by_cases c69 : n < 1120
  · exact chunk_ids3 16 1104 _ _ _ _ t69 t72 t75 t78 checkedWindow69.first checkedWindow69.second checkedWindow69.third n h1 (g68) c69
  have g69 : 1120 ≤ n := Nat.le_of_not_lt c69
  clear c69 g68
  by_cases c70 : n < 1136
  · exact chunk_ids3 16 1120 _ _ _ _ t70 t73 t76 t79 checkedWindow70.first checkedWindow70.second checkedWindow70.third n h1 (g69) c70
  have g70 : 1136 ≤ n := Nat.le_of_not_lt c70
  clear c70 g69
  by_cases c71 : n < 1152
  · exact chunk_ids3 16 1136 _ _ _ _ t71 t74 t77 t80 checkedWindow71.first checkedWindow71.second checkedWindow71.third n h1 (g70) c71
  have g71 : 1152 ≤ n := Nat.le_of_not_lt c71
  clear c71 g70
  by_cases c72 : n < 1168
  · exact chunk_ids3 16 1152 _ _ _ _ t72 t75 t78 t81 checkedWindow72.first checkedWindow72.second checkedWindow72.third n h1 (g71) c72
  have g72 : 1168 ≤ n := Nat.le_of_not_lt c72
  clear c72 g71
  by_cases c73 : n < 1184
  · exact chunk_ids3 16 1168 _ _ _ _ t73 t76 t79 t82 checkedWindow73.first checkedWindow73.second checkedWindow73.third n h1 (g72) c73
  have g73 : 1184 ≤ n := Nat.le_of_not_lt c73
  clear c73 g72
  by_cases c74 : n < 1200
  · exact chunk_ids3 16 1184 _ _ _ _ t74 t77 t80 t83 checkedWindow74.first checkedWindow74.second checkedWindow74.third n h1 (g73) c74
  have g74 : 1200 ≤ n := Nat.le_of_not_lt c74
  clear c74 g73
  by_cases c75 : n < 1216
  · exact chunk_ids3 16 1200 _ _ _ _ t75 t78 t81 t84 checkedWindow75.first checkedWindow75.second checkedWindow75.third n h1 (g74) c75
  have g75 : 1216 ≤ n := Nat.le_of_not_lt c75
  clear c75 g74
  by_cases c76 : n < 1232
  · exact chunk_ids3 16 1216 _ _ _ _ t76 t79 t82 t85 checkedWindow76.first checkedWindow76.second checkedWindow76.third n h1 (g75) c76
  have g76 : 1232 ≤ n := Nat.le_of_not_lt c76
  clear c76 g75
  by_cases c77 : n < 1248
  · exact chunk_ids3 16 1232 _ _ _ _ t77 t80 t83 t86 checkedWindow77.first checkedWindow77.second checkedWindow77.third n h1 (g76) c77
  have g77 : 1248 ≤ n := Nat.le_of_not_lt c77
  clear c77 g76
  by_cases c78 : n < 1264
  · exact chunk_ids3 16 1248 _ _ _ _ t78 t81 t84 t87 checkedWindow78.first checkedWindow78.second checkedWindow78.third n h1 (g77) c78
  have g78 : 1264 ≤ n := Nat.le_of_not_lt c78
  clear c78 g77
  by_cases c79 : n < 1280
  · exact chunk_ids3 16 1264 _ _ _ _ t79 t82 t85 t88 checkedWindow79.first checkedWindow79.second checkedWindow79.third n h1 (g78) c79
  have g79 : 1280 ≤ n := Nat.le_of_not_lt c79
  clear c79 g78
  by_cases c80 : n < 1296
  · exact chunk_ids3 16 1280 _ _ _ _ t80 t83 t86 t89 checkedWindow80.first checkedWindow80.second checkedWindow80.third n h1 (g79) c80
  have g80 : 1296 ≤ n := Nat.le_of_not_lt c80
  clear c80 g79
  by_cases c81 : n < 1312
  · exact chunk_ids3 16 1296 _ _ _ _ t81 t84 t87 t90 checkedWindow81.first checkedWindow81.second checkedWindow81.third n h1 (g80) c81
  have g81 : 1312 ≤ n := Nat.le_of_not_lt c81
  clear c81 g80
  by_cases c82 : n < 1328
  · exact chunk_ids3 16 1312 _ _ _ _ t82 t85 t88 t91 checkedWindow82.first checkedWindow82.second checkedWindow82.third n h1 (g81) c82
  have g82 : 1328 ≤ n := Nat.le_of_not_lt c82
  clear c82 g81
  by_cases c83 : n < 1344
  · exact chunk_ids3 16 1328 _ _ _ _ t83 t86 t89 t92 checkedWindow83.first checkedWindow83.second checkedWindow83.third n h1 (g82) c83
  have g83 : 1344 ≤ n := Nat.le_of_not_lt c83
  clear c83 g82
  by_cases c84 : n < 1360
  · exact chunk_ids3 16 1344 _ _ _ _ t84 t87 t90 t93 checkedWindow84.first checkedWindow84.second checkedWindow84.third n h1 (g83) c84
  have g84 : 1360 ≤ n := Nat.le_of_not_lt c84
  clear c84 g83
  by_cases c85 : n < 1376
  · exact chunk_ids3 16 1360 _ _ _ _ t85 t88 t91 t94 checkedWindow85.first checkedWindow85.second checkedWindow85.third n h1 (g84) c85
  have g85 : 1376 ≤ n := Nat.le_of_not_lt c85
  clear c85 g84
  by_cases c86 : n < 1392
  · exact chunk_ids3 16 1376 _ _ _ _ t86 t89 t92 t95 checkedWindow86.first checkedWindow86.second checkedWindow86.third n h1 (g85) c86
  have g86 : 1392 ≤ n := Nat.le_of_not_lt c86
  clear c86 g85
  by_cases c87 : n < 1408
  · exact chunk_ids3 16 1392 _ _ _ _ t87 t90 t93 t96 checkedWindow87.first checkedWindow87.second checkedWindow87.third n h1 (g86) c87
  have g87 : 1408 ≤ n := Nat.le_of_not_lt c87
  clear c87 g86
  by_cases c88 : n < 1424
  · exact chunk_ids3 16 1408 _ _ _ _ t88 t91 t94 t97 checkedWindow88.first checkedWindow88.second checkedWindow88.third n h1 (g87) c88
  have g88 : 1424 ≤ n := Nat.le_of_not_lt c88
  clear c88 g87
  by_cases c89 : n < 1440
  · exact chunk_ids3 16 1424 _ _ _ _ t89 t92 t95 t98 checkedWindow89.first checkedWindow89.second checkedWindow89.third n h1 (g88) c89
  have g89 : 1440 ≤ n := Nat.le_of_not_lt c89
  clear c89 g88
  by_cases c90 : n < 1456
  · exact chunk_ids3 16 1440 _ _ _ _ t90 t93 t96 t99 checkedWindow90.first checkedWindow90.second checkedWindow90.third n h1 (g89) c90
  have g90 : 1456 ≤ n := Nat.le_of_not_lt c90
  clear c90 g89
  by_cases c91 : n < 1472
  · exact chunk_ids3 16 1456 _ _ _ _ t91 t94 t97 t100 checkedWindow91.first checkedWindow91.second checkedWindow91.third n h1 (g90) c91
  have g91 : 1472 ≤ n := Nat.le_of_not_lt c91
  clear c91 g90
  by_cases c92 : n < 1488
  · exact chunk_ids3 16 1472 _ _ _ _ t92 t95 t98 t101 checkedWindow92.first checkedWindow92.second checkedWindow92.third n h1 (g91) c92
  have g92 : 1488 ≤ n := Nat.le_of_not_lt c92
  clear c92 g91
  by_cases c93 : n < 1504
  · exact chunk_ids3 16 1488 _ _ _ _ t93 t96 t99 t102 checkedWindow93.first checkedWindow93.second checkedWindow93.third n h1 (g92) c93
  have g93 : 1504 ≤ n := Nat.le_of_not_lt c93
  clear c93 g92
  by_cases c94 : n < 1520
  · exact chunk_ids3 16 1504 _ _ _ _ t94 t97 t100 t103 checkedWindow94.first checkedWindow94.second checkedWindow94.third n h1 (g93) c94
  have g94 : 1520 ≤ n := Nat.le_of_not_lt c94
  clear c94 g93
  by_cases c95 : n < 1536
  · exact chunk_ids3 16 1520 _ _ _ _ t95 t98 t101 t104 checkedWindow95.first checkedWindow95.second checkedWindow95.third n h1 (g94) c95
  have g95 : 1536 ≤ n := Nat.le_of_not_lt c95
  clear c95 g94
  by_cases c96 : n < 1552
  · exact chunk_ids3 16 1536 _ _ _ _ t96 t99 t102 t105 checkedWindow96.first checkedWindow96.second checkedWindow96.third n h1 (g95) c96
  have g96 : 1552 ≤ n := Nat.le_of_not_lt c96
  clear c96 g95
  by_cases c97 : n < 1568
  · exact chunk_ids3 16 1552 _ _ _ _ t97 t100 t103 t106 checkedWindow97.first checkedWindow97.second checkedWindow97.third n h1 (g96) c97
  have g97 : 1568 ≤ n := Nat.le_of_not_lt c97
  clear c97 g96
  by_cases c98 : n < 1584
  · exact chunk_ids3 16 1568 _ _ _ _ t98 t101 t104 t107 checkedWindow98.first checkedWindow98.second checkedWindow98.third n h1 (g97) c98
  have g98 : 1584 ≤ n := Nat.le_of_not_lt c98
  clear c98 g97
  by_cases c99 : n < 1600
  · exact chunk_ids3 16 1584 _ _ _ _ t99 t102 t105 t108 checkedWindow99.first checkedWindow99.second checkedWindow99.third n h1 (g98) c99
  have g99 : 1600 ≤ n := Nat.le_of_not_lt c99
  clear c99 g98
  by_cases c100 : n < 1616
  · exact chunk_ids3 16 1600 _ _ _ _ t100 t103 t106 t109 checkedWindow100.first checkedWindow100.second checkedWindow100.third n h1 (g99) c100
  have g100 : 1616 ≤ n := Nat.le_of_not_lt c100
  clear c100 g99
  by_cases c101 : n < 1632
  · exact chunk_ids3 16 1616 _ _ _ _ t101 t104 t107 t110 checkedWindow101.first checkedWindow101.second checkedWindow101.third n h1 (g100) c101
  have g101 : 1632 ≤ n := Nat.le_of_not_lt c101
  clear c101 g100
  by_cases c102 : n < 1648
  · exact chunk_ids3 16 1632 _ _ _ _ t102 t105 t108 t111 checkedWindow102.first checkedWindow102.second checkedWindow102.third n h1 (g101) c102
  have g102 : 1648 ≤ n := Nat.le_of_not_lt c102
  clear c102 g101
  by_cases c103 : n < 1664
  · exact chunk_ids3 16 1648 _ _ _ _ t103 t106 t109 t112 checkedWindow103.first checkedWindow103.second checkedWindow103.third n h1 (g102) c103
  have g103 : 1664 ≤ n := Nat.le_of_not_lt c103
  clear c103 g102
  by_cases c104 : n < 1680
  · exact chunk_ids3 16 1664 _ _ _ _ t104 t107 t110 t113 checkedWindow104.first checkedWindow104.second checkedWindow104.third n h1 (g103) c104
  have g104 : 1680 ≤ n := Nat.le_of_not_lt c104
  clear c104 g103
  by_cases c105 : n < 1696
  · exact chunk_ids3 16 1680 _ _ _ _ t105 t108 t111 t114 checkedWindow105.first checkedWindow105.second checkedWindow105.third n h1 (g104) c105
  have g105 : 1696 ≤ n := Nat.le_of_not_lt c105
  clear c105 g104
  by_cases c106 : n < 1712
  · exact chunk_ids3 16 1696 _ _ _ _ t106 t109 t112 t115 checkedWindow106.first checkedWindow106.second checkedWindow106.third n h1 (g105) c106
  have g106 : 1712 ≤ n := Nat.le_of_not_lt c106
  clear c106 g105
  by_cases c107 : n < 1728
  · exact chunk_ids3 16 1712 _ _ _ _ t107 t110 t113 t116 checkedWindow107.first checkedWindow107.second checkedWindow107.third n h1 (g106) c107
  have g107 : 1728 ≤ n := Nat.le_of_not_lt c107
  clear c107 g106
  by_cases c108 : n < 1744
  · exact chunk_ids3 16 1728 _ _ _ _ t108 t111 t114 t117 checkedWindow108.first checkedWindow108.second checkedWindow108.third n h1 (g107) c108
  have g108 : 1744 ≤ n := Nat.le_of_not_lt c108
  clear c108 g107
  by_cases c109 : n < 1760
  · exact chunk_ids3 16 1744 _ _ _ _ t109 t112 t115 t118 checkedWindow109.first checkedWindow109.second checkedWindow109.third n h1 (g108) c109
  have g109 : 1760 ≤ n := Nat.le_of_not_lt c109
  clear c109 g108
  by_cases c110 : n < 1776
  · exact chunk_ids3 16 1760 _ _ _ _ t110 t113 t116 t119 checkedWindow110.first checkedWindow110.second checkedWindow110.third n h1 (g109) c110
  have g110 : 1776 ≤ n := Nat.le_of_not_lt c110
  clear c110 g109
  by_cases c111 : n < 1792
  · exact chunk_ids3 16 1776 _ _ _ _ t111 t114 t117 t120 checkedWindow111.first checkedWindow111.second checkedWindow111.third n h1 (g110) c111
  have g111 : 1792 ≤ n := Nat.le_of_not_lt c111
  clear c111 g110
  by_cases c112 : n < 1808
  · exact chunk_ids3 16 1792 _ _ _ _ t112 t115 t118 t121 checkedWindow112.first checkedWindow112.second checkedWindow112.third n h1 (g111) c112
  have g112 : 1808 ≤ n := Nat.le_of_not_lt c112
  clear c112 g111
  by_cases c113 : n < 1824
  · exact chunk_ids3 16 1808 _ _ _ _ t113 t116 t119 t122 checkedWindow113.first checkedWindow113.second checkedWindow113.third n h1 (g112) c113
  have g113 : 1824 ≤ n := Nat.le_of_not_lt c113
  clear c113 g112
  by_cases c114 : n < 1840
  · exact chunk_ids3 16 1824 _ _ _ _ t114 t117 t120 t123 checkedWindow114.first checkedWindow114.second checkedWindow114.third n h1 (g113) c114
  have g114 : 1840 ≤ n := Nat.le_of_not_lt c114
  clear c114 g113
  by_cases c115 : n < 1856
  · exact chunk_ids3 16 1840 _ _ _ _ t115 t118 t121 t124 checkedWindow115.first checkedWindow115.second checkedWindow115.third n h1 (g114) c115
  have g115 : 1856 ≤ n := Nat.le_of_not_lt c115
  clear c115 g114
  by_cases c116 : n < 1872
  · exact chunk_ids3 16 1856 _ _ _ _ t116 t119 t122 t125 checkedWindow116.first checkedWindow116.second checkedWindow116.third n h1 (g115) c116
  have g116 : 1872 ≤ n := Nat.le_of_not_lt c116
  clear c116 g115
  by_cases c117 : n < 1888
  · exact chunk_ids3 16 1872 _ _ _ _ t117 t120 t123 t126 checkedWindow117.first checkedWindow117.second checkedWindow117.third n h1 (g116) c117
  have g117 : 1888 ≤ n := Nat.le_of_not_lt c117
  clear c117 g116
  by_cases c118 : n < 1904
  · exact chunk_ids3 16 1888 _ _ _ _ t118 t121 t124 t127 checkedWindow118.first checkedWindow118.second checkedWindow118.third n h1 (g117) c118
  have g118 : 1904 ≤ n := Nat.le_of_not_lt c118
  clear c118 g117
  by_cases c119 : n < 1920
  · exact chunk_ids3 16 1904 _ _ _ _ t119 t122 t125 t128 checkedWindow119.first checkedWindow119.second checkedWindow119.third n h1 (g118) c119
  have g119 : 1920 ≤ n := Nat.le_of_not_lt c119
  clear c119 g118
  by_cases c120 : n < 1936
  · exact chunk_ids3 16 1920 _ _ _ _ t120 t123 t126 t129 checkedWindow120.first checkedWindow120.second checkedWindow120.third n h1 (g119) c120
  have g120 : 1936 ≤ n := Nat.le_of_not_lt c120
  clear c120 g119
  by_cases c121 : n < 1952
  · exact chunk_ids3 16 1936 _ _ _ _ t121 t124 t127 t130 checkedWindow121.first checkedWindow121.second checkedWindow121.third n h1 (g120) c121
  have g121 : 1952 ≤ n := Nat.le_of_not_lt c121
  clear c121 g120
  by_cases c122 : n < 1968
  · exact chunk_ids3 16 1952 _ _ _ _ t122 t125 t128 t131 checkedWindow122.first checkedWindow122.second checkedWindow122.third n h1 (g121) c122
  have g122 : 1968 ≤ n := Nat.le_of_not_lt c122
  clear c122 g121
  by_cases c123 : n < 1984
  · exact chunk_ids3 16 1968 _ _ _ _ t123 t126 t129 t132 checkedWindow123.first checkedWindow123.second checkedWindow123.third n h1 (g122) c123
  have g123 : 1984 ≤ n := Nat.le_of_not_lt c123
  clear c123 g122
  by_cases c124 : n < 2000
  · exact chunk_ids3 16 1984 _ _ _ _ t124 t127 t130 t133 checkedWindow124.first checkedWindow124.second checkedWindow124.third n h1 (g123) c124
  have g124 : 2000 ≤ n := Nat.le_of_not_lt c124
  clear c124 g123
  by_cases c125 : n < 2016
  · exact chunk_ids3 16 2000 _ _ _ _ t125 t128 t131 t134 checkedWindow125.first checkedWindow125.second checkedWindow125.third n h1 (g124) c125
  have g125 : 2016 ≤ n := Nat.le_of_not_lt c125
  clear c125 g124
  by_cases c126 : n < 2032
  · exact chunk_ids3 16 2016 _ _ _ _ t126 t129 t132 t135 checkedWindow126.first checkedWindow126.second checkedWindow126.third n h1 (g125) c126
  have g126 : 2032 ≤ n := Nat.le_of_not_lt c126
  clear c126 g125
  by_cases c127 : n < 2048
  · exact chunk_ids3 16 2032 _ _ _ _ t127 t130 t133 t136 checkedWindow127.first checkedWindow127.second checkedWindow127.third n h1 (g126) c127
  have g127 : 2048 ≤ n := Nat.le_of_not_lt c127
  clear c127 g126
  by_cases c128 : n < 2064
  · exact chunk_ids3 16 2048 _ _ _ _ t128 t131 t134 t137 checkedWindow128.first checkedWindow128.second checkedWindow128.third n h1 (g127) c128
  have g128 : 2064 ≤ n := Nat.le_of_not_lt c128
  clear c128 g127
  by_cases c129 : n < 2080
  · exact chunk_ids3 16 2064 _ _ _ _ t129 t132 t135 t138 checkedWindow129.first checkedWindow129.second checkedWindow129.third n h1 (g128) c129
  have g129 : 2080 ≤ n := Nat.le_of_not_lt c129
  clear c129 g128
  by_cases c130 : n < 2096
  · exact chunk_ids3 16 2080 _ _ _ _ t130 t133 t136 t139 checkedWindow130.first checkedWindow130.second checkedWindow130.third n h1 (g129) c130
  have g130 : 2096 ≤ n := Nat.le_of_not_lt c130
  clear c130 g129
  by_cases c131 : n < 2112
  · exact chunk_ids3 16 2096 _ _ _ _ t131 t134 t137 t140 checkedWindow131.first checkedWindow131.second checkedWindow131.third n h1 (g130) c131
  have g131 : 2112 ≤ n := Nat.le_of_not_lt c131
  clear c131 g130
  by_cases c132 : n < 2128
  · exact chunk_ids3 16 2112 _ _ _ _ t132 t135 t138 t141 checkedWindow132.first checkedWindow132.second checkedWindow132.third n h1 (g131) c132
  have g132 : 2128 ≤ n := Nat.le_of_not_lt c132
  clear c132 g131
  by_cases c133 : n < 2144
  · exact chunk_ids3 16 2128 _ _ _ _ t133 t136 t139 t142 checkedWindow133.first checkedWindow133.second checkedWindow133.third n h1 (g132) c133
  have g133 : 2144 ≤ n := Nat.le_of_not_lt c133
  clear c133 g132
  by_cases c134 : n < 2160
  · exact chunk_ids3 16 2144 _ _ _ _ t134 t137 t140 t143 checkedWindow134.first checkedWindow134.second checkedWindow134.third n h1 (g133) c134
  have g134 : 2160 ≤ n := Nat.le_of_not_lt c134
  clear c134 g133
  by_cases c135 : n < 2176
  · exact chunk_ids3 16 2160 _ _ _ _ t135 t138 t141 t144 checkedWindow135.first checkedWindow135.second checkedWindow135.third n h1 (g134) c135
  have g135 : 2176 ≤ n := Nat.le_of_not_lt c135
  clear c135 g134
  by_cases c136 : n < 2192
  · exact chunk_ids3 16 2176 _ _ _ _ t136 t139 t142 t145 checkedWindow136.first checkedWindow136.second checkedWindow136.third n h1 (g135) c136
  have g136 : 2192 ≤ n := Nat.le_of_not_lt c136
  clear c136 g135
  by_cases c137 : n < 2208
  · exact chunk_ids3 16 2192 _ _ _ _ t137 t140 t143 t146 checkedWindow137.first checkedWindow137.second checkedWindow137.third n h1 (g136) c137
  have g137 : 2208 ≤ n := Nat.le_of_not_lt c137
  clear c137 g136
  by_cases c138 : n < 2224
  · exact chunk_ids3 16 2208 _ _ _ _ t138 t141 t144 t147 checkedWindow138.first checkedWindow138.second checkedWindow138.third n h1 (g137) c138
  have g138 : 2224 ≤ n := Nat.le_of_not_lt c138
  clear c138 g137
  by_cases c139 : n < 2240
  · exact chunk_ids3 16 2224 _ _ _ _ t139 t142 t145 t148 checkedWindow139.first checkedWindow139.second checkedWindow139.third n h1 (g138) c139
  have g139 : 2240 ≤ n := Nat.le_of_not_lt c139
  clear c139 g138
  by_cases c140 : n < 2256
  · exact chunk_ids3 16 2240 _ _ _ _ t140 t143 t146 t149 checkedWindow140.first checkedWindow140.second checkedWindow140.third n h1 (g139) c140
  have g140 : 2256 ≤ n := Nat.le_of_not_lt c140
  clear c140 g139
  by_cases c141 : n < 2272
  · exact chunk_ids3 16 2256 _ _ _ _ t141 t144 t147 t150 checkedWindow141.first checkedWindow141.second checkedWindow141.third n h1 (g140) c141
  have g141 : 2272 ≤ n := Nat.le_of_not_lt c141
  clear c141 g140
  by_cases c142 : n < 2288
  · exact chunk_ids3 16 2272 _ _ _ _ t142 t145 t148 t151 checkedWindow142.first checkedWindow142.second checkedWindow142.third n h1 (g141) c142
  have g142 : 2288 ≤ n := Nat.le_of_not_lt c142
  clear c142 g141
  by_cases c143 : n < 2304
  · exact chunk_ids3 16 2288 _ _ _ _ t143 t146 t149 t152 checkedWindow143.first checkedWindow143.second checkedWindow143.third n h1 (g142) c143
  have g143 : 2304 ≤ n := Nat.le_of_not_lt c143
  clear c143 g142
  by_cases c144 : n < 2320
  · exact chunk_ids3 16 2304 _ _ _ _ t144 t147 t150 t153 checkedWindow144.first checkedWindow144.second checkedWindow144.third n h1 (g143) c144
  have g144 : 2320 ≤ n := Nat.le_of_not_lt c144
  clear c144 g143
  by_cases c145 : n < 2336
  · exact chunk_ids3 16 2320 _ _ _ _ t145 t148 t151 t154 checkedWindow145.first checkedWindow145.second checkedWindow145.third n h1 (g144) c145
  have g145 : 2336 ≤ n := Nat.le_of_not_lt c145
  clear c145 g144
  by_cases c146 : n < 2352
  · exact chunk_ids3 16 2336 _ _ _ _ t146 t149 t152 t155 checkedWindow146.first checkedWindow146.second checkedWindow146.third n h1 (g145) c146
  have g146 : 2352 ≤ n := Nat.le_of_not_lt c146
  clear c146 g145
  by_cases c147 : n < 2368
  · exact chunk_ids3 16 2352 _ _ _ _ t147 t150 t153 t156 checkedWindow147.first checkedWindow147.second checkedWindow147.third n h1 (g146) c147
  have g147 : 2368 ≤ n := Nat.le_of_not_lt c147
  clear c147 g146
  by_cases c148 : n < 2384
  · exact chunk_ids3 16 2368 _ _ _ _ t148 t151 t154 t157 checkedWindow148.first checkedWindow148.second checkedWindow148.third n h1 (g147) c148
  have g148 : 2384 ≤ n := Nat.le_of_not_lt c148
  clear c148 g147
  by_cases c149 : n < 2400
  · exact chunk_ids3 16 2384 _ _ _ _ t149 t152 t155 t158 checkedWindow149.first checkedWindow149.second checkedWindow149.third n h1 (g148) c149
  have g149 : 2400 ≤ n := Nat.le_of_not_lt c149
  clear c149 g148
  by_cases c150 : n < 2416
  · exact chunk_ids3 16 2400 _ _ _ _ t150 t153 t156 t159 checkedWindow150.first checkedWindow150.second checkedWindow150.third n h1 (g149) c150
  have g150 : 2416 ≤ n := Nat.le_of_not_lt c150
  clear c150 g149
  by_cases c151 : n < 2432
  · exact chunk_ids3 16 2416 _ _ _ _ t151 t154 t157 t160 checkedWindow151.first checkedWindow151.second checkedWindow151.third n h1 (g150) c151
  have g151 : 2432 ≤ n := Nat.le_of_not_lt c151
  clear c151 g150
  by_cases c152 : n < 2448
  · exact chunk_ids3 16 2432 _ _ _ _ t152 t155 t158 t161 checkedWindow152.first checkedWindow152.second checkedWindow152.third n h1 (g151) c152
  have g152 : 2448 ≤ n := Nat.le_of_not_lt c152
  clear c152 g151
  by_cases c153 : n < 2464
  · exact chunk_ids3 16 2448 _ _ _ _ t153 t156 t159 t162 checkedWindow153.first checkedWindow153.second checkedWindow153.third n h1 (g152) c153
  have g153 : 2464 ≤ n := Nat.le_of_not_lt c153
  clear c153 g152
  by_cases c154 : n < 2480
  · exact chunk_ids3 16 2464 _ _ _ _ t154 t157 t160 t163 checkedWindow154.first checkedWindow154.second checkedWindow154.third n h1 (g153) c154
  have g154 : 2480 ≤ n := Nat.le_of_not_lt c154
  clear c154 g153
  by_cases c155 : n < 2496
  · exact chunk_ids3 16 2480 _ _ _ _ t155 t158 t161 t164 checkedWindow155.first checkedWindow155.second checkedWindow155.third n h1 (g154) c155
  have g155 : 2496 ≤ n := Nat.le_of_not_lt c155
  clear c155 g154
  by_cases c156 : n < 2512
  · exact chunk_ids3 16 2496 _ _ _ _ t156 t159 t162 t165 checkedWindow156.first checkedWindow156.second checkedWindow156.third n h1 (g155) c156
  have g156 : 2512 ≤ n := Nat.le_of_not_lt c156
  clear c156 g155
  by_cases c157 : n < 2528
  · exact chunk_ids3 16 2512 _ _ _ _ t157 t160 t163 t166 checkedWindow157.first checkedWindow157.second checkedWindow157.third n h1 (g156) c157
  have g157 : 2528 ≤ n := Nat.le_of_not_lt c157
  clear c157 g156
  by_cases c158 : n < 2544
  · exact chunk_ids3 16 2528 _ _ _ _ t158 t161 t164 t167 checkedWindow158.first checkedWindow158.second checkedWindow158.third n h1 (g157) c158
  have g158 : 2544 ≤ n := Nat.le_of_not_lt c158
  clear c158 g157
  by_cases c159 : n < 2560
  · exact chunk_ids3 16 2544 _ _ _ _ t159 t162 t165 t168 checkedWindow159.first checkedWindow159.second checkedWindow159.third n h1 (g158) c159
  have g159 : 2560 ≤ n := Nat.le_of_not_lt c159
  clear c159 g158
  by_cases c160 : n < 2576
  · exact chunk_ids3 16 2560 _ _ _ _ t160 t163 t166 t169 checkedWindow160.first checkedWindow160.second checkedWindow160.third n h1 (g159) c160
  have g160 : 2576 ≤ n := Nat.le_of_not_lt c160
  clear c160 g159
  by_cases c161 : n < 2592
  · exact chunk_ids3 16 2576 _ _ _ _ t161 t164 t167 t170 checkedWindow161.first checkedWindow161.second checkedWindow161.third n h1 (g160) c161
  have g161 : 2592 ≤ n := Nat.le_of_not_lt c161
  clear c161 g160
  by_cases c162 : n < 2608
  · exact chunk_ids3 16 2592 _ _ _ _ t162 t165 t168 t171 checkedWindow162.first checkedWindow162.second checkedWindow162.third n h1 (g161) c162
  have g162 : 2608 ≤ n := Nat.le_of_not_lt c162
  clear c162 g161
  by_cases c163 : n < 2624
  · exact chunk_ids3 16 2608 _ _ _ _ t163 t166 t169 t172 checkedWindow163.first checkedWindow163.second checkedWindow163.third n h1 (g162) c163
  have g163 : 2624 ≤ n := Nat.le_of_not_lt c163
  clear c163 g162
  by_cases c164 : n < 2640
  · exact chunk_ids3 16 2624 _ _ _ _ t164 t167 t170 t173 checkedWindow164.first checkedWindow164.second checkedWindow164.third n h1 (g163) c164
  have g164 : 2640 ≤ n := Nat.le_of_not_lt c164
  clear c164 g163
  by_cases c165 : n < 2656
  · exact chunk_ids3 16 2640 _ _ _ _ t165 t168 t171 t174 checkedWindow165.first checkedWindow165.second checkedWindow165.third n h1 (g164) c165
  have g165 : 2656 ≤ n := Nat.le_of_not_lt c165
  clear c165 g164
  by_cases c166 : n < 2672
  · exact chunk_ids3 16 2656 _ _ _ _ t166 t169 t172 t175 checkedWindow166.first checkedWindow166.second checkedWindow166.third n h1 (g165) c166
  have g166 : 2672 ≤ n := Nat.le_of_not_lt c166
  clear c166 g165
  by_cases c167 : n < 2688
  · exact chunk_ids3 16 2672 _ _ _ _ t167 t170 t173 t176 checkedWindow167.first checkedWindow167.second checkedWindow167.third n h1 (g166) c167
  have g167 : 2688 ≤ n := Nat.le_of_not_lt c167
  clear c167 g166
  by_cases c168 : n < 2704
  · exact chunk_ids3 16 2688 _ _ _ _ t168 t171 t174 t177 checkedWindow168.first checkedWindow168.second checkedWindow168.third n h1 (g167) c168
  have g168 : 2704 ≤ n := Nat.le_of_not_lt c168
  clear c168 g167
  by_cases c169 : n < 2720
  · exact chunk_ids3 16 2704 _ _ _ _ t169 t172 t175 t178 checkedWindow169.first checkedWindow169.second checkedWindow169.third n h1 (g168) c169
  have g169 : 2720 ≤ n := Nat.le_of_not_lt c169
  clear c169 g168
  by_cases c170 : n < 2736
  · exact chunk_ids3 16 2720 _ _ _ _ t170 t173 t176 t179 checkedWindow170.first checkedWindow170.second checkedWindow170.third n h1 (g169) c170
  have g170 : 2736 ≤ n := Nat.le_of_not_lt c170
  clear c170 g169
  by_cases c171 : n < 2752
  · exact chunk_ids3 16 2736 _ _ _ _ t171 t174 t177 t180 checkedWindow171.first checkedWindow171.second checkedWindow171.third n h1 (g170) c171
  have g171 : 2752 ≤ n := Nat.le_of_not_lt c171
  clear c171 g170
  by_cases c172 : n < 2768
  · exact chunk_ids3 16 2752 _ _ _ _ t172 t175 t178 t181 checkedWindow172.first checkedWindow172.second checkedWindow172.third n h1 (g171) c172
  have g172 : 2768 ≤ n := Nat.le_of_not_lt c172
  clear c172 g171
  by_cases c173 : n < 2784
  · exact chunk_ids3 16 2768 _ _ _ _ t173 t176 t179 t182 checkedWindow173.first checkedWindow173.second checkedWindow173.third n h1 (g172) c173
  have g173 : 2784 ≤ n := Nat.le_of_not_lt c173
  clear c173 g172
  by_cases c174 : n < 2800
  · exact chunk_ids3 16 2784 _ _ _ _ t174 t177 t180 t183 checkedWindow174.first checkedWindow174.second checkedWindow174.third n h1 (g173) c174
  have g174 : 2800 ≤ n := Nat.le_of_not_lt c174
  clear c174 g173
  by_cases c175 : n < 2816
  · exact chunk_ids3 16 2800 _ _ _ _ t175 t178 t181 t184 checkedWindow175.first checkedWindow175.second checkedWindow175.third n h1 (g174) c175
  have g175 : 2816 ≤ n := Nat.le_of_not_lt c175
  clear c175 g174
  by_cases c176 : n < 2832
  · exact chunk_ids3 16 2816 _ _ _ _ t176 t179 t182 t185 checkedWindow176.first checkedWindow176.second checkedWindow176.third n h1 (g175) c176
  have g176 : 2832 ≤ n := Nat.le_of_not_lt c176
  clear c176 g175
  by_cases c177 : n < 2848
  · exact chunk_ids3 16 2832 _ _ _ _ t177 t180 t183 t186 checkedWindow177.first checkedWindow177.second checkedWindow177.third n h1 (g176) c177
  have g177 : 2848 ≤ n := Nat.le_of_not_lt c177
  clear c177 g176
  by_cases c178 : n < 2864
  · exact chunk_ids3 16 2848 _ _ _ _ t178 t181 t184 t187 checkedWindow178.first checkedWindow178.second checkedWindow178.third n h1 (g177) c178
  have g178 : 2864 ≤ n := Nat.le_of_not_lt c178
  clear c178 g177
  by_cases c179 : n < 2880
  · exact chunk_ids3 16 2864 _ _ _ _ t179 t182 t185 t188 checkedWindow179.first checkedWindow179.second checkedWindow179.third n h1 (g178) c179
  have g179 : 2880 ≤ n := Nat.le_of_not_lt c179
  clear c179 g178
  by_cases c180 : n < 2896
  · exact chunk_ids3 16 2880 _ _ _ _ t180 t183 t186 t189 checkedWindow180.first checkedWindow180.second checkedWindow180.third n h1 (g179) c180
  have g180 : 2896 ≤ n := Nat.le_of_not_lt c180
  clear c180 g179
  by_cases c181 : n < 2912
  · exact chunk_ids3 16 2896 _ _ _ _ t181 t184 t187 t190 checkedWindow181.first checkedWindow181.second checkedWindow181.third n h1 (g180) c181
  have g181 : 2912 ≤ n := Nat.le_of_not_lt c181
  clear c181 g180
  by_cases c182 : n < 2928
  · exact chunk_ids3 16 2912 _ _ _ _ t182 t185 t188 t191 checkedWindow182.first checkedWindow182.second checkedWindow182.third n h1 (g181) c182
  have g182 : 2928 ≤ n := Nat.le_of_not_lt c182
  clear c182 g181
  by_cases c183 : n < 2944
  · exact chunk_ids3 16 2928 _ _ _ _ t183 t186 t189 t192 checkedWindow183.first checkedWindow183.second checkedWindow183.third n h1 (g182) c183
  have g183 : 2944 ≤ n := Nat.le_of_not_lt c183
  clear c183 g182
  by_cases c184 : n < 2960
  · exact chunk_ids3 16 2944 _ _ _ _ t184 t187 t190 t193 checkedWindow184.first checkedWindow184.second checkedWindow184.third n h1 (g183) c184
  have g184 : 2960 ≤ n := Nat.le_of_not_lt c184
  clear c184 g183
  by_cases c185 : n < 2976
  · exact chunk_ids3 16 2960 _ _ _ _ t185 t188 t191 t194 checkedWindow185.first checkedWindow185.second checkedWindow185.third n h1 (g184) c185
  have g185 : 2976 ≤ n := Nat.le_of_not_lt c185
  clear c185 g184
  by_cases c186 : n < 2992
  · exact chunk_ids3 16 2976 _ _ _ _ t186 t189 t192 t195 checkedWindow186.first checkedWindow186.second checkedWindow186.third n h1 (g185) c186
  have g186 : 2992 ≤ n := Nat.le_of_not_lt c186
  clear c186 g185
  by_cases c187 : n < 3008
  · exact chunk_ids3 16 2992 _ _ _ _ t187 t190 t193 t196 checkedWindow187.first checkedWindow187.second checkedWindow187.third n h1 (g186) c187
  have g187 : 3008 ≤ n := Nat.le_of_not_lt c187
  clear c187 g186
  by_cases c188 : n < 3024
  · exact chunk_ids3 16 3008 _ _ _ _ t188 t191 t194 t197 checkedWindow188.first checkedWindow188.second checkedWindow188.third n h1 (g187) c188
  have g188 : 3024 ≤ n := Nat.le_of_not_lt c188
  clear c188 g187
  by_cases c189 : n < 3040
  · exact chunk_ids3 16 3024 _ _ _ _ t189 t192 t195 t198 checkedWindow189.first checkedWindow189.second checkedWindow189.third n h1 (g188) c189
  have g189 : 3040 ≤ n := Nat.le_of_not_lt c189
  clear c189 g188
  by_cases c190 : n < 3056
  · exact chunk_ids3 16 3040 _ _ _ _ t190 t193 t196 t199 checkedWindow190.first checkedWindow190.second checkedWindow190.third n h1 (g189) c190
  have g190 : 3056 ≤ n := Nat.le_of_not_lt c190
  clear c190 g189
  by_cases c191 : n < 3072
  · exact chunk_ids3 16 3056 _ _ _ _ t191 t194 t197 t200 checkedWindow191.first checkedWindow191.second checkedWindow191.third n h1 (g190) c191
  have g191 : 3072 ≤ n := Nat.le_of_not_lt c191
  clear c191 g190
  by_cases c192 : n < 3088
  · exact chunk_ids3 16 3072 _ _ _ _ t192 t195 t198 t201 checkedWindow192.first checkedWindow192.second checkedWindow192.third n h1 (g191) c192
  have g192 : 3088 ≤ n := Nat.le_of_not_lt c192
  clear c192 g191
  by_cases c193 : n < 3104
  · exact chunk_ids3 16 3088 _ _ _ _ t193 t196 t199 t202 checkedWindow193.first checkedWindow193.second checkedWindow193.third n h1 (g192) c193
  have g193 : 3104 ≤ n := Nat.le_of_not_lt c193
  clear c193 g192
  by_cases c194 : n < 3120
  · exact chunk_ids3 16 3104 _ _ _ _ t194 t197 t200 t203 checkedWindow194.first checkedWindow194.second checkedWindow194.third n h1 (g193) c194
  have g194 : 3120 ≤ n := Nat.le_of_not_lt c194
  clear c194 g193
  by_cases c195 : n < 3136
  · exact chunk_ids3 16 3120 _ _ _ _ t195 t198 t201 t204 checkedWindow195.first checkedWindow195.second checkedWindow195.third n h1 (g194) c195
  have g195 : 3136 ≤ n := Nat.le_of_not_lt c195
  clear c195 g194
  by_cases c196 : n < 3152
  · exact chunk_ids3 16 3136 _ _ _ _ t196 t199 t202 t205 checkedWindow196.first checkedWindow196.second checkedWindow196.third n h1 (g195) c196
  have g196 : 3152 ≤ n := Nat.le_of_not_lt c196
  clear c196 g195
  by_cases c197 : n < 3168
  · exact chunk_ids3 16 3152 _ _ _ _ t197 t200 t203 t206 checkedWindow197.first checkedWindow197.second checkedWindow197.third n h1 (g196) c197
  have g197 : 3168 ≤ n := Nat.le_of_not_lt c197
  clear c197 g196
  by_cases c198 : n < 3184
  · exact chunk_ids3 16 3168 _ _ _ _ t198 t201 t204 t207 checkedWindow198.first checkedWindow198.second checkedWindow198.third n h1 (g197) c198
  have g198 : 3184 ≤ n := Nat.le_of_not_lt c198
  clear c198 g197
  by_cases c199 : n < 3200
  · exact chunk_ids3 16 3184 _ _ _ _ t199 t202 t205 t208 checkedWindow199.first checkedWindow199.second checkedWindow199.third n h1 (g198) c199
  have g199 : 3200 ≤ n := Nat.le_of_not_lt c199
  clear c199 g198
  by_cases c200 : n < 3216
  · exact chunk_ids3 16 3200 _ _ _ _ t200 t203 t206 t209 checkedWindow200.first checkedWindow200.second checkedWindow200.third n h1 (g199) c200
  have g200 : 3216 ≤ n := Nat.le_of_not_lt c200
  clear c200 g199
  by_cases c201 : n < 3232
  · exact chunk_ids3 16 3216 _ _ _ _ t201 t204 t207 t210 checkedWindow201.first checkedWindow201.second checkedWindow201.third n h1 (g200) c201
  have g201 : 3232 ≤ n := Nat.le_of_not_lt c201
  clear c201 g200
  by_cases c202 : n < 3248
  · exact chunk_ids3 16 3232 _ _ _ _ t202 t205 t208 t211 checkedWindow202.first checkedWindow202.second checkedWindow202.third n h1 (g201) c202
  have g202 : 3248 ≤ n := Nat.le_of_not_lt c202
  clear c202 g201
  by_cases c203 : n < 3264
  · exact chunk_ids3 16 3248 _ _ _ _ t203 t206 t209 t212 checkedWindow203.first checkedWindow203.second checkedWindow203.third n h1 (g202) c203
  have g203 : 3264 ≤ n := Nat.le_of_not_lt c203
  clear c203 g202
  by_cases c204 : n < 3280
  · exact chunk_ids3 16 3264 _ _ _ _ t204 t207 t210 t213 checkedWindow204.first checkedWindow204.second checkedWindow204.third n h1 (g203) c204
  have g204 : 3280 ≤ n := Nat.le_of_not_lt c204
  clear c204 g203
  by_cases c205 : n < 3296
  · exact chunk_ids3 16 3280 _ _ _ _ t205 t208 t211 t214 checkedWindow205.first checkedWindow205.second checkedWindow205.third n h1 (g204) c205
  have g205 : 3296 ≤ n := Nat.le_of_not_lt c205
  clear c205 g204
  by_cases c206 : n < 3312
  · exact chunk_ids3 16 3296 _ _ _ _ t206 t209 t212 t215 checkedWindow206.first checkedWindow206.second checkedWindow206.third n h1 (g205) c206
  have g206 : 3312 ≤ n := Nat.le_of_not_lt c206
  clear c206 g205
  by_cases c207 : n < 3328
  · exact chunk_ids3 16 3312 _ _ _ _ t207 t210 t213 t216 checkedWindow207.first checkedWindow207.second checkedWindow207.third n h1 (g206) c207
  have g207 : 3328 ≤ n := Nat.le_of_not_lt c207
  clear c207 g206
  by_cases c208 : n < 3344
  · exact chunk_ids3 16 3328 _ _ _ _ t208 t211 t214 t217 checkedWindow208.first checkedWindow208.second checkedWindow208.third n h1 (g207) c208
  have g208 : 3344 ≤ n := Nat.le_of_not_lt c208
  clear c208 g207
  by_cases c209 : n < 3360
  · exact chunk_ids3 16 3344 _ _ _ _ t209 t212 t215 t218 checkedWindow209.first checkedWindow209.second checkedWindow209.third n h1 (g208) c209
  have g209 : 3360 ≤ n := Nat.le_of_not_lt c209
  clear c209 g208
  by_cases c210 : n < 3376
  · exact chunk_ids3 16 3360 _ _ _ _ t210 t213 t216 t219 checkedWindow210.first checkedWindow210.second checkedWindow210.third n h1 (g209) c210
  have g210 : 3376 ≤ n := Nat.le_of_not_lt c210
  clear c210 g209
  by_cases c211 : n < 3392
  · exact chunk_ids3 16 3376 _ _ _ _ t211 t214 t217 t220 checkedWindow211.first checkedWindow211.second checkedWindow211.third n h1 (g210) c211
  have g211 : 3392 ≤ n := Nat.le_of_not_lt c211
  clear c211 g210
  by_cases c212 : n < 3408
  · exact chunk_ids3 16 3392 _ _ _ _ t212 t215 t218 t221 checkedWindow212.first checkedWindow212.second checkedWindow212.third n h1 (g211) c212
  have g212 : 3408 ≤ n := Nat.le_of_not_lt c212
  clear c212 g211
  by_cases c213 : n < 3424
  · exact chunk_ids3 16 3408 _ _ _ _ t213 t216 t219 t222 checkedWindow213.first checkedWindow213.second checkedWindow213.third n h1 (g212) c213
  have g213 : 3424 ≤ n := Nat.le_of_not_lt c213
  clear c213 g212
  by_cases c214 : n < 3440
  · exact chunk_ids3 16 3424 _ _ _ _ t214 t217 t220 t223 checkedWindow214.first checkedWindow214.second checkedWindow214.third n h1 (g213) c214
  have g214 : 3440 ≤ n := Nat.le_of_not_lt c214
  clear c214 g213
  by_cases c215 : n < 3456
  · exact chunk_ids3 16 3440 _ _ _ _ t215 t218 t221 t224 checkedWindow215.first checkedWindow215.second checkedWindow215.third n h1 (g214) c215
  have g215 : 3456 ≤ n := Nat.le_of_not_lt c215
  clear c215 g214
  by_cases c216 : n < 3472
  · exact chunk_ids3 16 3456 _ _ _ _ t216 t219 t222 t225 checkedWindow216.first checkedWindow216.second checkedWindow216.third n h1 (g215) c216
  have g216 : 3472 ≤ n := Nat.le_of_not_lt c216
  clear c216 g215
  by_cases c217 : n < 3488
  · exact chunk_ids3 16 3472 _ _ _ _ t217 t220 t223 t226 checkedWindow217.first checkedWindow217.second checkedWindow217.third n h1 (g216) c217
  have g217 : 3488 ≤ n := Nat.le_of_not_lt c217
  clear c217 g216
  by_cases c218 : n < 3504
  · exact chunk_ids3 16 3488 _ _ _ _ t218 t221 t224 t227 checkedWindow218.first checkedWindow218.second checkedWindow218.third n h1 (g217) c218
  have g218 : 3504 ≤ n := Nat.le_of_not_lt c218
  clear c218 g217
  by_cases c219 : n < 3520
  · exact chunk_ids3 16 3504 _ _ _ _ t219 t222 t225 t228 checkedWindow219.first checkedWindow219.second checkedWindow219.third n h1 (g218) c219
  have g219 : 3520 ≤ n := Nat.le_of_not_lt c219
  clear c219 g218
  by_cases c220 : n < 3536
  · exact chunk_ids3 16 3520 _ _ _ _ t220 t223 t226 t229 checkedWindow220.first checkedWindow220.second checkedWindow220.third n h1 (g219) c220
  have g220 : 3536 ≤ n := Nat.le_of_not_lt c220
  clear c220 g219
  by_cases c221 : n < 3552
  · exact chunk_ids3 16 3536 _ _ _ _ t221 t224 t227 t230 checkedWindow221.first checkedWindow221.second checkedWindow221.third n h1 (g220) c221
  have g221 : 3552 ≤ n := Nat.le_of_not_lt c221
  clear c221 g220
  by_cases c222 : n < 3568
  · exact chunk_ids3 16 3552 _ _ _ _ t222 t225 t228 t231 checkedWindow222.first checkedWindow222.second checkedWindow222.third n h1 (g221) c222
  have g222 : 3568 ≤ n := Nat.le_of_not_lt c222
  clear c222 g221
  by_cases c223 : n < 3584
  · exact chunk_ids3 16 3568 _ _ _ _ t223 t226 t229 t232 checkedWindow223.first checkedWindow223.second checkedWindow223.third n h1 (g222) c223
  have g223 : 3584 ≤ n := Nat.le_of_not_lt c223
  clear c223 g222
  by_cases c224 : n < 3600
  · exact chunk_ids3 16 3584 _ _ _ _ t224 t227 t230 t233 checkedWindow224.first checkedWindow224.second checkedWindow224.third n h1 (g223) c224
  have g224 : 3600 ≤ n := Nat.le_of_not_lt c224
  clear c224 g223
  by_cases c225 : n < 3616
  · exact chunk_ids3 16 3600 _ _ _ _ t225 t228 t231 t234 checkedWindow225.first checkedWindow225.second checkedWindow225.third n h1 (g224) c225
  have g225 : 3616 ≤ n := Nat.le_of_not_lt c225
  clear c225 g224
  by_cases c226 : n < 3632
  · exact chunk_ids3 16 3616 _ _ _ _ t226 t229 t232 t235 checkedWindow226.first checkedWindow226.second checkedWindow226.third n h1 (g225) c226
  have g226 : 3632 ≤ n := Nat.le_of_not_lt c226
  clear c226 g225
  by_cases c227 : n < 3648
  · exact chunk_ids3 16 3632 _ _ _ _ t227 t230 t233 t236 checkedWindow227.first checkedWindow227.second checkedWindow227.third n h1 (g226) c227
  have g227 : 3648 ≤ n := Nat.le_of_not_lt c227
  clear c227 g226
  by_cases c228 : n < 3664
  · exact chunk_ids3 16 3648 _ _ _ _ t228 t231 t234 t237 checkedWindow228.first checkedWindow228.second checkedWindow228.third n h1 (g227) c228
  have g228 : 3664 ≤ n := Nat.le_of_not_lt c228
  clear c228 g227
  by_cases c229 : n < 3680
  · exact chunk_ids3 16 3664 _ _ _ _ t229 t232 t235 t238 checkedWindow229.first checkedWindow229.second checkedWindow229.third n h1 (g228) c229
  have g229 : 3680 ≤ n := Nat.le_of_not_lt c229
  clear c229 g228
  by_cases c230 : n < 3696
  · exact chunk_ids3 16 3680 _ _ _ _ t230 t233 t236 t239 checkedWindow230.first checkedWindow230.second checkedWindow230.third n h1 (g229) c230
  have g230 : 3696 ≤ n := Nat.le_of_not_lt c230
  clear c230 g229
  by_cases c231 : n < 3712
  · exact chunk_ids3 16 3696 _ _ _ _ t231 t234 t237 t240 checkedWindow231.first checkedWindow231.second checkedWindow231.third n h1 (g230) c231
  have g231 : 3712 ≤ n := Nat.le_of_not_lt c231
  clear c231 g230
  by_cases c232 : n < 3728
  · exact chunk_ids3 16 3712 _ _ _ _ t232 t235 t238 t241 checkedWindow232.first checkedWindow232.second checkedWindow232.third n h1 (g231) c232
  have g232 : 3728 ≤ n := Nat.le_of_not_lt c232
  clear c232 g231
  by_cases c233 : n < 3744
  · exact chunk_ids3 16 3728 _ _ _ _ t233 t236 t239 t242 checkedWindow233.first checkedWindow233.second checkedWindow233.third n h1 (g232) c233
  have g233 : 3744 ≤ n := Nat.le_of_not_lt c233
  clear c233 g232
  by_cases c234 : n < 3760
  · exact chunk_ids3 16 3744 _ _ _ _ t234 t237 t240 t243 checkedWindow234.first checkedWindow234.second checkedWindow234.third n h1 (g233) c234
  have g234 : 3760 ≤ n := Nat.le_of_not_lt c234
  clear c234 g233
  by_cases c235 : n < 3776
  · exact chunk_ids3 16 3760 _ _ _ _ t235 t238 t241 t244 checkedWindow235.first checkedWindow235.second checkedWindow235.third n h1 (g234) c235
  have g235 : 3776 ≤ n := Nat.le_of_not_lt c235
  clear c235 g234
  exact chunk_ids3 16 3776 _ _ _ _ t236 t239 t242 t245 checkedWindow236.first checkedWindow236.second checkedWindow236.third n h1 (g235) h2

def s0 : S3 := iter3 12 3488 c218.1

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma st_s0 : st 3500 = s0 := by
  have h := st_add 12 3488
  rw [t218] at h
  exact h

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
def mG4 : {n : ℕ // n = cachedTriangle.1 ^^^ (active144.1 ||| active100.1 ||| active28.1 ||| active44.1)} := ⟨_, by conv => rhs; whnf⟩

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
def mN4 : {n : ℕ // n = cachedTriangle.1 ^^^ (readers (cachedTriangle.1 ^^^ mG4.1) &&& cachedTriangle.1)} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def mN144 : {n : ℕ // n = cachedTriangle.1 ^^^ (readers (cachedTriangle.1 ^^^ mG144.1) &&& cachedTriangle.1)} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def mN100 : {n : ℕ // n = cachedTriangle.1 ^^^ (readers (cachedTriangle.1 ^^^ mG100.1) &&& cachedTriangle.1)} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def mN28 : {n : ℕ // n = cachedTriangle.1 ^^^ (readers (cachedTriangle.1 ^^^ mG28.1) &&& cachedTriangle.1)} := ⟨_, by conv => rhs; whnf⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def mN44 : {n : ℕ // n = cachedTriangle.1 ^^^ (readers (cachedTriangle.1 ^^^ mG44.1) &&& cachedTriangle.1)} := ⟨_, by conv => rhs; whnf⟩

/-- Compare two trajectories from the nearest certified checkpoints, using at most 30 updates for either endpoint. -/
def maskWindow (d ra rb ta tb M : ℕ) (sa sb : S3) : Prop :=
  ∀ j < d, ((iter3 (ra+j) ta sa).g ^^^ (iter3 (rb+j) tb sb).g) &&& M = 0

lemma window_sound (d ra rb ta tb M : ℕ) (sa sb : S3) (ha : st ta = sa) (hb : st tb = sb)
    (h : maskWindow d ra rb ta tb M sa sb) (j : ℕ) (hj : j < d) :
    (G (ta+(ra+j)) ^^^ G (tb+(rb+j))) &&& M = 0 := by
  rw [G_iter ta (ra+j) sa ha, G_iter tb (rb+j) sb hb]
  exact h j hj

set_option maxRecDepth 1000000 in
def period4_0 : maskWindow 16 12 0 3488 3504 mG4.1 c218.1 c219.1 := by
  unfold maskWindow
  decide +kernel

set_option maxRecDepth 1000000 in
def period4_16 : maskWindow 16 12 0 3504 3520 mG4.1 c219.1 c220.1 := by
  unfold maskWindow
  decide +kernel

set_option maxRecDepth 1000000 in
def period4_32 : maskWindow 16 12 0 3520 3536 mG4.1 c220.1 c221.1 := by
  unfold maskWindow
  decide +kernel

set_option maxRecDepth 1000000 in
def period4_48 : maskWindow 16 12 0 3536 3552 mG4.1 c221.1 c222.1 := by
  unfold maskWindow
  decide +kernel

set_option maxRecDepth 1000000 in
def period4_64 : maskWindow 16 12 0 3552 3568 mG4.1 c222.1 c223.1 := by
  unfold maskWindow
  decide +kernel

set_option maxRecDepth 1000000 in
def period4_80 : maskWindow 16 12 0 3568 3584 mG4.1 c223.1 c224.1 := by
  unfold maskWindow
  decide +kernel

set_option maxRecDepth 1000000 in
def period4_96 : maskWindow 16 12 0 3584 3600 mG4.1 c224.1 c225.1 := by
  unfold maskWindow
  decide +kernel

set_option maxRecDepth 1000000 in
def period4_112 : maskWindow 16 12 0 3600 3616 mG4.1 c225.1 c226.1 := by
  unfold maskWindow
  decide +kernel

set_option maxRecDepth 1000000 in
def period4_128 : maskWindow 16 12 0 3616 3632 mG4.1 c226.1 c227.1 := by
  unfold maskWindow
  decide +kernel

set_option maxRecDepth 1000000 in
def period4_144 : maskWindow 16 12 0 3632 3648 mG4.1 c227.1 c228.1 := by
  unfold maskWindow
  decide +kernel

set_option maxRecDepth 1000000 in
def period4_160 : maskWindow 16 12 0 3648 3664 mG4.1 c228.1 c229.1 := by
  unfold maskWindow
  decide +kernel

set_option maxRecDepth 1000000 in
def period4_176 : maskWindow 16 12 0 3664 3680 mG4.1 c229.1 c230.1 := by
  unfold maskWindow
  decide +kernel

set_option maxRecDepth 1000000 in
def period4_192 : maskWindow 16 12 0 3680 3696 mG4.1 c230.1 c231.1 := by
  unfold maskWindow
  decide +kernel

set_option maxRecDepth 1000000 in
def period4_208 : maskWindow 16 12 0 3696 3712 mG4.1 c231.1 c232.1 := by
  unfold maskWindow
  decide +kernel

set_option maxRecDepth 1000000 in
def period4_224 : maskWindow 16 12 0 3712 3728 mG4.1 c232.1 c233.1 := by
  unfold maskWindow
  decide +kernel

set_option maxRecDepth 1000000 in
def period4_240 : maskWindow 16 12 0 3728 3744 mG4.1 c233.1 c234.1 := by
  unfold maskWindow
  decide +kernel

set_option maxRecDepth 1000000 in
def period4_256 : maskWindow 16 12 0 3744 3760 mG4.1 c234.1 c235.1 := by
  unfold maskWindow
  decide +kernel

set_option maxRecDepth 1000000 in
def period4_272 : maskWindow 16 12 0 3760 3776 mG4.1 c235.1 c236.1 := by
  unfold maskWindow
  decide +kernel

set_option maxRecDepth 1000000 in
def period4_288 : maskWindow 1 12 0 3776 3792 mG4.1 c236.1 c237.1 := by
  unfold maskWindow
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma allp4 (k : ℕ) (hk : k < 289) : ((iter3 k 3500 s0).g ^^^ (iter3 (k+4) 3500 s0).g) &&& mG4.1 = 0 := by
  rw [← G_iter 3500 k s0 st_s0, ← G_iter 3500 (k+4) s0 st_s0]
  by_cases bound0 : k < 16
  · have he := window_sound 16 12 0 3488 3504 mG4.1 _ _ t218 t219 period4_0 (k-0) (by omega)
    have ha : 3488+(12+(k-0)) = 3500+k := by omega
    have hb : 3504+(0+(k-0)) = 3500+(k+4) := by omega
    rwa [ha, hb] at he
  by_cases bound16 : k < 32
  · have he := window_sound 16 12 0 3504 3520 mG4.1 _ _ t219 t220 period4_16 (k-16) (by omega)
    have ha : 3504+(12+(k-16)) = 3500+k := by omega
    have hb : 3520+(0+(k-16)) = 3500+(k+4) := by omega
    rwa [ha, hb] at he
  by_cases bound32 : k < 48
  · have he := window_sound 16 12 0 3520 3536 mG4.1 _ _ t220 t221 period4_32 (k-32) (by omega)
    have ha : 3520+(12+(k-32)) = 3500+k := by omega
    have hb : 3536+(0+(k-32)) = 3500+(k+4) := by omega
    rwa [ha, hb] at he
  by_cases bound48 : k < 64
  · have he := window_sound 16 12 0 3536 3552 mG4.1 _ _ t221 t222 period4_48 (k-48) (by omega)
    have ha : 3536+(12+(k-48)) = 3500+k := by omega
    have hb : 3552+(0+(k-48)) = 3500+(k+4) := by omega
    rwa [ha, hb] at he
  by_cases bound64 : k < 80
  · have he := window_sound 16 12 0 3552 3568 mG4.1 _ _ t222 t223 period4_64 (k-64) (by omega)
    have ha : 3552+(12+(k-64)) = 3500+k := by omega
    have hb : 3568+(0+(k-64)) = 3500+(k+4) := by omega
    rwa [ha, hb] at he
  by_cases bound80 : k < 96
  · have he := window_sound 16 12 0 3568 3584 mG4.1 _ _ t223 t224 period4_80 (k-80) (by omega)
    have ha : 3568+(12+(k-80)) = 3500+k := by omega
    have hb : 3584+(0+(k-80)) = 3500+(k+4) := by omega
    rwa [ha, hb] at he
  by_cases bound96 : k < 112
  · have he := window_sound 16 12 0 3584 3600 mG4.1 _ _ t224 t225 period4_96 (k-96) (by omega)
    have ha : 3584+(12+(k-96)) = 3500+k := by omega
    have hb : 3600+(0+(k-96)) = 3500+(k+4) := by omega
    rwa [ha, hb] at he
  by_cases bound112 : k < 128
  · have he := window_sound 16 12 0 3600 3616 mG4.1 _ _ t225 t226 period4_112 (k-112) (by omega)
    have ha : 3600+(12+(k-112)) = 3500+k := by omega
    have hb : 3616+(0+(k-112)) = 3500+(k+4) := by omega
    rwa [ha, hb] at he
  by_cases bound128 : k < 144
  · have he := window_sound 16 12 0 3616 3632 mG4.1 _ _ t226 t227 period4_128 (k-128) (by omega)
    have ha : 3616+(12+(k-128)) = 3500+k := by omega
    have hb : 3632+(0+(k-128)) = 3500+(k+4) := by omega
    rwa [ha, hb] at he
  by_cases bound144 : k < 160
  · have he := window_sound 16 12 0 3632 3648 mG4.1 _ _ t227 t228 period4_144 (k-144) (by omega)
    have ha : 3632+(12+(k-144)) = 3500+k := by omega
    have hb : 3648+(0+(k-144)) = 3500+(k+4) := by omega
    rwa [ha, hb] at he
  by_cases bound160 : k < 176
  · have he := window_sound 16 12 0 3648 3664 mG4.1 _ _ t228 t229 period4_160 (k-160) (by omega)
    have ha : 3648+(12+(k-160)) = 3500+k := by omega
    have hb : 3664+(0+(k-160)) = 3500+(k+4) := by omega
    rwa [ha, hb] at he
  by_cases bound176 : k < 192
  · have he := window_sound 16 12 0 3664 3680 mG4.1 _ _ t229 t230 period4_176 (k-176) (by omega)
    have ha : 3664+(12+(k-176)) = 3500+k := by omega
    have hb : 3680+(0+(k-176)) = 3500+(k+4) := by omega
    rwa [ha, hb] at he
  by_cases bound192 : k < 208
  · have he := window_sound 16 12 0 3680 3696 mG4.1 _ _ t230 t231 period4_192 (k-192) (by omega)
    have ha : 3680+(12+(k-192)) = 3500+k := by omega
    have hb : 3696+(0+(k-192)) = 3500+(k+4) := by omega
    rwa [ha, hb] at he
  by_cases bound208 : k < 224
  · have he := window_sound 16 12 0 3696 3712 mG4.1 _ _ t231 t232 period4_208 (k-208) (by omega)
    have ha : 3696+(12+(k-208)) = 3500+k := by omega
    have hb : 3712+(0+(k-208)) = 3500+(k+4) := by omega
    rwa [ha, hb] at he
  by_cases bound224 : k < 240
  · have he := window_sound 16 12 0 3712 3728 mG4.1 _ _ t232 t233 period4_224 (k-224) (by omega)
    have ha : 3712+(12+(k-224)) = 3500+k := by omega
    have hb : 3728+(0+(k-224)) = 3500+(k+4) := by omega
    rwa [ha, hb] at he
  by_cases bound240 : k < 256
  · have he := window_sound 16 12 0 3728 3744 mG4.1 _ _ t233 t234 period4_240 (k-240) (by omega)
    have ha : 3728+(12+(k-240)) = 3500+k := by omega
    have hb : 3744+(0+(k-240)) = 3500+(k+4) := by omega
    rwa [ha, hb] at he
  by_cases bound256 : k < 272
  · have he := window_sound 16 12 0 3744 3760 mG4.1 _ _ t234 t235 period4_256 (k-256) (by omega)
    have ha : 3744+(12+(k-256)) = 3500+k := by omega
    have hb : 3760+(0+(k-256)) = 3500+(k+4) := by omega
    rwa [ha, hb] at he
  by_cases bound272 : k < 288
  · have he := window_sound 16 12 0 3760 3776 mG4.1 _ _ t235 t236 period4_272 (k-272) (by omega)
    have ha : 3760+(12+(k-272)) = 3500+k := by omega
    have hb : 3776+(0+(k-272)) = 3500+(k+4) := by omega
    rwa [ha, hb] at he
  have he := window_sound 1 12 0 3776 3792 mG4.1 _ _ t236 t237 period4_288 (k-288) (by omega)
  have ha : 3776+(12+(k-288)) = 3500+k := by omega
  have hb : 3792+(0+(k-288)) = 3500+(k+4) := by omega
  rwa [ha, hb] at he

set_option maxRecDepth 1000000 in
def period144_0 : maskWindow 16 12 12 3488 3632 mG144.1 c218.1 c227.1 := by
  unfold maskWindow
  decide +kernel

set_option maxRecDepth 1000000 in
def period144_16 : maskWindow 16 12 12 3504 3648 mG144.1 c219.1 c228.1 := by
  unfold maskWindow
  decide +kernel

set_option maxRecDepth 1000000 in
def period144_32 : maskWindow 16 12 12 3520 3664 mG144.1 c220.1 c229.1 := by
  unfold maskWindow
  decide +kernel

set_option maxRecDepth 1000000 in
def period144_48 : maskWindow 16 12 12 3536 3680 mG144.1 c221.1 c230.1 := by
  unfold maskWindow
  decide +kernel

set_option maxRecDepth 1000000 in
def period144_64 : maskWindow 16 12 12 3552 3696 mG144.1 c222.1 c231.1 := by
  unfold maskWindow
  decide +kernel

set_option maxRecDepth 1000000 in
def period144_80 : maskWindow 16 12 12 3568 3712 mG144.1 c223.1 c232.1 := by
  unfold maskWindow
  decide +kernel

set_option maxRecDepth 1000000 in
def period144_96 : maskWindow 16 12 12 3584 3728 mG144.1 c224.1 c233.1 := by
  unfold maskWindow
  decide +kernel

set_option maxRecDepth 1000000 in
def period144_112 : maskWindow 16 12 12 3600 3744 mG144.1 c225.1 c234.1 := by
  unfold maskWindow
  decide +kernel

set_option maxRecDepth 1000000 in
def period144_128 : maskWindow 16 12 12 3616 3760 mG144.1 c226.1 c235.1 := by
  unfold maskWindow
  decide +kernel

set_option maxRecDepth 1000000 in
def period144_144 : maskWindow 5 12 12 3632 3776 mG144.1 c227.1 c236.1 := by
  unfold maskWindow
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma allp144 (k : ℕ) (hk : k < 149) : ((iter3 k 3500 s0).g ^^^ (iter3 (k+144) 3500 s0).g) &&& mG144.1 = 0 := by
  rw [← G_iter 3500 k s0 st_s0, ← G_iter 3500 (k+144) s0 st_s0]
  by_cases bound0 : k < 16
  · have he := window_sound 16 12 12 3488 3632 mG144.1 _ _ t218 t227 period144_0 (k-0) (by omega)
    have ha : 3488+(12+(k-0)) = 3500+k := by omega
    have hb : 3632+(12+(k-0)) = 3500+(k+144) := by omega
    rwa [ha, hb] at he
  by_cases bound16 : k < 32
  · have he := window_sound 16 12 12 3504 3648 mG144.1 _ _ t219 t228 period144_16 (k-16) (by omega)
    have ha : 3504+(12+(k-16)) = 3500+k := by omega
    have hb : 3648+(12+(k-16)) = 3500+(k+144) := by omega
    rwa [ha, hb] at he
  by_cases bound32 : k < 48
  · have he := window_sound 16 12 12 3520 3664 mG144.1 _ _ t220 t229 period144_32 (k-32) (by omega)
    have ha : 3520+(12+(k-32)) = 3500+k := by omega
    have hb : 3664+(12+(k-32)) = 3500+(k+144) := by omega
    rwa [ha, hb] at he
  by_cases bound48 : k < 64
  · have he := window_sound 16 12 12 3536 3680 mG144.1 _ _ t221 t230 period144_48 (k-48) (by omega)
    have ha : 3536+(12+(k-48)) = 3500+k := by omega
    have hb : 3680+(12+(k-48)) = 3500+(k+144) := by omega
    rwa [ha, hb] at he
  by_cases bound64 : k < 80
  · have he := window_sound 16 12 12 3552 3696 mG144.1 _ _ t222 t231 period144_64 (k-64) (by omega)
    have ha : 3552+(12+(k-64)) = 3500+k := by omega
    have hb : 3696+(12+(k-64)) = 3500+(k+144) := by omega
    rwa [ha, hb] at he
  by_cases bound80 : k < 96
  · have he := window_sound 16 12 12 3568 3712 mG144.1 _ _ t223 t232 period144_80 (k-80) (by omega)
    have ha : 3568+(12+(k-80)) = 3500+k := by omega
    have hb : 3712+(12+(k-80)) = 3500+(k+144) := by omega
    rwa [ha, hb] at he
  by_cases bound96 : k < 112
  · have he := window_sound 16 12 12 3584 3728 mG144.1 _ _ t224 t233 period144_96 (k-96) (by omega)
    have ha : 3584+(12+(k-96)) = 3500+k := by omega
    have hb : 3728+(12+(k-96)) = 3500+(k+144) := by omega
    rwa [ha, hb] at he
  by_cases bound112 : k < 128
  · have he := window_sound 16 12 12 3600 3744 mG144.1 _ _ t225 t234 period144_112 (k-112) (by omega)
    have ha : 3600+(12+(k-112)) = 3500+k := by omega
    have hb : 3744+(12+(k-112)) = 3500+(k+144) := by omega
    rwa [ha, hb] at he
  by_cases bound128 : k < 144
  · have he := window_sound 16 12 12 3616 3760 mG144.1 _ _ t226 t235 period144_128 (k-128) (by omega)
    have ha : 3616+(12+(k-128)) = 3500+k := by omega
    have hb : 3760+(12+(k-128)) = 3500+(k+144) := by omega
    rwa [ha, hb] at he
  have he := window_sound 5 12 12 3632 3776 mG144.1 _ _ t227 t236 period144_144 (k-144) (by omega)
  have ha : 3632+(12+(k-144)) = 3500+k := by omega
  have hb : 3776+(12+(k-144)) = 3500+(k+144) := by omega
  rwa [ha, hb] at he

set_option maxRecDepth 1000000 in
def period100_0 : maskWindow 16 12 0 3488 3600 mG100.1 c218.1 c225.1 := by
  unfold maskWindow
  decide +kernel

set_option maxRecDepth 1000000 in
def period100_16 : maskWindow 16 12 0 3504 3616 mG100.1 c219.1 c226.1 := by
  unfold maskWindow
  decide +kernel

set_option maxRecDepth 1000000 in
def period100_32 : maskWindow 16 12 0 3520 3632 mG100.1 c220.1 c227.1 := by
  unfold maskWindow
  decide +kernel

set_option maxRecDepth 1000000 in
def period100_48 : maskWindow 16 12 0 3536 3648 mG100.1 c221.1 c228.1 := by
  unfold maskWindow
  decide +kernel

set_option maxRecDepth 1000000 in
def period100_64 : maskWindow 16 12 0 3552 3664 mG100.1 c222.1 c229.1 := by
  unfold maskWindow
  decide +kernel

set_option maxRecDepth 1000000 in
def period100_80 : maskWindow 16 12 0 3568 3680 mG100.1 c223.1 c230.1 := by
  unfold maskWindow
  decide +kernel

set_option maxRecDepth 1000000 in
def period100_96 : maskWindow 16 12 0 3584 3696 mG100.1 c224.1 c231.1 := by
  unfold maskWindow
  decide +kernel

set_option maxRecDepth 1000000 in
def period100_112 : maskWindow 16 12 0 3600 3712 mG100.1 c225.1 c232.1 := by
  unfold maskWindow
  decide +kernel

set_option maxRecDepth 1000000 in
def period100_128 : maskWindow 16 12 0 3616 3728 mG100.1 c226.1 c233.1 := by
  unfold maskWindow
  decide +kernel

set_option maxRecDepth 1000000 in
def period100_144 : maskWindow 16 12 0 3632 3744 mG100.1 c227.1 c234.1 := by
  unfold maskWindow
  decide +kernel

set_option maxRecDepth 1000000 in
def period100_160 : maskWindow 16 12 0 3648 3760 mG100.1 c228.1 c235.1 := by
  unfold maskWindow
  decide +kernel

set_option maxRecDepth 1000000 in
def period100_176 : maskWindow 16 12 0 3664 3776 mG100.1 c229.1 c236.1 := by
  unfold maskWindow
  decide +kernel

set_option maxRecDepth 1000000 in
def period100_192 : maskWindow 1 12 0 3680 3792 mG100.1 c230.1 c237.1 := by
  unfold maskWindow
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma allp100 (k : ℕ) (hk : k < 193) : ((iter3 k 3500 s0).g ^^^ (iter3 (k+100) 3500 s0).g) &&& mG100.1 = 0 := by
  rw [← G_iter 3500 k s0 st_s0, ← G_iter 3500 (k+100) s0 st_s0]
  by_cases bound0 : k < 16
  · have he := window_sound 16 12 0 3488 3600 mG100.1 _ _ t218 t225 period100_0 (k-0) (by omega)
    have ha : 3488+(12+(k-0)) = 3500+k := by omega
    have hb : 3600+(0+(k-0)) = 3500+(k+100) := by omega
    rwa [ha, hb] at he
  by_cases bound16 : k < 32
  · have he := window_sound 16 12 0 3504 3616 mG100.1 _ _ t219 t226 period100_16 (k-16) (by omega)
    have ha : 3504+(12+(k-16)) = 3500+k := by omega
    have hb : 3616+(0+(k-16)) = 3500+(k+100) := by omega
    rwa [ha, hb] at he
  by_cases bound32 : k < 48
  · have he := window_sound 16 12 0 3520 3632 mG100.1 _ _ t220 t227 period100_32 (k-32) (by omega)
    have ha : 3520+(12+(k-32)) = 3500+k := by omega
    have hb : 3632+(0+(k-32)) = 3500+(k+100) := by omega
    rwa [ha, hb] at he
  by_cases bound48 : k < 64
  · have he := window_sound 16 12 0 3536 3648 mG100.1 _ _ t221 t228 period100_48 (k-48) (by omega)
    have ha : 3536+(12+(k-48)) = 3500+k := by omega
    have hb : 3648+(0+(k-48)) = 3500+(k+100) := by omega
    rwa [ha, hb] at he
  by_cases bound64 : k < 80
  · have he := window_sound 16 12 0 3552 3664 mG100.1 _ _ t222 t229 period100_64 (k-64) (by omega)
    have ha : 3552+(12+(k-64)) = 3500+k := by omega
    have hb : 3664+(0+(k-64)) = 3500+(k+100) := by omega
    rwa [ha, hb] at he
  by_cases bound80 : k < 96
  · have he := window_sound 16 12 0 3568 3680 mG100.1 _ _ t223 t230 period100_80 (k-80) (by omega)
    have ha : 3568+(12+(k-80)) = 3500+k := by omega
    have hb : 3680+(0+(k-80)) = 3500+(k+100) := by omega
    rwa [ha, hb] at he
  by_cases bound96 : k < 112
  · have he := window_sound 16 12 0 3584 3696 mG100.1 _ _ t224 t231 period100_96 (k-96) (by omega)
    have ha : 3584+(12+(k-96)) = 3500+k := by omega
    have hb : 3696+(0+(k-96)) = 3500+(k+100) := by omega
    rwa [ha, hb] at he
  by_cases bound112 : k < 128
  · have he := window_sound 16 12 0 3600 3712 mG100.1 _ _ t225 t232 period100_112 (k-112) (by omega)
    have ha : 3600+(12+(k-112)) = 3500+k := by omega
    have hb : 3712+(0+(k-112)) = 3500+(k+100) := by omega
    rwa [ha, hb] at he
  by_cases bound128 : k < 144
  · have he := window_sound 16 12 0 3616 3728 mG100.1 _ _ t226 t233 period100_128 (k-128) (by omega)
    have ha : 3616+(12+(k-128)) = 3500+k := by omega
    have hb : 3728+(0+(k-128)) = 3500+(k+100) := by omega
    rwa [ha, hb] at he
  by_cases bound144 : k < 160
  · have he := window_sound 16 12 0 3632 3744 mG100.1 _ _ t227 t234 period100_144 (k-144) (by omega)
    have ha : 3632+(12+(k-144)) = 3500+k := by omega
    have hb : 3744+(0+(k-144)) = 3500+(k+100) := by omega
    rwa [ha, hb] at he
  by_cases bound160 : k < 176
  · have he := window_sound 16 12 0 3648 3760 mG100.1 _ _ t228 t235 period100_160 (k-160) (by omega)
    have ha : 3648+(12+(k-160)) = 3500+k := by omega
    have hb : 3760+(0+(k-160)) = 3500+(k+100) := by omega
    rwa [ha, hb] at he
  by_cases bound176 : k < 192
  · have he := window_sound 16 12 0 3664 3776 mG100.1 _ _ t229 t236 period100_176 (k-176) (by omega)
    have ha : 3664+(12+(k-176)) = 3500+k := by omega
    have hb : 3776+(0+(k-176)) = 3500+(k+100) := by omega
    rwa [ha, hb] at he
  have he := window_sound 1 12 0 3680 3792 mG100.1 _ _ t230 t237 period100_192 (k-192) (by omega)
  have ha : 3680+(12+(k-192)) = 3500+k := by omega
  have hb : 3792+(0+(k-192)) = 3500+(k+100) := by omega
  rwa [ha, hb] at he

set_option maxRecDepth 1000000 in
def period28_0 : maskWindow 16 12 8 3488 3520 mG28.1 c218.1 c220.1 := by
  unfold maskWindow
  decide +kernel

set_option maxRecDepth 1000000 in
def period28_16 : maskWindow 16 12 8 3504 3536 mG28.1 c219.1 c221.1 := by
  unfold maskWindow
  decide +kernel

set_option maxRecDepth 1000000 in
def period28_32 : maskWindow 16 12 8 3520 3552 mG28.1 c220.1 c222.1 := by
  unfold maskWindow
  decide +kernel

set_option maxRecDepth 1000000 in
def period28_48 : maskWindow 16 12 8 3536 3568 mG28.1 c221.1 c223.1 := by
  unfold maskWindow
  decide +kernel

set_option maxRecDepth 1000000 in
def period28_64 : maskWindow 16 12 8 3552 3584 mG28.1 c222.1 c224.1 := by
  unfold maskWindow
  decide +kernel

set_option maxRecDepth 1000000 in
def period28_80 : maskWindow 16 12 8 3568 3600 mG28.1 c223.1 c225.1 := by
  unfold maskWindow
  decide +kernel

set_option maxRecDepth 1000000 in
def period28_96 : maskWindow 16 12 8 3584 3616 mG28.1 c224.1 c226.1 := by
  unfold maskWindow
  decide +kernel

set_option maxRecDepth 1000000 in
def period28_112 : maskWindow 16 12 8 3600 3632 mG28.1 c225.1 c227.1 := by
  unfold maskWindow
  decide +kernel

set_option maxRecDepth 1000000 in
def period28_128 : maskWindow 16 12 8 3616 3648 mG28.1 c226.1 c228.1 := by
  unfold maskWindow
  decide +kernel

set_option maxRecDepth 1000000 in
def period28_144 : maskWindow 16 12 8 3632 3664 mG28.1 c227.1 c229.1 := by
  unfold maskWindow
  decide +kernel

set_option maxRecDepth 1000000 in
def period28_160 : maskWindow 16 12 8 3648 3680 mG28.1 c228.1 c230.1 := by
  unfold maskWindow
  decide +kernel

set_option maxRecDepth 1000000 in
def period28_176 : maskWindow 16 12 8 3664 3696 mG28.1 c229.1 c231.1 := by
  unfold maskWindow
  decide +kernel

set_option maxRecDepth 1000000 in
def period28_192 : maskWindow 16 12 8 3680 3712 mG28.1 c230.1 c232.1 := by
  unfold maskWindow
  decide +kernel

set_option maxRecDepth 1000000 in
def period28_208 : maskWindow 16 12 8 3696 3728 mG28.1 c231.1 c233.1 := by
  unfold maskWindow
  decide +kernel

set_option maxRecDepth 1000000 in
def period28_224 : maskWindow 16 12 8 3712 3744 mG28.1 c232.1 c234.1 := by
  unfold maskWindow
  decide +kernel

set_option maxRecDepth 1000000 in
def period28_240 : maskWindow 16 12 8 3728 3760 mG28.1 c233.1 c235.1 := by
  unfold maskWindow
  decide +kernel

set_option maxRecDepth 1000000 in
def period28_256 : maskWindow 9 12 8 3744 3776 mG28.1 c234.1 c236.1 := by
  unfold maskWindow
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma allp28 (k : ℕ) (hk : k < 265) : ((iter3 k 3500 s0).g ^^^ (iter3 (k+28) 3500 s0).g) &&& mG28.1 = 0 := by
  rw [← G_iter 3500 k s0 st_s0, ← G_iter 3500 (k+28) s0 st_s0]
  by_cases bound0 : k < 16
  · have he := window_sound 16 12 8 3488 3520 mG28.1 _ _ t218 t220 period28_0 (k-0) (by omega)
    have ha : 3488+(12+(k-0)) = 3500+k := by omega
    have hb : 3520+(8+(k-0)) = 3500+(k+28) := by omega
    rwa [ha, hb] at he
  by_cases bound16 : k < 32
  · have he := window_sound 16 12 8 3504 3536 mG28.1 _ _ t219 t221 period28_16 (k-16) (by omega)
    have ha : 3504+(12+(k-16)) = 3500+k := by omega
    have hb : 3536+(8+(k-16)) = 3500+(k+28) := by omega
    rwa [ha, hb] at he
  by_cases bound32 : k < 48
  · have he := window_sound 16 12 8 3520 3552 mG28.1 _ _ t220 t222 period28_32 (k-32) (by omega)
    have ha : 3520+(12+(k-32)) = 3500+k := by omega
    have hb : 3552+(8+(k-32)) = 3500+(k+28) := by omega
    rwa [ha, hb] at he
  by_cases bound48 : k < 64
  · have he := window_sound 16 12 8 3536 3568 mG28.1 _ _ t221 t223 period28_48 (k-48) (by omega)
    have ha : 3536+(12+(k-48)) = 3500+k := by omega
    have hb : 3568+(8+(k-48)) = 3500+(k+28) := by omega
    rwa [ha, hb] at he
  by_cases bound64 : k < 80
  · have he := window_sound 16 12 8 3552 3584 mG28.1 _ _ t222 t224 period28_64 (k-64) (by omega)
    have ha : 3552+(12+(k-64)) = 3500+k := by omega
    have hb : 3584+(8+(k-64)) = 3500+(k+28) := by omega
    rwa [ha, hb] at he
  by_cases bound80 : k < 96
  · have he := window_sound 16 12 8 3568 3600 mG28.1 _ _ t223 t225 period28_80 (k-80) (by omega)
    have ha : 3568+(12+(k-80)) = 3500+k := by omega
    have hb : 3600+(8+(k-80)) = 3500+(k+28) := by omega
    rwa [ha, hb] at he
  by_cases bound96 : k < 112
  · have he := window_sound 16 12 8 3584 3616 mG28.1 _ _ t224 t226 period28_96 (k-96) (by omega)
    have ha : 3584+(12+(k-96)) = 3500+k := by omega
    have hb : 3616+(8+(k-96)) = 3500+(k+28) := by omega
    rwa [ha, hb] at he
  by_cases bound112 : k < 128
  · have he := window_sound 16 12 8 3600 3632 mG28.1 _ _ t225 t227 period28_112 (k-112) (by omega)
    have ha : 3600+(12+(k-112)) = 3500+k := by omega
    have hb : 3632+(8+(k-112)) = 3500+(k+28) := by omega
    rwa [ha, hb] at he
  by_cases bound128 : k < 144
  · have he := window_sound 16 12 8 3616 3648 mG28.1 _ _ t226 t228 period28_128 (k-128) (by omega)
    have ha : 3616+(12+(k-128)) = 3500+k := by omega
    have hb : 3648+(8+(k-128)) = 3500+(k+28) := by omega
    rwa [ha, hb] at he
  by_cases bound144 : k < 160
  · have he := window_sound 16 12 8 3632 3664 mG28.1 _ _ t227 t229 period28_144 (k-144) (by omega)
    have ha : 3632+(12+(k-144)) = 3500+k := by omega
    have hb : 3664+(8+(k-144)) = 3500+(k+28) := by omega
    rwa [ha, hb] at he
  by_cases bound160 : k < 176
  · have he := window_sound 16 12 8 3648 3680 mG28.1 _ _ t228 t230 period28_160 (k-160) (by omega)
    have ha : 3648+(12+(k-160)) = 3500+k := by omega
    have hb : 3680+(8+(k-160)) = 3500+(k+28) := by omega
    rwa [ha, hb] at he
  by_cases bound176 : k < 192
  · have he := window_sound 16 12 8 3664 3696 mG28.1 _ _ t229 t231 period28_176 (k-176) (by omega)
    have ha : 3664+(12+(k-176)) = 3500+k := by omega
    have hb : 3696+(8+(k-176)) = 3500+(k+28) := by omega
    rwa [ha, hb] at he
  by_cases bound192 : k < 208
  · have he := window_sound 16 12 8 3680 3712 mG28.1 _ _ t230 t232 period28_192 (k-192) (by omega)
    have ha : 3680+(12+(k-192)) = 3500+k := by omega
    have hb : 3712+(8+(k-192)) = 3500+(k+28) := by omega
    rwa [ha, hb] at he
  by_cases bound208 : k < 224
  · have he := window_sound 16 12 8 3696 3728 mG28.1 _ _ t231 t233 period28_208 (k-208) (by omega)
    have ha : 3696+(12+(k-208)) = 3500+k := by omega
    have hb : 3728+(8+(k-208)) = 3500+(k+28) := by omega
    rwa [ha, hb] at he
  by_cases bound224 : k < 240
  · have he := window_sound 16 12 8 3712 3744 mG28.1 _ _ t232 t234 period28_224 (k-224) (by omega)
    have ha : 3712+(12+(k-224)) = 3500+k := by omega
    have hb : 3744+(8+(k-224)) = 3500+(k+28) := by omega
    rwa [ha, hb] at he
  by_cases bound240 : k < 256
  · have he := window_sound 16 12 8 3728 3760 mG28.1 _ _ t233 t235 period28_240 (k-240) (by omega)
    have ha : 3728+(12+(k-240)) = 3500+k := by omega
    have hb : 3760+(8+(k-240)) = 3500+(k+28) := by omega
    rwa [ha, hb] at he
  have he := window_sound 9 12 8 3744 3776 mG28.1 _ _ t234 t236 period28_256 (k-256) (by omega)
  have ha : 3744+(12+(k-256)) = 3500+k := by omega
  have hb : 3776+(8+(k-256)) = 3500+(k+28) := by omega
  rwa [ha, hb] at he

set_option maxRecDepth 1000000 in
def period44_0 : maskWindow 16 12 8 3488 3536 mG44.1 c218.1 c221.1 := by
  unfold maskWindow
  decide +kernel

set_option maxRecDepth 1000000 in
def period44_16 : maskWindow 16 12 8 3504 3552 mG44.1 c219.1 c222.1 := by
  unfold maskWindow
  decide +kernel

set_option maxRecDepth 1000000 in
def period44_32 : maskWindow 16 12 8 3520 3568 mG44.1 c220.1 c223.1 := by
  unfold maskWindow
  decide +kernel

set_option maxRecDepth 1000000 in
def period44_48 : maskWindow 16 12 8 3536 3584 mG44.1 c221.1 c224.1 := by
  unfold maskWindow
  decide +kernel

set_option maxRecDepth 1000000 in
def period44_64 : maskWindow 16 12 8 3552 3600 mG44.1 c222.1 c225.1 := by
  unfold maskWindow
  decide +kernel

set_option maxRecDepth 1000000 in
def period44_80 : maskWindow 16 12 8 3568 3616 mG44.1 c223.1 c226.1 := by
  unfold maskWindow
  decide +kernel

set_option maxRecDepth 1000000 in
def period44_96 : maskWindow 16 12 8 3584 3632 mG44.1 c224.1 c227.1 := by
  unfold maskWindow
  decide +kernel

set_option maxRecDepth 1000000 in
def period44_112 : maskWindow 16 12 8 3600 3648 mG44.1 c225.1 c228.1 := by
  unfold maskWindow
  decide +kernel

set_option maxRecDepth 1000000 in
def period44_128 : maskWindow 16 12 8 3616 3664 mG44.1 c226.1 c229.1 := by
  unfold maskWindow
  decide +kernel

set_option maxRecDepth 1000000 in
def period44_144 : maskWindow 16 12 8 3632 3680 mG44.1 c227.1 c230.1 := by
  unfold maskWindow
  decide +kernel

set_option maxRecDepth 1000000 in
def period44_160 : maskWindow 16 12 8 3648 3696 mG44.1 c228.1 c231.1 := by
  unfold maskWindow
  decide +kernel

set_option maxRecDepth 1000000 in
def period44_176 : maskWindow 16 12 8 3664 3712 mG44.1 c229.1 c232.1 := by
  unfold maskWindow
  decide +kernel

set_option maxRecDepth 1000000 in
def period44_192 : maskWindow 16 12 8 3680 3728 mG44.1 c230.1 c233.1 := by
  unfold maskWindow
  decide +kernel

set_option maxRecDepth 1000000 in
def period44_208 : maskWindow 16 12 8 3696 3744 mG44.1 c231.1 c234.1 := by
  unfold maskWindow
  decide +kernel

set_option maxRecDepth 1000000 in
def period44_224 : maskWindow 16 12 8 3712 3760 mG44.1 c232.1 c235.1 := by
  unfold maskWindow
  decide +kernel

set_option maxRecDepth 1000000 in
def period44_240 : maskWindow 9 12 8 3728 3776 mG44.1 c233.1 c236.1 := by
  unfold maskWindow
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
lemma allp44 (k : ℕ) (hk : k < 249) : ((iter3 k 3500 s0).g ^^^ (iter3 (k+44) 3500 s0).g) &&& mG44.1 = 0 := by
  rw [← G_iter 3500 k s0 st_s0, ← G_iter 3500 (k+44) s0 st_s0]
  by_cases bound0 : k < 16
  · have he := window_sound 16 12 8 3488 3536 mG44.1 _ _ t218 t221 period44_0 (k-0) (by omega)
    have ha : 3488+(12+(k-0)) = 3500+k := by omega
    have hb : 3536+(8+(k-0)) = 3500+(k+44) := by omega
    rwa [ha, hb] at he
  by_cases bound16 : k < 32
  · have he := window_sound 16 12 8 3504 3552 mG44.1 _ _ t219 t222 period44_16 (k-16) (by omega)
    have ha : 3504+(12+(k-16)) = 3500+k := by omega
    have hb : 3552+(8+(k-16)) = 3500+(k+44) := by omega
    rwa [ha, hb] at he
  by_cases bound32 : k < 48
  · have he := window_sound 16 12 8 3520 3568 mG44.1 _ _ t220 t223 period44_32 (k-32) (by omega)
    have ha : 3520+(12+(k-32)) = 3500+k := by omega
    have hb : 3568+(8+(k-32)) = 3500+(k+44) := by omega
    rwa [ha, hb] at he
  by_cases bound48 : k < 64
  · have he := window_sound 16 12 8 3536 3584 mG44.1 _ _ t221 t224 period44_48 (k-48) (by omega)
    have ha : 3536+(12+(k-48)) = 3500+k := by omega
    have hb : 3584+(8+(k-48)) = 3500+(k+44) := by omega
    rwa [ha, hb] at he
  by_cases bound64 : k < 80
  · have he := window_sound 16 12 8 3552 3600 mG44.1 _ _ t222 t225 period44_64 (k-64) (by omega)
    have ha : 3552+(12+(k-64)) = 3500+k := by omega
    have hb : 3600+(8+(k-64)) = 3500+(k+44) := by omega
    rwa [ha, hb] at he
  by_cases bound80 : k < 96
  · have he := window_sound 16 12 8 3568 3616 mG44.1 _ _ t223 t226 period44_80 (k-80) (by omega)
    have ha : 3568+(12+(k-80)) = 3500+k := by omega
    have hb : 3616+(8+(k-80)) = 3500+(k+44) := by omega
    rwa [ha, hb] at he
  by_cases bound96 : k < 112
  · have he := window_sound 16 12 8 3584 3632 mG44.1 _ _ t224 t227 period44_96 (k-96) (by omega)
    have ha : 3584+(12+(k-96)) = 3500+k := by omega
    have hb : 3632+(8+(k-96)) = 3500+(k+44) := by omega
    rwa [ha, hb] at he
  by_cases bound112 : k < 128
  · have he := window_sound 16 12 8 3600 3648 mG44.1 _ _ t225 t228 period44_112 (k-112) (by omega)
    have ha : 3600+(12+(k-112)) = 3500+k := by omega
    have hb : 3648+(8+(k-112)) = 3500+(k+44) := by omega
    rwa [ha, hb] at he
  by_cases bound128 : k < 144
  · have he := window_sound 16 12 8 3616 3664 mG44.1 _ _ t226 t229 period44_128 (k-128) (by omega)
    have ha : 3616+(12+(k-128)) = 3500+k := by omega
    have hb : 3664+(8+(k-128)) = 3500+(k+44) := by omega
    rwa [ha, hb] at he
  by_cases bound144 : k < 160
  · have he := window_sound 16 12 8 3632 3680 mG44.1 _ _ t227 t230 period44_144 (k-144) (by omega)
    have ha : 3632+(12+(k-144)) = 3500+k := by omega
    have hb : 3680+(8+(k-144)) = 3500+(k+44) := by omega
    rwa [ha, hb] at he
  by_cases bound160 : k < 176
  · have he := window_sound 16 12 8 3648 3696 mG44.1 _ _ t228 t231 period44_160 (k-160) (by omega)
    have ha : 3648+(12+(k-160)) = 3500+k := by omega
    have hb : 3696+(8+(k-160)) = 3500+(k+44) := by omega
    rwa [ha, hb] at he
  by_cases bound176 : k < 192
  · have he := window_sound 16 12 8 3664 3712 mG44.1 _ _ t229 t232 period44_176 (k-176) (by omega)
    have ha : 3664+(12+(k-176)) = 3500+k := by omega
    have hb : 3712+(8+(k-176)) = 3500+(k+44) := by omega
    rwa [ha, hb] at he
  by_cases bound192 : k < 208
  · have he := window_sound 16 12 8 3680 3728 mG44.1 _ _ t230 t233 period44_192 (k-192) (by omega)
    have ha : 3680+(12+(k-192)) = 3500+k := by omega
    have hb : 3728+(8+(k-192)) = 3500+(k+44) := by omega
    rwa [ha, hb] at he
  by_cases bound208 : k < 224
  · have he := window_sound 16 12 8 3696 3744 mG44.1 _ _ t231 t234 period44_208 (k-208) (by omega)
    have ha : 3696+(12+(k-208)) = 3500+k := by omega
    have hb : 3744+(8+(k-208)) = 3500+(k+44) := by omega
    rwa [ha, hb] at he
  by_cases bound224 : k < 240
  · have he := window_sound 16 12 8 3712 3760 mG44.1 _ _ t232 t235 period44_224 (k-224) (by omega)
    have ha : 3712+(12+(k-224)) = 3500+k := by omega
    have hb : 3760+(8+(k-224)) = 3500+(k+44) := by omega
    rwa [ha, hb] at he
  have he := window_sound 9 12 8 3728 3776 mG44.1 _ _ t233 t236 period44_240 (k-240) (by omega)
  have ha : 3728+(12+(k-240)) = 3500+k := by omega
  have hb : 3776+(8+(k-240)) = 3500+(k+44) := by omega
  rwa [ha, hb] at he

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
