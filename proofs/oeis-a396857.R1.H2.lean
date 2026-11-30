import OMAReductions.R_oeis_a396857_R1

namespace TetrationDistance

structure Enclosure where
  lower : ℕ
  upper : ℕ
  scale : ℕ

 def Enclosure.valid (e : Enclosure) (n : ℕ) : Prop :=
  e.lower * 2^e.scale ≤ n ∧ n ≤ e.upper * 2^e.scale

 def exactValue (x : ℕ) : Enclosure := ⟨x,x,0⟩

 theorem valid_exact (x : ℕ) : (exactValue x).valid x := by
  simp [exactValue,Enclosure.valid]

def upperMantissa (u p : ℕ) : ℕ := if p=1 then u else u/p+1

theorem upperMantissa_spec (u p : ℕ) (hp : 0 < p) : u ≤ upperMantissa u p * p := by
  unfold upperMantissa
  split_ifs with heq
  · simp [heq]
  · have hmod := Nat.mod_lt u hp
    have hsum := Nat.mod_add_div u p
    rw [Nat.mul_comm p _] at hsum
    rw [Nat.add_mul]
    omega

 def times (x y : Enclosure) : Enclosure :=
  let hi := x.upper*y.upper
  let shift := hi.log2-128
  let power := 2^shift
  ⟨x.lower*y.lower/power, upperMantissa hi power, shift+x.scale+y.scale⟩

set_option maxRecDepth 8192 in
 theorem valid_times {x y : Enclosure} {a b : ℕ} (hx : x.valid a) (hy : y.valid b) :
    (times x y).valid (a*b) := by
  let s := (x.upper*y.upper).log2-128
  let p := 2^s
  have hp : 0 < p := by dsimp [p]; positivity
  have he : 2^(s+x.scale+y.scale) = p*2^x.scale*2^y.scale := by rw [pow_add,pow_add]
  change x.lower*y.lower/p * 2^(s+x.scale+y.scale) ≤ a*b ∧
    a*b ≤ upperMantissa (x.upper*y.upper) p * 2^(s+x.scale+y.scale)
  rw [he]
  constructor
  · calc
      _ = (x.lower*y.lower/p*p)*(2^x.scale*2^y.scale) := by ring
      _ ≤ (x.lower*y.lower)*(2^x.scale*2^y.scale) := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
      _ = (x.lower*2^x.scale)*(y.lower*2^y.scale) := by ring
      _ ≤ a*b := Nat.mul_le_mul hx.1 hy.1
  · have hquot := upperMantissa_spec (x.upper*y.upper) p hp
    calc
      _ ≤ (x.upper*2^x.scale)*(y.upper*2^y.scale) := Nat.mul_le_mul hx.2 hy.2
      _ = (x.upper*y.upper)*(2^x.scale*2^y.scale) := by ring
      _ ≤ (upperMantissa (x.upper*y.upper) p*p)*(2^x.scale*2^y.scale) := Nat.mul_le_mul_right _ hquot
      _ = _ := by ring

 def powerBoundsAux (a : ℕ) : ℕ → ℕ → Enclosure
  | 0, _ => exactValue 1
  | fuel+1, e =>
    if e=0 then exactValue 1 else
      let half := powerBoundsAux a fuel (e/2)
      let sq := times half half
      if e%2=0 then sq else times sq (exactValue a)

 def powerBounds (a e : ℕ) : Enclosure := powerBoundsAux a 68 e

 theorem valid_power_aux (a fuel e : ℕ) (size : e < 2^fuel) : (powerBoundsAux a fuel e).valid (a^e) := by
  induction fuel generalizing e with
  | zero =>
    simp only [pow_zero] at size
    have : e=0 := by omega
    subst e; simpa [powerBoundsAux] using valid_exact 1
  | succ fuel ih =>
    rw [pow_succ] at size
    rw [powerBoundsAux]
    split_ifs with hz hr
    · subst e; simpa using valid_exact 1
    · have h := ih (e/2) (by omega)
      have he : e=e/2+e/2 := by omega
      have hp : a^e=a^(e/2)*a^(e/2) := by conv_lhs => rw [he,pow_add]
      rw [hp]
      exact valid_times h h
    · have h := ih (e/2) (by omega)
      have he : a^e=(a^(e/2)*a^(e/2))*a := by
        conv_lhs => rw [show e=e/2+e/2+1 by omega,pow_succ,pow_add]
      rw [he]
      exact valid_times (valid_times h h) (valid_exact a)

 theorem valid_power (a e : ℕ) (size : e<2^68) : (powerBounds a e).valid (a^e) :=
  valid_power_aux a 68 e size

 def separated (x y : Enclosure) : Bool :=
  decide (x.scale ≤ y.scale ∧ x.upper+16777212 < y.lower*2^(min 192 (y.scale-x.scale)))

 theorem gap_of_separated {x y : Enclosure} {a b : ℕ} (hx : x.valid a) (hy : y.valid b)
    (h : separated x y = true) : a + 16777212 < b := by
  have hc : x.scale ≤ y.scale ∧ x.upper+16777212 < y.lower*2^(min 192 (y.scale-x.scale)) := of_decide_eq_true h
  have hr := Nat.pow_le_pow_right (by decide : 0 < 2) (min_le_right 192 (y.scale-x.scale))
  have hlt := hc.2.trans_le (Nat.mul_le_mul_left y.lower hr)
  have hpos : 0 < 2^x.scale := by positivity
  have hc' := Nat.mul_lt_mul_of_pos_right hlt hpos
  have hc'' : 2^(y.scale-x.scale)*2^x.scale = 2^y.scale := by rw [←pow_add, Nat.sub_add_cancel hc.1]
  rw [Nat.mul_assoc, hc'', Nat.add_mul] at hc'
  have hm : 16777212 ≤ 16777212*2^x.scale := by nlinarith
  have ha:=hx.2
  have hb:=hy.1
  omega



def brackets : List (ℕ × ℕ × ℕ) := [(2,65536,5297),
    (3,27,11),
    (3,7625597484987,316371496058),
    (4,256,80),
    (5,3125,758),
    (6,46656,9163),
    (7,823543,135607),
    (8,16777216,2376341),
    (9,387420489,48122413),
    (10,10000000000,1105747502),
    (11,285311670611,28422708555),
    (12,8916100448256,808072924335),
    (13,302875106592253,25176178504163),
    (14,11112006825558016,852979371086831),
    (15,437893890380859375,31222775265851433),
    (16,18446744073709551616,1227922129080763866)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem computed_bounds : ∀ r ∈ brackets,
    separated (powerBounds r.2.2 r.2.2) (powerBounds r.1 r.2.1) = true ∧
    separated (powerBounds r.1 r.2.1) (powerBounds (r.2.2+1) (r.2.2+1)) = true := by
  decide +kernel

theorem endpoints : ∀ r ∈ brackets, r.2.2^r.2.2+16777212 < r.1^r.2.1 ∧
    r.1^r.2.1+16777212 < (r.2.2+1)^(r.2.2+1) := by
  intro r hr
  have sizes : ∀ s ∈ brackets, s.2.1<2^68 ∧ s.2.2+1<2^68 := by decide +kernel
  have sz:=sizes r hr
  have checks:=computed_bounds r hr
  exact ⟨gap_of_separated (valid_power _ _ (by omega)) (valid_power _ _ sz.1) checks.1,
    gap_of_separated (valid_power _ _ sz.1) (valid_power _ _ sz.2) checks.2⟩

end TetrationDistance

theorem OMA.solution : OMA.R_oeis_a396857_R1.H2 := TetrationDistance.endpoints
