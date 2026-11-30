import OMAStatements.S_mo_477204
import Mathlib

namespace Conjectures.EtaRatio
open Finset
noncomputable section

def curve (x y : ℕ) : ℤ := (x:ℤ)^3 - (x:ℤ)^2 - (y:ℤ)^2 - y

def totientInverse (k : ℕ) : ℤ :=
  ∑ d ∈ k.divisors, ArithmeticFunction.moebius d * (d : ℤ)

def originalSum (n : ℕ) : ℚ :=
  ((∑ y ∈ Icc 1 n, ∑ x ∈ Icc 1 n, totientInverse (Int.gcd (curve x y) (n:ℤ)) : ℤ) : ℚ) / n

theorem periodic_sum (f : ℕ → ℤ) (p : ℕ) (h : ∀ k, f (k+p) = f k) (a : ℕ) :
    ∑ i ∈ range (a*p), f i = a * ∑ i ∈ range p, f i := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul, Nat.add_comm, sum_range_add, add_comm]
    simp_rw [show ∀ i, f (p+i) = f i by intro i; rw [Nat.add_comm, h]]
    rw [ih]
    push_cast
    ring

theorem shifted_sum (f : ℕ → ℤ) (n : ℕ) :
    ∑ i ∈ Icc 1 n, f i = ∑ i ∈ range n, f (1+i) := by
  have he : Icc 1 n = Ico 1 (n+1) := by ext i; simp
  rw [he, sum_Ico_eq_sum_range]
  simp [Nat.add_comm]

/-- Counts the solutions of the curve congruence on a complete residue square. -/
def hit (d x y : ℕ) : ℤ := if (d:ℤ) ∣ curve (1+x) (1+y) then 1 else 0

def affineCount (d : ℕ) : ℤ := ∑ y ∈ range d, ∑ x ∈ range d, hit d x y

theorem hit_x (d x y : ℕ) : hit d (x+d) y = hit d x y := by
  let u : ℤ := 1+x
  have he : curve (1+(x+d)) (1+y) = curve (1+x) (1+y) +
      d*(3*u^2+3*u*d+d^2-2*u-d) := by
    unfold curve u
    push_cast
    ring
  simp [hit, he, dvd_add_left]

theorem hit_y (d x y : ℕ) : hit d x (y+d) = hit d x y := by
  have he : curve (1+x) (1+(y+d)) = curve (1+x) (1+y) +
      d*(-2*((1:ℤ)+y)-d-1) := by
    unfold curve
    push_cast
    ring
  simp [hit, he, dvd_add_left]

theorem lift_count (d k : ℕ) :
    (∑ y ∈ range (k*d), ∑ x ∈ range (k*d), hit d x y) = (k:ℤ)^2 * affineCount d := by
  have hx (y : ℕ) : ∑ x ∈ range (k*d), hit d x y = k * ∑ x ∈ range d, hit d x y :=
    periodic_sum (fun x => hit d x y) d (fun x => hit_x d x y) k
  have hy (y : ℕ) : (∑ x ∈ range d, hit d x (y+d)) = ∑ x ∈ range d, hit d x y := by
    simp_rw [hit_y]
  simp_rw [hx]
  rw [← mul_sum, periodic_sum (fun y => ∑ x ∈ range d, hit d x y) d hy k]
  unfold affineCount
  ring

theorem weight_divisor_sum (n : ℕ) (hn : n ≠ 0) (x y : ℕ) :
    totientInverse (Int.gcd (curve (1+x) (1+y)) (n:ℤ)) =
      ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d * (d:ℤ)) * hit d x y := by
  let z := curve (1+x) (1+y)
  have hsets : (Int.gcd z (n:ℤ)).divisors = n.divisors.filter (fun d : ℕ => (d:ℤ) ∣ z) := by
    ext d
    have hcast : d ∣ z.natAbs ↔ (d:ℤ) ∣ z := by simpa using (@Int.natAbs_dvd_natAbs (d:ℤ) z)
    simp [Nat.mem_divisors, hn, Int.gcd_eq_natAbs_gcd_natAbs, Nat.dvd_gcd_iff, hcast, and_comm]
  change (∑ d ∈ (Int.gcd z (n:ℤ)).divisors, _) = _
  rw [hsets, sum_filter]
  apply sum_congr rfl
  intro d _
  by_cases hd : (d:ℤ) ∣ z <;> simp [hit, z, hd] at *

theorem divisor_formula (n : ℕ) (hn : n ≠ 0) :
    originalSum n = ((∑ d ∈ n.divisors, ArithmeticFunction.moebius d * ((n/d:ℕ):ℤ) * affineCount d : ℤ):ℚ) := by
  let c (d : ℕ) : ℤ := ArithmeticFunction.moebius d * d
  have cells (d : ℕ) (hd : d ∈ n.divisors) :
      ∑ y ∈ range n, ∑ x ∈ range n, c d * hit d x y =
      n * (ArithmeticFunction.moebius d * ((n/d:ℕ):ℤ) * affineCount d) := by
    simp_rw [← mul_sum]
    have hdiv := (Nat.mem_divisors.mp hd).1
    have h := lift_count d (n/d)
    rw [Nat.div_mul_cancel hdiv] at h
    rw [h]
    have he : (((n/d:ℕ):ℤ)*(d:ℤ)) = n := by exact_mod_cast Nat.div_mul_cancel hdiv
    unfold c
    linear_combination (ArithmeticFunction.moebius d * (n/d:ℕ) * affineCount d)*he
  have total :
      (∑ y ∈ range n, ∑ x ∈ range n, totientInverse (Int.gcd (curve (1+x) (1+y)) (n:ℤ))) =
      n * ∑ d ∈ n.divisors, ArithmeticFunction.moebius d * ((n/d:ℕ):ℤ) * affineCount d := by
    simp_rw [weight_divisor_sum n hn]
    change (∑ y ∈ range n, ∑ x ∈ range n, ∑ d ∈ n.divisors, c d * hit d x y) = _
    simp_rw [show ∀ y, (∑ x ∈ range n, ∑ d ∈ n.divisors, c d * hit d x y) =
        ∑ d ∈ n.divisors, ∑ x ∈ range n, c d * hit d x y from fun y => sum_comm]
    rw [sum_comm]
    rw [mul_sum]
    exact sum_congr rfl cells
  unfold originalSum
  simp only [shifted_sum, total, Int.cast_mul, Int.cast_natCast]
  field_simp

theorem prime_power_value {p : ℕ} (hp : p.Prime) (a : ℕ) :
    originalSum (p^(a+1)) = (p:ℚ)^a * (p-(affineCount p:ℚ)) := by
  rw [divisor_formula _ (pow_ne_zero _ hp.ne_zero), Nat.sum_divisors_prime_pow hp]
  let F (i : ℕ) : ℤ := ArithmeticFunction.moebius (p^i) * ((p^(a+1)/p^i : ℕ):ℤ) * affineCount (p^i)
  have cut (k : ℕ) : ∑ i ∈ range (k+2), F i = F 0 + F 1 := by
    induction k with
    | zero => simp [sum_range_succ]
    | succ k ih =>
      rw [sum_range_succ, ih]
      suffices F (k+2) = 0 by simp [this]
      simp [F, ArithmeticFunction.moebius_apply_prime_pow hp (by omega : k+2 ≠ 0)]
  change ((∑ i ∈ range (a+2), F i : ℤ):ℚ) = _
  rw [cut]
  have hc : affineCount 1 = 1 := by decide +kernel
  have hd : p^(a+1)/p = p^a := by rw [pow_succ, Nat.mul_div_cancel _ hp.pos]
  simp only [F, pow_zero, pow_one, Nat.div_one, hc, hd, ArithmeticFunction.moebius_apply_prime hp]
  push_cast
  simp [pow_succ]
  ring

def integralValue (n : ℕ) : ℤ :=
  ∑ d ∈ n.divisors, ArithmeticFunction.moebius d * ((n/d:ℕ):ℤ) * affineCount d

def majorant (n : ℕ) : ℕ := ∑ d ∈ n.divisors, n*d

def repairedDen (A : ℕ → ℤ) (n : ℕ) : ℕ :=
  if originalSum n = 0 then 1 else ((A n:ℚ) / originalSum n).den

theorem count_bounds (d : ℕ) : 0 ≤ affineCount d ∧ affineCount d ≤ (d:ℤ)^2 := by
  have lower (x y : ℕ) : 0 ≤ hit d x y := by unfold hit; split_ifs <;> norm_num
  have upper (x y : ℕ) : hit d x y ≤ 1 := by unfold hit; split_ifs <;> norm_num
  constructor
  · exact sum_nonneg fun y _ => sum_nonneg fun x _ => lower x y
  · unfold affineCount
    calc
      _ ≤ ∑ y ∈ range d, ∑ x ∈ range d, (1:ℤ) := sum_le_sum fun y _ => sum_le_sum fun x _ => upper x y
      _ = _ := by simp [sq]

theorem integral_bound (n : ℕ) : |integralValue n| ≤ (majorant n : ℤ) := by
  unfold integralValue majorant
  simp only [Nat.cast_sum, Nat.cast_mul]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro d hd
  have he : ((n/d:ℕ):ℤ) * (d:ℤ) = n := by exact_mod_cast Nat.div_mul_cancel (Nat.mem_divisors.mp hd).1
  rw [abs_mul, abs_mul, abs_of_nonneg (count_bounds d).1, abs_of_nonneg (by positivity : 0 ≤ ((n/d:ℕ):ℤ))]
  calc
    _ ≤ 1 * ((n/d:ℕ):ℤ) * (d:ℤ)^2 :=
      mul_le_mul (mul_le_mul_of_nonneg_right ArithmeticFunction.abs_moebius_le_one (by positivity))
        (count_bounds d).2 (count_bounds d).1 (by positivity)
    _ = _ := by rw [one_mul, sq, ← mul_assoc, he]

theorem denom_le (A : ℕ → ℤ) {n : ℕ} (hn : n ≠ 0) : repairedDen A n ≤ majorant n := by
  unfold repairedDen
  split_ifs with hz
  · have h := single_le_sum (f := fun d => n*d) (fun _ _ => Nat.zero_le _) (Nat.one_mem_divisors.mpr hn)
    simpa [majorant] using (show 1 ≤ n*1 from by omega).trans h
  have hv : originalSum n = (integralValue n : ℚ) := divisor_formula n hn
  have hnz : integralValue n ≠ 0 := by intro h; exact hz (by simp [hv,h])
  rw [hv, Rat.intCast_div_eq_divInt]
  have h := Int.natAbs_dvd_natAbs.mpr (Rat.den_dvd (A n) (integralValue n))
  apply (Nat.le_of_dvd (Int.natAbs_pos.mpr hnz) h).trans
  exact_mod_cast (show (((integralValue n).natAbs:ℕ):ℤ) ≤ (majorant n:ℤ) by simpa using integral_bound n)

theorem majorant_convolution (n : ℕ) :
    LSeries.convolution (fun i : ℕ => (i:ℂ)^2) (fun j : ℕ => (j:ℂ)) n = (majorant n : ℂ) := by
  rw [LSeries.convolution_def]
  change (∑ i ∈ n.divisorsAntidiagonal, (i.1:ℂ)^2 * (i.2:ℂ)) = _
  rw [Nat.sum_divisorsAntidiagonal (f := fun a b : ℕ => (a:ℂ)^2*(b:ℂ))]
  unfold majorant
  simp only [Nat.cast_sum, Nat.cast_mul]
  apply sum_congr rfl
  intro d hd
  have he : ((n/d:ℕ):ℂ) * (d:ℂ) = n := by exact_mod_cast Nat.div_mul_cancel (Nat.mem_divisors.mp hd).1
  linear_combination (d:ℂ)*he

theorem subseries_convergence (A : ℕ → ℤ) {s : ℂ} (hs : 3 < s.re) :
    LSeriesSummable (fun n : ℕ => (repairedDen A n : ℂ)) s := by
  have h1 : LSeriesSummable (fun n : ℕ => (n:ℂ)) s := by
    refine LSeriesSummable_of_le_const_mul_rpow (show (2:ℝ)<s.re by linarith) ⟨1, fun n _ => ?_⟩
    norm_num
  have h2 : LSeriesSummable (fun n : ℕ => (n:ℂ)^2) s := by
    refine LSeriesSummable_of_le_const_mul_rpow hs ⟨1, fun n _ => ?_⟩
    norm_num
  have hmaj := h2.convolution h1
  apply hmaj.norm.of_norm_bounded
  intro n
  by_cases hn : n = 0
  · subst n
    simp
  · apply LSeries.norm_term_le
    simpa [majorant_convolution] using (show (repairedDen A n:ℝ) ≤ (majorant n:ℝ) by exact_mod_cast denom_le A hn)


theorem prime_count_bound {p : ℕ} (hp : p.Prime) : affineCount p ≤ 2*(p:ℤ) := by
  classical
  let : Fact (Nat.Prime p) := ⟨hp⟩
  have per (x : ℕ) : (∑ y ∈ range p, hit p x y) ≤ 2 := by
    let S := (range p).filter fun y => (p:ℤ) ∣ curve (1+x) (1+y)
    have hcard : (∑ y ∈ range p, hit p x y) = (S.card : ℤ) := by
      simp [S, hit]
    rw [hcard]
    by_cases hempty : S = ∅
    · simp [hempty]
    obtain ⟨y, hy⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
    let g (z : ℕ) := (z : ZMod p)
    have inj : Set.InjOn g S := by
      intro a ha b hb he
      have ha' := mem_range.mp (mem_filter.mp ha).1
      have hb' := mem_range.mp (mem_filter.mp hb).1
      simpa [g, ZMod.val_natCast_of_lt ha', ZMod.val_natCast_of_lt hb'] using congrArg ZMod.val he
    have zero (z : ℕ) (hz : z ∈ S) :
        ((1+(x:ZMod p))^3-(1+(x:ZMod p))^2-(1+(z:ZMod p))^2-(1+(z:ZMod p))) = 0 := by
      have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (mem_filter.mp hz).2
      simpa [curve] using h
    have subset : S.image g ⊆ {g y, -3 - g y} := by
      intro b hb
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hb
      have hf : (g z-g y)*(g z+g y+3) = 0 := by
        unfold g
        linear_combination zero y hy - zero z hz
      rcases mul_eq_zero.mp hf with h | h
      · exact Finset.mem_insert.mpr (Or.inl (sub_eq_zero.mp h))
      · apply mem_insert_of_mem
        apply mem_singleton.mpr
        linear_combination h
    have hle := Finset.card_le_card subset
    rw [Finset.card_image_of_injOn inj] at hle
    have hc : ({g y, -3-g y}:Finset (ZMod p)).card ≤ 2 :=
      (Finset.card_insert_le ..).trans (by simp)
    exact_mod_cast hle.trans hc
  unfold affineCount
  rw [sum_comm]
  apply (sum_le_sum (fun x (_ : x ∈ range p) => per x)).trans
  simp [mul_comm]

theorem prime_power_bound {p : ℕ} (hp : p.Prime) (a : ℕ) :
    |originalSum (p^(a+1))| ≤ (p:ℚ)^(a+1) := by
  have hlow : (0:ℚ) ≤ (affineCount p:ℚ) := by exact_mod_cast (count_bounds p).1
  have hupp : (affineCount p:ℚ) ≤ 2*(p:ℚ) := by exact_mod_cast prime_count_bound hp
  rw [prime_power_value hp a, abs_mul, abs_of_nonneg (by positivity : (0:ℚ) ≤ (p:ℚ)^a), pow_succ]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [abs_le]
  constructor <;> linarith

end
end Conjectures.EtaRatio

open Conjectures.EtaRatio in
theorem OMA.solution : type_of% @OMA.S_mo_477204.main :=
  ⟨divisor_formula, fun _ hp => prime_power_value hp, fun _ hp => prime_power_bound hp, fun A _ hn => denom_le A hn, fun A _ hs => subseries_convergence A hs⟩
