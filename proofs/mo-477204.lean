import OMAStatements.S_mo_477204
import Mathlib

namespace Conjectures.EtaRatio
open Finset PowerSeries
open scoped PowerSeries.WithPiTopology
noncomputable section

def euler : PowerSeries ℤ := ∏' k : ℕ, (1 - X ^ (k+1))
def numerator (n : ℕ) : ℤ :=
  coeff n (X * (euler^2 * expand 11 (by decide) (euler^2)))

def curve (x y : ℕ) : ℤ := (x:ℤ)^3 - (x:ℤ)^2 - (y:ℤ)^2 - y

def totientInverse (k : ℕ) : ℤ :=
  ∑ d ∈ k.divisors, ArithmeticFunction.moebius d * (d : ℤ)

def originalSum (n : ℕ) : ℚ :=
  ((∑ y ∈ Icc 1 n, ∑ x ∈ Icc 1 n, totientInverse (Int.gcd (curve x y) (n:ℤ)) : ℤ) : ℚ) / n

def lookup (n : ℕ) : ℤ :=
  match n with
  | 0 => 1
  | 1 => -1
  | 2 => -1
  | 5 => 1
  | 7 => 1
  | 12 => -1
  | 15 => -1
  | 22 => 1
  | 26 => 1
  | 35 => -1
  | 40 => -1
  | 51 => 1
  | 57 => 1
  | 70 => -1
  | 77 => -1
  | 92 => 1
  | 100 => 1
  | 117 => -1
  | 126 => -1
  | 145 => 1
  | 155 => 1
  | 176 => -1
  | 187 => -1
  | 210 => 1
  | 222 => 1
  | 247 => -1
  | 260 => -1
  | 287 => 1
  | 301 => 1
  | 330 => -1
  | 345 => -1
  | _ => 0

theorem euler_coeff {j : ℕ} (hj : j ≤ 360) : coeff j euler = lookup j := by
  rw [euler, WithPiTopology.tprod_one_sub_X_pow]
  by_cases h : j ∈ Set.range pentagonal
  · obtain ⟨k,rfl⟩ := h
    rw [coeff_pentagonalSeries_pentagonal]
    have hh := two_mul_natCast_pentagonal k
    have hj' : (pentagonal k : ℤ) ≤ 360 := by exact_mod_cast hj
    have lo : -15 ≤ k := by
      by_contra! h
      nlinarith [mul_nonneg (show 0 ≤ -16-k by omega) (show 0 ≤ -k by omega)]
    have hi : k ≤ 15 := by
      by_contra! h
      nlinarith [mul_nonneg (show 0 ≤ k-16 by omega) (show 0 ≤ k by omega)]
    interval_cases k <;> decide +kernel
  · rw [coeff_pentagonalSeries_eq_zero ℤ h]
    have hz : ∀ k : ℤ, pentagonal k ≠ j := fun k hk => h ⟨k,hk⟩
    have h345 : j ≠ 345 := fun hjv => hz (-15:ℤ) (hjv ▸ (by decide))
    have h301 : j ≠ 301 := fun hjv => hz (-14:ℤ) (hjv ▸ (by decide))
    have h260 : j ≠ 260 := fun hjv => hz (-13:ℤ) (hjv ▸ (by decide))
    have h222 : j ≠ 222 := fun hjv => hz (-12:ℤ) (hjv ▸ (by decide))
    have h187 : j ≠ 187 := fun hjv => hz (-11:ℤ) (hjv ▸ (by decide))
    have h155 : j ≠ 155 := fun hjv => hz (-10:ℤ) (hjv ▸ (by decide))
    have h126 : j ≠ 126 := fun hjv => hz (-9:ℤ) (hjv ▸ (by decide))
    have h100 : j ≠ 100 := fun hjv => hz (-8:ℤ) (hjv ▸ (by decide))
    have h77 : j ≠ 77 := fun hjv => hz (-7:ℤ) (hjv ▸ (by decide))
    have h57 : j ≠ 57 := fun hjv => hz (-6:ℤ) (hjv ▸ (by decide))
    have h40 : j ≠ 40 := fun hjv => hz (-5:ℤ) (hjv ▸ (by decide))
    have h26 : j ≠ 26 := fun hjv => hz (-4:ℤ) (hjv ▸ (by decide))
    have h15 : j ≠ 15 := fun hjv => hz (-3:ℤ) (hjv ▸ (by decide))
    have h7 : j ≠ 7 := fun hjv => hz (-2:ℤ) (hjv ▸ (by decide))
    have h2 : j ≠ 2 := fun hjv => hz (-1:ℤ) (hjv ▸ (by decide))
    have h0 : j ≠ 0 := fun hjv => hz (0:ℤ) (hjv ▸ (by decide))
    have h1 : j ≠ 1 := fun hjv => hz (1:ℤ) (hjv ▸ (by decide))
    have h5 : j ≠ 5 := fun hjv => hz (2:ℤ) (hjv ▸ (by decide))
    have h12 : j ≠ 12 := fun hjv => hz (3:ℤ) (hjv ▸ (by decide))
    have h22 : j ≠ 22 := fun hjv => hz (4:ℤ) (hjv ▸ (by decide))
    have h35 : j ≠ 35 := fun hjv => hz (5:ℤ) (hjv ▸ (by decide))
    have h51 : j ≠ 51 := fun hjv => hz (6:ℤ) (hjv ▸ (by decide))
    have h70 : j ≠ 70 := fun hjv => hz (7:ℤ) (hjv ▸ (by decide))
    have h92 : j ≠ 92 := fun hjv => hz (8:ℤ) (hjv ▸ (by decide))
    have h117 : j ≠ 117 := fun hjv => hz (9:ℤ) (hjv ▸ (by decide))
    have h145 : j ≠ 145 := fun hjv => hz (10:ℤ) (hjv ▸ (by decide))
    have h176 : j ≠ 176 := fun hjv => hz (11:ℤ) (hjv ▸ (by decide))
    have h210 : j ≠ 210 := fun hjv => hz (12:ℤ) (hjv ▸ (by decide))
    have h247 : j ≠ 247 := fun hjv => hz (13:ℤ) (hjv ▸ (by decide))
    have h287 : j ≠ 287 := fun hjv => hz (14:ℤ) (hjv ▸ (by decide))
    have h330 : j ≠ 330 := fun hjv => hz (15:ℤ) (hjv ▸ (by decide))
    simp [lookup, *]

def convolution (a b : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ k ∈ range (n+1), a k * b (n-k)

def squared := convolution lookup lookup

theorem coeff_square {j : ℕ} (hj : j ≤ 360) : coeff j (euler^2) = squared j := by
  rw [pow_two, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  unfold squared convolution
  apply sum_congr rfl
  intro k hk
  have hk' := mem_range.mp hk
  rw [euler_coeff (by omega), euler_coeff (by omega)]

def evaluate (n : ℕ) : ℤ :=
  ∑ k ∈ range (n+1), if 11 ∣ k then squared (k/11) * squared (n-k) else 0

theorem coeff_eta {n : ℕ} (hn : n ≤ 360) : numerator (n+1) = evaluate n := by
  rw [numerator, coeff_succ_X_mul, mul_comm, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  unfold evaluate
  apply sum_congr rfl
  intro k hk
  have hk' := mem_range.mp hk
  rw [coeff_expand]
  split_ifs with h
  · rw [coeff_square (by omega), coeff_square (by omega)]
  · simp

def residueWeight (x y : ℕ) : ℤ := if (19:ℤ) ∣ curve x y then -18 else 1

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

theorem modulus_x (x y : ℕ) : residueWeight (x+19) y = residueWeight x y := by
  have he : curve (x+19) y = curve x y + 19 * (3*(x:ℤ)^2+55*x+342) := by
    unfold curve
    push_cast
    ring
  simp [residueWeight, he, dvd_add_left]

theorem modulus_y (x y : ℕ) : residueWeight x (y+19) = residueWeight x y := by
  have he : curve x (y+19) = curve x y + 19 * (-2*(y:ℤ)-20) := by
    unfold curve
    push_cast
    ring
  simp [residueWeight, he, dvd_add_left]

theorem inverse_prime_power (k : ℕ) : totientInverse (19^(k+1)) = -18 := by
  have pp : Nat.Prime 19 := by decide
  induction k with
  | zero => decide +kernel
  | succ k ih =>
    unfold totientInverse at ih ⊢
    rw [Nat.sum_divisors_prime_pow pp] at ih ⊢
    rw [sum_range_succ, ih, ArithmeticFunction.moebius_apply_prime_pow pp (by omega)]
    simp

theorem literal_weight (z : ℤ) (a : ℕ) :
    totientInverse (Int.gcd z ((19^(a+1):ℕ):ℤ)) = if (19:ℤ) ∣ z then -18 else 1 := by
  let k := Nat.gcd z.natAbs (19^(a+1))
  have pp : Nat.Prime 19 := by decide
  have hd : k ∣ 19^(a+1) := Nat.gcd_dvd_right .. 
  obtain ⟨b, _, h⟩ := (Nat.dvd_prime_pow pp).mp hd
  have hz : (19:ℤ) ∣ z ↔ 19 ∣ k := by
    change (19:ℤ) ∣ z ↔ 19 ∣ Nat.gcd z.natAbs (19^(a+1))
    rw [Nat.dvd_gcd_iff]
    have h19 : (19:ℕ) ∣ 19^(a+1) := dvd_pow_self 19 (by omega)
    simpa [h19] using (@Int.natAbs_dvd_natAbs 19 z).symm
  change totientInverse k = _
  simp only [hz, h]
  cases b with
  | zero => decide +kernel
  | succ b => rw [inverse_prime_power, if_pos (dvd_pow_self 19 (by omega))]

theorem shifted_sum (f : ℕ → ℤ) (n : ℕ) :
    ∑ i ∈ Icc 1 n, f i = ∑ i ∈ range n, f (1+i) := by
  have he : Icc 1 n = Ico 1 (n+1) := by ext i; simp
  rw [he, sum_Ico_eq_sum_range]
  simp [Nat.add_comm]

theorem literal_power (a : ℕ) : originalSum (19^(a+1)) = 0 := by
  have hw (x y : ℕ) : totientInverse (Int.gcd (curve x y) ((19^(a+1):ℕ):ℤ)) = residueWeight x y :=
    literal_weight (curve x y) a
  have hy (y : ℕ) :
      ∑ x ∈ range (19^a*19), residueWeight (1+x) (1+y) =
      ((19^a:ℕ):ℤ) * ∑ x ∈ range 19, residueWeight (1+x) (1+y) := by
    apply periodic_sum (fun x => residueWeight (1+x) (1+y)) 19 _ (19^a)
    intro k
    simpa only [← Nat.add_assoc] using modulus_x (1+k) (1+y)
  have hp (y : ℕ) : ∑ x ∈ range 19, residueWeight (1+x) (1+(y+19)) =
      ∑ x ∈ range 19, residueWeight (1+x) (1+y) := by
    simp_rw [← Nat.add_assoc, modulus_y]
  have hsmall : ∑ y ∈ range 19, ∑ x ∈ range 19, residueWeight (1+x) (1+y) = 0 := by decide +kernel
  unfold originalSum
  simp only [hw, shifted_sum]
  simp only [pow_succ]
  simp_rw [hy]
  rw [← mul_sum, periodic_sum (fun y => ∑ x ∈ range 19, residueWeight (1+x) (1+y)) 19 hp (19^a), hsmall]
  norm_num

theorem literal_zero : originalSum 361 = 0 := literal_power 1

def accum (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => accum f n + f n

theorem sum_accum (f : ℕ → ℤ) (n : ℕ) : ∑ k ∈ range n, f k = accum f n := by
  induction n with
  | zero => simp [accum]
  | succ n ih => rw [sum_range_succ, ih, accum]

def supportList : List ℕ := [0, 1, 2, 5, 7, 12, 15, 22, 26, 35, 40, 51, 57, 70, 77, 92, 100, 117, 126, 145, 155, 176, 187, 210, 222, 247, 260, 287, 301, 330, 345]

def fastLookup (n : ℕ) : ℤ :=
  if (4074320614287177065857975809575001077504141770032539769583798757716633524498310489826132129:ℕ).testBit n then 1 else if (71674019000414517749762527333316918742608769052458355758539834115802174981207597838545663498499024523270:ℕ).testBit n then -1 else 0

theorem fastLookup_table : ∀ n : Fin 361, lookup n = fastLookup n := by decide +kernel

theorem lookup_mem (n : ℕ) (h : n ∉ supportList) : lookup n = 0 := by
  unfold lookup
  split <;> simp_all [supportList]

def sparseSquare (n : ℕ) : ℤ :=
  (supportList.map fun i => if i ≤ n then fastLookup i * fastLookup (n-i) else 0).sum

theorem sparse_eq (n : ℕ) (hn : n ≤ 360) : squared n = sparseSquare n := by
  classical
  have nd : supportList.Nodup := by decide +kernel
  let f : ℕ → ℤ := fun i => lookup i * lookup (n-i)
  have hsub : ∑ i ∈ range (n+1) ∩ supportList.toFinset, f i = ∑ i ∈ range (n+1), f i := by
    apply sum_subset (inter_subset_left ..)
    intro i hi hnot
    have h : i ∉ supportList := by simpa [hi] using hnot
    simp [f, lookup_mem i h]
  change (∑ i ∈ range (n+1), f i) = _
  rw [← hsub]
  unfold sparseSquare
  rw [← List.sum_toFinset _ nd]
  rw [← Finset.sum_filter]
  have sets : (range (n+1)) ∩ supportList.toFinset = supportList.toFinset.filter (· ≤ n) := by
    ext i
    simp [and_comm]
  rw [sets]
  apply sum_congr rfl
  intro i hi
  have h := (mem_filter.mp hi).2
  exact congrArg₂ (· * ·) (fastLookup_table ⟨i, by omega⟩) (fastLookup_table ⟨n-i, by omega⟩)

def fast (n : ℕ) : ℤ :=
  accum (fun k => if 11 ∣ k then sparseSquare (k/11) * sparseSquare (n-k) else 0) (n+1)

theorem fast_eq (n : ℕ) (hn : n ≤ 360) : evaluate n = fast n := by
  unfold evaluate fast
  rw [← sum_accum]
  apply sum_congr rfl
  intro k hk
  have hk' := mem_range.mp hk
  rw [sparse_eq _ (by omega), sparse_eq _ (by omega)]

set_option maxRecDepth 6000 in
theorem values : numerator 361 = -19 ∧ numerator 4 = 2 ∧ numerator 9 = -2 ∧ numerator 36 = -4 := by
  change numerator (360+1) = _ ∧ numerator (3+1) = _ ∧ numerator (8+1) = _ ∧ numerator (35+1) = _
  simp only [coeff_eta (by decide : 360 ≤ 360), coeff_eta (by decide : 3 ≤ 360),
    coeff_eta (by decide : 8 ≤ 360), coeff_eta (by decide : 35 ≤ 360),
    fast_eq _ (by decide : 360 ≤ 360), fast_eq _ (by decide : 3 ≤ 360),
    fast_eq _ (by decide : 8 ≤ 360), fast_eq _ (by decide : 35 ≤ 360)]
  decide +kernel

theorem main : numerator 361 = -19 ∧ originalSum 361 = 0 ∧
    ¬ ∃ r : ℚ, r * originalSum 361 = numerator 361 := by
  refine ⟨values.1, literal_zero, ?_⟩
  rw [literal_zero, values.1]
  norm_num

end
end Conjectures.EtaRatio

theorem OMA.solution : type_of% @OMA.S_mo_477204.main :=
  ⟨Conjectures.EtaRatio.main, Conjectures.EtaRatio.literal_power⟩
