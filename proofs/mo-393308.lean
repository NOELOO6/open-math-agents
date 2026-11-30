import OMAStatements.S_mo_393308
import Mathlib

/-! The cycle-index factors used by the zonal Hall scalar product. -/
namespace Conjectures.Zonal
open Finset
noncomputable section

def factor (r a : ℕ) : ℚ := (r : ℚ)^a * a.factorial

def z (N : ℕ) (s : Multiset ℕ) : ℚ :=
  ∏ r ∈ Icc 1 N, factor r (s.count r)

lemma z_pos (N : ℕ) (s : Multiset ℕ) : 0 < z N s := by
  apply Finset.prod_pos
  intro r hr
  have : 0 < r := (Finset.mem_Icc.mp hr).1
  unfold factor
  positivity

lemma z_cons {N r : ℕ} (hr : r ∈ Icc 1 N) (s : Multiset ℕ) :
    z N (r ::ₘ s) = (r : ℚ) * (s.count r + 1 : ℕ) * z N s := by
  classical
  unfold z
  rw [← Finset.prod_erase_mul _ _ hr, ← Finset.prod_erase_mul _ (fun j => factor j (s.count j)) hr]
  have hs : ∀ j ∈ (Icc 1 N).erase r, factor j ((r ::ₘ s).count j) = factor j (s.count j) := by
    intro j hj
    simp [(Finset.mem_erase.mp hj).1]
  rw [Finset.prod_congr rfl hs]
  simp [factor, Nat.factorial_succ, pow_succ]
  ring

def erasePart {n r : ℕ} (hr : 0 < r) (hle : r ≤ n) :
    {p : Nat.Partition n // r ∈ p.parts} ≃ Nat.Partition (n-r) where
  toFun p := {
    parts := p.1.parts.erase r
    parts_pos := fun h => p.1.parts_pos (Multiset.mem_of_mem_erase h)
    parts_sum := by
      have e := congrArg Multiset.sum (Multiset.cons_erase p.2)
      simp only [Multiset.sum_cons,p.1.parts_sum] at e
      omega }
  invFun p := ⟨{
    parts := r ::ₘ p.parts
    parts_pos := by intro j h; rcases Multiset.mem_cons.mp h with h|h; exact h ▸ hr; exact p.parts_pos h
    parts_sum := by simp only [Multiset.sum_cons,p.parts_sum]; omega }, Multiset.mem_cons_self ..⟩
  left_inv p := Subtype.ext (Nat.Partition.ext (Multiset.cons_erase p.2))
  right_inv p := Nat.Partition.ext (Multiset.erase_cons_head ..)

def mass (N : ℕ) (v : ℚ) (s : Multiset ℕ) : ℚ := v^s.card / z N s

def K (N : ℕ) (v : ℚ) (n : ℕ) : ℚ := ∑ p : Nat.Partition n, mass N v p.parts

lemma K_zero (N : ℕ) (v : ℚ) : K N v 0 = 1 := by
  simp [K,mass,z,factor]

lemma marked {N r : ℕ} (hr : r ∈ Icc 1 N) (s : Multiset ℕ) (v : ℚ) :
    (r : ℚ) * (s.count r + 1 : ℕ) * mass N v (r ::ₘ s) = v * mass N v s := by
  have hr0 : r ≠ 0 := by have := (Finset.mem_Icc.mp hr).1; omega
  unfold mass
  rw [z_cons hr,Multiset.card_cons,pow_succ]
  field_simp [hr0, (z_pos N s).ne']

lemma degree_count {n : ℕ} (p : Nat.Partition n) :
    ∑ r ∈ Icc 1 n, (r : ℚ) * p.parts.count r = n := by
  have h := p.toFinsuppAntidiag_mem_finsuppAntidiag
  have hn : ∑ r ∈ Icc 1 n, p.parts.count r * r = n := (Finset.mem_finsuppAntidiag.mp h).1
  exact_mod_cast (by simpa [Nat.mul_comm] using hn : ∑ r ∈ Icc 1 n, r * p.parts.count r = n)

end
end Conjectures.Zonal

/-! Marking a part computes the two diagonal scalar products. -/
namespace Conjectures.Zonal
open Finset
noncomputable section

lemma marked_sum {n N r : ℕ} (hr : r ∈ Icc 1 n) (hn : n ≤ N) (v : ℚ) :
    (∑ p : Nat.Partition n, (r : ℚ) * p.parts.count r * mass N v p.parts) =
      v * K N v (n-r) := by
  classical
  let f := fun p : Nat.Partition n => (r : ℚ) * p.parts.count r * mass N v p.parts
  let P := fun p : Nat.Partition n => r ∈ p.parts
  have hz : ∀ p : {p : Nat.Partition n // ¬ P p}, f p = 0 := by
    intro p
    have h : r ∉ p.1.parts := p.2
    simp [f,Multiset.count_eq_zero.mpr h]
  have hs := Fintype.sum_subtype_add_sum_subtype P f
  change (∑ p, f p) = _
  rw [← hs]
  simp only [hz,Finset.sum_const_zero,add_zero]
  let e := erasePart (Finset.mem_Icc.mp hr).1 (Finset.mem_Icc.mp hr).2
  rw [K,Finset.mul_sum, ← e.sum_comp]
  apply Finset.sum_congr rfl
  intro p _
  have hh := marked (N:=N) (r:=r) (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hr).1,(Finset.mem_Icc.mp hr).2.trans hn⟩) (p.1.parts.erase r) v
  have hc := congrArg (Multiset.count r) (Multiset.cons_erase p.2)
  simp only [Multiset.count_cons_self] at hc
  change (r : ℚ) * p.1.parts.count r * mass N v p.1.parts = v * mass N v (p.1.parts.erase r)
  simpa only [Multiset.cons_erase p.2,hc] using hh

lemma newton {n N : ℕ} (hn : n ≤ N) (v : ℚ) :
    (n : ℚ) * K N v n = v * ∑ j ∈ range n, K N v j := by
  classical
  change (n : ℚ) * (∑ p : Nat.Partition n, mass N v p.parts) = _
  rw [Finset.mul_sum]
  calc
    _ = ∑ p : Nat.Partition n, ∑ r ∈ Icc 1 n, (r : ℚ) * p.parts.count r * mass N v p.parts := by
      apply Finset.sum_congr rfl
      intro p _
      rw [← Finset.sum_mul,degree_count]
    _ = ∑ r ∈ Icc 1 n, v * K N v (n-r) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun r hr => marked_sum hr hn v)
    _ = _ := by
      rw [← Finset.mul_sum]
      congr 1
      rw [← Finset.Ico_add_one_right_eq_Icc,Finset.sum_Ico_eq_sum_range]
      simp only [Nat.add_sub_cancel]
      rw [← Finset.sum_range_reflect (K N v) n]
      apply Finset.sum_congr rfl
      intro i hi
      congr 1
      omega

lemma K_step {n N : ℕ} (hn : n+1 ≤ N) (v : ℚ) :
    (n+1 : ℕ) * K N v (n+1) = ((n:ℚ)+v)*K N v n := by
  have ha := newton hn v
  have hb := newton (n:=n) (by omega : n ≤ N) v
  rw [Finset.sum_range_succ,mul_add] at ha
  linarith

def oddProduct : ℕ → ℕ
  | 0 => 1
  | n+1 => (2*n+1) * oddProduct n

lemma odd_pos (n : ℕ) : 0 < oddProduct n := by
  induction n with
  | zero => decide
  | succ n ih => simpa [oddProduct] using Nat.mul_pos (by omega : 0 < 2*n+1) ih

lemma row_mass {N n : ℕ} (hn : n ≤ N) :
    (2:ℚ)^n * n.factorial * K N (1/2) n = oddProduct n := by
  induction n with
  | zero => simp [K_zero,oddProduct]
  | succ n ih =>
    have hi := ih (by omega)
    have hs := K_step hn (1/2)
    push_cast at *
    rw [pow_succ,Nat.factorial_succ,oddProduct]
    push_cast
    linear_combination 2 * (2:ℚ)^n * n.factorial * hs + (2*(n:ℚ)+1) * hi

lemma col_mass {N n : ℕ} (hn : n ≤ N) :
    (n.factorial:ℚ) * K N 2 n = (n+1).factorial := by
  induction n with
  | zero => simp [K_zero]
  | succ n ih =>
    have hi := ih (by omega)
    have hs := K_step hn 2
    simp only [Nat.cast_add,Nat.cast_one] at hs
    rw [Nat.factorial_succ (n+1), Nat.factorial_succ n]
    rw [Nat.factorial_succ n] at hi
    push_cast at *
    linear_combination (n.factorial:ℚ) * hs + ((n:ℚ)+2) * hi
end
end Conjectures.Zonal

/-! Substitute each power sum by its binomial expansion and collect equal partitions. -/
namespace Conjectures.Zonal
open Finset PowerSeries
noncomputable section
abbrev Idx {n : ℕ} (p : Nat.Partition n) := Fin p.parts.toList.length
def part {n : ℕ} (p : Nat.Partition n) (i : Idx p) := p.parts.toList.get i
lemma part_pos {n : ℕ} (p : Nat.Partition n) (i : Idx p) : 0 < part p i :=
  p.parts_pos (Multiset.mem_toList.mp (List.get_mem ..))
lemma sum_part {n : ℕ} (p : Nat.Partition n) : ∑ i, part p i = n := by
  rw [← List.sum_ofFn]
  change (List.ofFn p.parts.toList.get).sum = n
  rw [List.ofFn_get,← Multiset.sum_coe,Multiset.coe_toList,p.parts_sum]

def allocations {n : ℕ} (p : Nat.Partition n) (d : ℕ) := (univ : Finset (Idx p)).finsuppAntidiag d
abbrev Alloc {n : ℕ} (p : Nat.Partition n) (d : ℕ) := ↥(allocations p d)
def weight {n d : ℕ} (p : Nat.Partition n) (a : Alloc p d) : ℚ :=
  ∏ i, ((part p i - 1 + a.val i).choose (part p i-1) : ℚ)

def shape {n d : ℕ} (p : Nat.Partition n) (a : Alloc p d) : Nat.Partition (n+d) where
  parts := (List.ofFn fun i => part p i + a.val i : List ℕ)
  parts_pos := by
    intro j hj
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (Multiset.mem_coe.mp hj)
    have := part_pos p i
    omega
  parts_sum := by
    rw [Multiset.sum_coe,List.sum_ofFn,Finset.sum_add_distrib,sum_part]
    rw [(Finset.mem_finsuppAntidiag.mp a.property).1]

lemma shape_card {n d : ℕ} (p : Nat.Partition n) (a : Alloc p d) :
    (shape p a).parts.card = p.parts.card := by
  simp [shape,Idx]

lemma weight_total {n d : ℕ} (hn : 0 < n) (p : Nat.Partition n) :
    ∑ a : Alloc p d, weight p a = ((n-1+d).choose (n-1) : ℚ) := by
  classical
  have hprod : (∏ i, (invOneSubPow ℚ (part p i)).val) = (invOneSubPow ℚ n).val := by
    simp_rw [invOneSubPow_eq_inv_one_sub_pow,Units.val_pow_eq_pow_val]
    rw [Finset.prod_pow_eq_pow_sum,sum_part]
  have h := congrArg (coeff d) hprod
  rw [PowerSeries.coeff_prod,invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos ℚ n hn,coeff_mk] at h
  rw [← Finset.sum_attach] at h
  convert h using 1
  apply Finset.sum_congr rfl
  intro a _
  unfold weight
  apply Finset.prod_congr rfl
  intro i _
  rw [invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos ℚ (part p i) (part_pos p i),coeff_mk]

abbrev Profile (n : ℕ) := Nat.Partition n → ℚ

def transform {n : ℕ} (d : ℕ) (f : Profile n) : Profile (n+d) := fun q =>
  ∑ p : Nat.Partition n, f p * ∑ a : Alloc p d, if shape p a = q then weight p a else 0

lemma moment {n d : ℕ} (hn : 0 < n) (f : Profile n) (h : ℕ → ℚ) :
    ∑ q : Nat.Partition (n+d), transform d f q * h q.parts.card =
      ((n-1+d).choose (n-1) : ℚ) * ∑ p : Nat.Partition n, f p * h p.parts.card := by
  classical
  simp only [transform,Finset.sum_mul]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  calc
    _ = f p * ∑ a : Alloc p d, weight p a * h (shape p a).parts.card := by
      simp_rw [mul_assoc,Finset.sum_mul]
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro a _
      simp [ite_mul]
    _ = _ := by
      simp_rw [shape_card]
      rw [← Finset.sum_mul,weight_total hn]
      ring
end
end Conjectures.Zonal

/-! The projections of the substituted integral zonal polynomials onto pure rows and columns. -/
namespace Conjectures.Zonal
open Finset
noncomputable section

def rowScale (n : ℕ) : ℚ := (2:ℚ)^n * n.factorial

/-- Power-sum coefficients of the integral Jack polynomial indexed by a single row at α = 2. -/
def row (n : ℕ) : Profile n := fun p => rowScale n / (2^p.parts.card * z n p.parts)

/-- Power-sum coefficients of the integral Jack polynomial indexed by a single column at α = 2. -/
def col (n : ℕ) : Profile n := fun p => (-1:ℚ)^(n+p.parts.card) * n.factorial / z n p.parts

/-- The Jack scalar product at parameter 2 in power-sum coordinates. -/
def hall {n : ℕ} (f g : Profile n) : ℚ :=
  ∑ p : Nat.Partition n, f p * g p * (2^p.parts.card * z n p.parts)

def projection {n : ℕ} (f g : Profile n) : ℚ := hall f g / hall g g

def colWeight (n l : ℕ) : ℚ := (-1:ℚ)^(n+l) * 2^l

lemma hall_row {n : ℕ} (f : Profile n) :
    hall f (row n) = rowScale n * ∑ p : Nat.Partition n, f p := by
  rw [hall,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  unfold row
  field_simp [(z_pos n p.parts).ne']

lemma hall_col {n : ℕ} (f : Profile n) :
    hall f (col n) = n.factorial * ∑ p : Nat.Partition n, f p * colWeight n p.parts.card := by
  rw [hall,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  unfold col colWeight
  field_simp [(z_pos n p.parts).ne']

lemma sum_row (n : ℕ) : ∑ p : Nat.Partition n, row n p = (oddProduct n : ℚ) := by
  rw [← row_mass (N:=n) (le_refl n),K,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  simp [row,rowScale,mass]
  ring

lemma sum_col (n : ℕ) :
    ∑ p : Nat.Partition n, col n p * colWeight n p.parts.card = ((n+1).factorial : ℚ) := by
  rw [← col_mass (N:=n) (le_refl n),K,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  have h : (-1 : ℚ)^(n+p.parts.card) * (-1)^(n+p.parts.card) = 1 := by rw [← mul_pow]; norm_num
  unfold col colWeight mass
  linear_combination (n.factorial * (2:ℚ)^p.parts.card / z n p.parts) * h

lemma transformed_row {n d : ℕ} (hn : 0 < n) :
    (∑ q : Nat.Partition (n+d), transform d (row n) q) =
    ((n-1+d).choose (n-1) : ℚ) * oddProduct n := by
  simpa only [mul_one,sum_row] using moment (d:=d) hn (row n) (fun _ => 1)

lemma transformed_col {n d : ℕ} (hn : 0 < n) :
    (∑ q : Nat.Partition (n+d), transform d (col n) q * colWeight (n+d) q.parts.card) =
      (-1:ℚ)^d * ((n-1+d).choose (n-1) : ℚ) * (n+1).factorial := by
  have h (l : ℕ) : colWeight (n+d) l = (-1:ℚ)^d * colWeight n l := by
    unfold colWeight
    rw [show n+d+l = d+(n+l) by omega,pow_add]
    ring
  simp_rw [h,← mul_left_comm,← Finset.mul_sum]
  rw [moment hn,sum_col]
  ring

theorem row_coefficient {n d : ℕ} (hn : 0 < n) :
    projection (transform d (row n)) (row (n+d)) =
      ((n+d-1).choose (n-1) : ℚ) * oddProduct n / oddProduct (n+d) := by
  rw [projection,hall_row,hall_row,transformed_row hn,sum_row]
  rw [show n+d-1 = n-1+d by omega]
  have hr : rowScale (n+d) ≠ 0 := by unfold rowScale; positivity
  field_simp [hr,(Nat.cast_ne_zero.mpr (odd_pos (n+d)).ne' : (oddProduct (n+d):ℚ) ≠ 0)]

theorem col_coefficient {n d : ℕ} (hn : 0 < n) :
    projection (transform d (col n)) (col (n+d)) =
      (-1:ℚ)^(n+(n+d)) * ((n+d-1).choose (n-1) : ℚ) * (n+1).factorial / (n+d+1).factorial := by
  rw [projection,hall_col,hall_col,transformed_col hn,sum_col]
  rw [show n+d-1 = n-1+d by omega]
  have he : (-1:ℚ)^(n+(n+d)) = (-1)^d := by
    rw [show n+(n+d) = 2*n+d by omega,pow_add,pow_mul]
    norm_num
  rw [he]
  have h1 : ((n+d).factorial : ℚ) ≠ 0 := by positivity
  have h2 : ((n+d+1).factorial : ℚ) ≠ 0 := by positivity
  field_simp [h1,h2]

end
end Conjectures.Zonal

/-! A finite coefficient formula for arbitrary power-sum profiles and its interpretation in an orthogonal basis. -/
namespace Conjectures.Zonal
open Finset PowerSeries
noncomputable section

def mobius : PowerSeries ℚ := X * (invOneSubPow ℚ 1).val

lemma mobius_cancel : mobius * (1-X) = X := by
  unfold mobius
  rw [mul_assoc]
  have h := (invOneSubPow ℚ 1).val_inv
  rw [invOneSubPow_inv_eq_one_sub_pow,pow_one] at h
  rw [h,mul_one]

lemma substituted_power (r j : ℕ) (hr : 0 < r) :
    coeff j (mobius^r) = if r ≤ j then ((j-1).choose (r-1) : ℚ) else 0 := by
  have hp : ((invOneSubPow ℚ 1).val)^r = (invOneSubPow ℚ r).val := by
    simp [invOneSubPow_eq_inv_one_sub_pow]
  rw [mobius,mul_pow,hp,coeff_X_pow_mul']
  split_ifs with h
  · rw [invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos ℚ r hr,coeff_mk]
    congr 2
    omega
  · rfl

def density {n : ℕ} (p : Nat.Partition n) : ℚ := 2^p.parts.card * z n p.parts

theorem general_formula {n d : ℕ} (f : Profile n) (g : Profile (n+d)) :
    projection (transform d f) g =
      (∑ p : Nat.Partition n, f p * ∑ a : Alloc p d,
        weight p a * g (shape p a) * density (shape p a)) / hall g g := by
  classical
  unfold projection
  congr 1
  change (∑ q : Nat.Partition (n+d), transform d f q * g q * density q) = _
  simp only [transform,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  simp_rw [mul_assoc,Finset.sum_mul]
  rw [← Finset.mul_sum,Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  simp [ite_mul]

/-- Projection extracts a coefficient in any orthogonal expansion. -/
theorem extracts {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (b : ι → Profile n) (c : ι → ℚ) (j : ι)
    (perp : ∀ i, i ≠ j → hall (b i) (b j) = 0) (hn : hall (b j) (b j) ≠ 0) :
    projection (fun p => ∑ i, c i * b i p) (b j) = c j := by
  unfold projection
  rw [div_eq_iff hn]
  calc
    _ = ∑ i, c i * hall (b i) (b j) := by
      unfold hall
      simp only [Finset.mul_sum,Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro p _
      ring
    _ = _ := by
      apply Finset.sum_eq_single j
      · intro i _ hij
        rw [perp i hij,mul_zero]
      · simp

lemma odd_double (n : ℕ) : oddProduct n = Nat.doubleFactorial (2*n-1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [oddProduct,ih,show 2*(n+1+1)-1 = (2*(n+1)-1)+2 by omega,Nat.doubleFactorial_add_two]
      congr 1

theorem row_double {n d : ℕ} (hn : 0 < n) :
    projection (transform d (row n)) (row (n+d)) =
      ((n+d-1).choose (n-1) : ℚ) * Nat.doubleFactorial (2*n-1) /
        Nat.doubleFactorial (2*(n+d)-1) := by
  simpa only [odd_double] using row_coefficient (d:=d) hn
end
end Conjectures.Zonal
theorem OMA.solution : type_of% @OMA.S_mo_393308.main :=
  ⟨Conjectures.Zonal.mobius_cancel, Conjectures.Zonal.substituted_power,
   fun _ _ f g => Conjectures.Zonal.general_formula f g,
   fun _ _ h => Conjectures.Zonal.row_double h,
   fun _ _ h => Conjectures.Zonal.col_coefficient h⟩
