import OMAStatements.S_mo_382503
import Mathlib

namespace Conjectures.DoubleSchur
export OMA.S_mo_382503 (Laurent Series candidate complete content convolutionPower counterInput embed expSlices exponentialKernel model mulSlice numerator parameter realize reconstruct rows scalarHom schur)
end Conjectures.DoubleSchur

/-! Content products and the two weights which determine them. -/
namespace Conjectures.DoubleSchur
open Finset PowerSeries
noncomputable section
variable {K : Type*} [Field K]



lemma content_one (G : PowerSeries K) :
    content G 0 [1] = C (constantCoeff G) := by simp [content]

lemma content_two (G : PowerSeries K) :
    content G 0 [2] = C (constantCoeff G) * G := by simp [content,Finset.prod_range_succ]

lemma rows_pos {n : ℕ} (p : Nat.Partition n) {r : ℕ} (hr : r ∈ rows p) : 0 < r := by
  apply p.parts_pos
  simpa [rows] using (Multiset.mem_coe.mpr hr : r ∈ ((rows p : List ℕ) : Multiset ℕ))

lemma null_content (G : PowerSeries K) (h : constantCoeff G = 0)
    {n : ℕ} (p : Nat.Partition n) : content G 0 (rows p) = content 0 0 (rows p) := by
  cases he : rows p with
  | nil => rfl
  | cons r rs =>
    have hr : 0 < r := rows_pos p (by rw [he]; simp)
    have hv (T : PowerSeries K) (ht : constantCoeff T=0) :
        (∏ j ∈ range r, rescale ((j : K)-(0:ℕ)) T) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_range.mpr hr : 0 ∈ range r)
      simp [ht]
    simp only [content,hv G h,hv 0 (by simp),zero_mul]




lemma recover_coeff (G : PowerSeries K) (n : ℕ) :
    coeff n (reconstruct (embed (content G 0 [1])) (embed (content G 0 [2]))) =
      constantCoeff G * coeff n G / constantCoeff G := by
  rw [reconstruct,coeff_mk,content_one,content_two]
  change (HahnSeries.ofPowerSeries ℤ K _).coeff (n:ℤ) / (HahnSeries.ofPowerSeries ℤ K _).coeff ((0:ℕ):ℤ) = _
  rw [HahnSeries.ofPowerSeries_apply_coeff,HahnSeries.ofPowerSeries_apply_coeff]
  simp [PowerSeries.coeff_C_mul]

lemma reconstruct_eq (G : PowerSeries K) (h : constantCoeff G ≠ 0) :
    reconstruct (embed (content G 0 [1])) (embed (content G 0 [2])) = G := by
  ext n
  rw [recover_coeff]
  field_simp

lemma reconstruct_zero (G : PowerSeries K) (h : constantCoeff G = 0) :
    reconstruct (embed (content G 0 [1])) (embed (content G 0 [2])) = 0 := by
  ext n
  simp [recover_coeff,h]

end
end Conjectures.DoubleSchur

/-! Jacobi–Trudi evaluation of the two Schur factors in each bidegree. -/
namespace Conjectures.DoubleSchur
open Finset PowerSeries Matrix
noncomputable section
variable {K : Type*} [Field K]



lemma schur_one {R : Type*} [CommRing R] (x : List R) (n : ℕ) :
    schur x [n] = complete x n := by
  unfold schur
  rw [Matrix.det_fin_one]
  simp

lemma schur_one_one {R : Type*} [CommRing R] (x : List R) :
    schur x [1,1] = complete x 1 ^2 - complete x 2 * complete x 0 := by
  unfold schur
  rw [Matrix.det_fin_two]
  simp [pow_two]

def wide : Nat.Partition 2 := Nat.Partition.indiscrete 2
def tall : Nat.Partition 2 := ⟨{1,1}, by simp, by decide⟩

lemma wide_rows : rows wide = [2] := by simp [rows,wide]
lemma tall_rows : rows tall = [1,1] := by
  change ({1,1} : Multiset ℕ).sort (· ≥ ·) = [1,1]
  change (1 ::ₘ ({1} : Multiset ℕ)).sort (· ≥ ·) = _
  have h : ∀ b ∈ ({1} : Multiset ℕ), (1:ℕ) ≥ b := by simp
  exact (Multiset.sort_cons 1 ({1} : Multiset ℕ) (· ≥ ·) h).trans (by simp)

lemma two_shapes (p : Nat.Partition 2) : p = wide ∨ p = tall := by
  let l := p.parts.toList
  have hs : l.sum = 2 := by rw [← Multiset.sum_coe]; simpa [l] using p.parts_sum
  have hp : ∀ j ∈ l, 0 < j := fun j hj => p.parts_pos (Multiset.mem_toList.mp hj)
  have hl : (l : Multiset ℕ) = p.parts := Multiset.coe_toList _
  have hm (s : List ℕ) (h : ∀ j ∈ s, 0 < j) : s.length ≤ s.sum := by
    induction s with
    | nil => simp
    | cons a t ih =>
      have ha := h a (by simp)
      have hh := ih (fun j hj => h j (by simp [hj]))
      simp only [List.length_cons,List.sum_cons]
      omega
  have classify (u : List ℕ) (hs : u.sum = 2) (hp : ∀ j ∈ u, 0 < j) : u = [2] ∨ u = [1,1] := by
    have le := hm u hp
    cases u with
    | nil => simp at hs
    | cons a t =>
      cases t with
      | nil => simp at hs; simp [hs]
      | cons b u =>
        cases u with
        | nil =>
          have ha := hp a (by simp)
          have hb := hp b (by simp)
          simp only [List.sum_cons,List.sum_nil,Nat.add_zero] at hs
          have e : a=1 := by omega
          have e' : b=1 := by omega
          simp [e,e']
        | cons c v => simp only [List.length_cons] at le; omega
  rcases classify l hs hp with h|h
  · left
    exact Nat.Partition.ext (by rw [← hl,h]; simp [wide])
  · right
    exact Nat.Partition.ext (by rw [← hl,h]; rfl)



lemma complete_single {R : Type*} [CommRing R] (a : R) (n : ℕ) :
    complete [a] n = a^n := by
  change (∑ j ∈ range (n+1), a^j * (if n-j=0 then 1 else 0)) = a^n
  rw [Finset.sum_eq_single n]
  · simp
  · intro i hi hne
    have h : n - i ≠ 0 := by have := Finset.mem_range.mp hi; omega
    simp [h]
  · simp

lemma complete_pair {R : Type*} [CommRing R] (a b : R) :
    complete [a,b] 2 = a^2 + a*b + b^2 := by
  change (∑ j ∈ range 3, a^j * complete [b] (2-j)) = _
  simp [complete_single,Finset.sum_range_succ]
  ring

lemma model_one (G : PowerSeries K) : model G 1 1 [1] [1] = (embed (content G 0 [1])) := by
  have hr (p : Nat.Partition 1) : rows p = [1] := by simp [rows]
  simp [model,hr,schur_one,complete_single]

lemma model_two (G : PowerSeries K) (x y : List (Laurent K)) :
    model G 2 2 x y = schur x [2] * schur y [2] * (embed (content G 0 [2])) +
      schur x [1,1] * schur y [1,1] * (embed (content G 0 [1,1])) := by
  classical
  have u : (univ : Finset (Nat.Partition 2)) = {wide,tall} := by
    ext p
    simp [two_shapes p]
  have ne : wide ≠ tall := fun e => by have h := congrArg rows e; simp [wide_rows,tall_rows] at h
  simp [model,u,ne,wide_rows,tall_rows]

lemma model_two_left (G : PowerSeries K) (a b : Laurent K) :
    model G 2 2 [1] [a,b] = (a^2+a*b+b^2) * (embed (content G 0 [2])) := by
  rw [model_two,schur_one,schur_one,schur_one_one]
  simp [complete_single,complete_pair]

lemma model_two_ones (G : PowerSeries K) :
    model G 2 2 [1] [1] = (embed (content G 0 [2])) := by
  rw [model_two,schur_one,schur_one_one]
  simp [complete_single]

end
end Conjectures.DoubleSchur

/-! Recover a candidate from two bidegrees and test every coefficient against it. -/
namespace Conjectures.DoubleSchur
open Finset PowerSeries
noncomputable section
variable {K : Type*} [Field K]


lemma recover_model (G : PowerSeries K) : model (candidate (model G)) = model G := by
  unfold candidate
  rw [model_one,model_two_ones]
  by_cases h : constantCoeff G = 0
  · rw [reconstruct_zero G h]
    funext d e x y
    unfold model
    split
    · apply Finset.sum_congr rfl
      intro p _
      rw [null_content G h p]
    · rfl
  · rw [reconstruct_eq G h]

theorem criterion (F : Series K) :
    (∃ G : PowerSeries K, F = model G) ↔ F = model (candidate F) := by
  constructor
  · rintro ⟨G,rfl⟩
    exact (recover_model G).symm
  · exact fun h => ⟨_,h⟩

theorem unique_nonzero (F : Series K) (G : PowerSeries K) (hf : F=model G)
    (h : constantCoeff G ≠ 0) : candidate F = G := by
  rw [hf,candidate,model_one,model_two_ones,reconstruct_eq G h]




theorem connected_criterion (A : Series K) :
    (∃ G : PowerSeries K, expSlices A = model G) ↔
    expSlices A = model (candidate (expSlices A)) := criterion _

end
end Conjectures.DoubleSchur

/-! A polynomial connected input whose exponential has no content-product expansion. -/
namespace Conjectures.DoubleSchur
open Finset PowerSeries
noncomputable section
variable {K : Type*} [Field K]


lemma parameter_ne : (parameter : Laurent K) ≠ 0 := by
  change HahnSeries.ofPowerSeries ℤ K X ≠ 0
  rw [← (HahnSeries.ofPowerSeries ℤ K).map_zero]
  exact HahnSeries.ofPowerSeries_injective (Γ:=ℤ) (R:=K) |>.ne PowerSeries.X_ne_zero


lemma numerator_coeff (g d : ℕ) (q : K) :
    (numerator g q).coeff d = if g=0 ∧ d=2 then q^2 else 0 := by
  by_cases hg : g=0
  · rw [numerator,if_pos hg,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow]
    by_cases hd : d=2 <;> simp [hg,hd]
  · simp [numerator,hg]

/-- Renormalize the second power sums by qᵣ=h·pᵣ(y).
The connected exponent h⁻¹p₂(x)q₁² is then h·p₂(x)p₁(y)². -/

lemma counter_positive (e : ℕ) (x y : List (Laurent K)) :
    counterInput 0 e x y = 0 := by simp [counterInput]

lemma mul_counter_two (B : Series K) (x y : List (Laurent K)) :
    mulSlice counterInput B 2 2 x y =
      parameter * (x.map (·^2)).sum * y.sum^2 * B 0 0 x y := by
  unfold mulSlice
  rw [Finset.sum_eq_single 2]
  · rw [Finset.sum_eq_single 2]
    · simp [counterInput]
    · intro j _ hj
      simp [counterInput,hj]
    · simp
  · intro i _ hi
    simp [counterInput,hi]
  · simp

lemma exp_counter_two (x y : List (Laurent K)) :
    expSlices counterInput 2 2 x y = parameter * (x.map (·^2)).sum * y.sum^2 := by
  unfold expSlices
  rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ]
  simp only [Finset.sum_range_zero,zero_add,convolutionPower,mul_counter_two]
  simp [mulSlice,counterInput,embed]

theorem polynomial_counterexample :
    ¬ ∃ G : PowerSeries K, expSlices counterInput = model G := by
  rintro ⟨G, hg⟩
  have h1 := congrArg (fun F : Series K => F 2 2 [1] [1,0]) hg
  have h2 := congrArg (fun F : Series K => F 2 2 [1] [1,1]) hg
  change expSlices counterInput 2 2 [1] [1,0] = model G 2 2 [1] [1,0] at h1
  change expSlices counterInput 2 2 [1] [1,1] = model G 2 2 [1] [1,1] at h2
  rw [exp_counter_two,model_two_left] at h1 h2
  simp at h1 h2
  apply (parameter_ne (K:=K))
  linear_combination h2 - 3*h1

end
end Conjectures.DoubleSchur

/-! The counterexample's nonzero one-point generating function is entire. -/
namespace Conjectures.DoubleSchur
open PowerSeries
noncomputable section

theorem entire_numerator (g : ℕ) (q : ℂ) :
    Differentiable ℂ (fun z : ℂ => (numerator g q).eval z) :=
  (numerator g q).differentiable

end
end Conjectures.DoubleSchur

/-! The finite convolution formula is the genuine exponential of the connected bivariate series. -/
namespace Conjectures.DoubleSchur
open Finset PowerSeries
noncomputable section
variable {K : Type*} [Field K] [CharZero K]




omit [CharZero K] in
lemma realize_mul (A B : Series K) (x y : List (Laurent K)) :
    realize (mulSlice A B) x y = realize A x y * realize B x y := by
  apply PowerSeries.ext
  intro d
  apply PowerSeries.ext
  intro e
  simp only [realize,mulSlice,coeff_mk,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,map_sum]

omit [CharZero K] in
lemma realize_power (A : Series K) (x y : List (Laurent K)) (r : ℕ) :
    realize (convolutionPower A r) x y = (realize A x y)^r := by
  induction r with
  | zero =>
    apply PowerSeries.ext
    intro d
    apply PowerSeries.ext
    intro e
    by_cases hd : d=0 <;> by_cases he : e=0 <;> simp [realize,convolutionPower,coeff_one,hd,he]
  | succ r ih => rw [convolutionPower,realize_mul,ih,pow_succ']

lemma kernel_coeff (r : ℕ) :
    coeff r (exponentialKernel (K:=K)) = C (embed (C ((r.factorial : K)⁻¹))) := by
  rw [exponentialKernel,PowerSeries.coeff_map,PowerSeries.coeff_exp]
  have h : algebraMap ℚ K (1 / (r.factorial:ℚ)) = (r.factorial:K)⁻¹ := by simp
  rw [h]
  rfl

theorem actual_exponential (A : Series K) (x y : List (Laurent K))
    (hp : ∀ e, A 0 e x y = 0) :
    realize (expSlices A) x y = (exponentialKernel (K:=K)).subst (realize A x y) := by
  have h0 : constantCoeff (realize A x y) = 0 := by
    apply PowerSeries.ext
    intro e
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp [realize,hp]
  apply PowerSeries.ext
  intro d
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' h0)]
  have hs : Function.support (fun r : ℕ => coeff r (exponentialKernel (K:=K)) •
      coeff d ((realize A x y)^r)) ⊆ (range (d+1) : Set ℕ) := by
    intro r hr
    by_contra h
    have hlt : d < r := by change r ∉ range (d+1) at h; simp only [mem_range] at h; omega
    have hd := pow_dvd_pow_of_dvd (X_dvd_iff.mpr h0) r
    apply hr
    change coeff r (exponentialKernel (K:=K)) • coeff d ((realize A x y)^r) = 0
    rw [(X_pow_dvd_iff.mp hd) d hlt,smul_zero]
  rw [finsum_eq_sum_of_support_subset _ hs]
  apply PowerSeries.ext
  intro e
  simp only [map_sum,kernel_coeff,smul_eq_mul,coeff_C_mul]
  simp_rw [← realize_power]
  simp [realize,expSlices]

end
end Conjectures.DoubleSchur
set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_382503.main :=
  ⟨Conjectures.DoubleSchur.connected_criterion, Conjectures.DoubleSchur.actual_exponential,
   Conjectures.DoubleSchur.numerator_coeff, Conjectures.DoubleSchur.entire_numerator,
   Conjectures.DoubleSchur.polynomial_counterexample (K:=ℂ)⟩
