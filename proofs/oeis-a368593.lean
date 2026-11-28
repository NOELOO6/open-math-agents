import OMAStatements.S_oeis_a368593
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! Hanna's parity conjecture follows by reducing the defining equations
over the integers to A = 1 + X A² over the field with two elements. -/

namespace HannaParity
open PowerSeries OMA.S_oeis_a368593
open scoped PowerSeries

private noncomputable def oddPart (A : ℤ⟦X⟧) : ℤ⟦X⟧ :=
  mk fun n => if Even n then 0 else coeff n A

private theorem neg_eq (A : ℤ⟦X⟧) : negArg A = A-2*oddPart A := by
  rw [two_mul]
  ext n
  simp only [negArg, coeff_mk, map_sub, map_add, oddPart]
  rcases Nat.even_or_odd n with h | h
  · simp [h,h.neg_one_pow]
  · simp [Nat.not_even_iff_odd.mpr h,h.neg_one_pow]

private abbrev reduce₂ := PowerSeries.map (Int.castRingHom (ZMod 2))

private theorem in_char_two {A : ℤ⟦X⟧} (ha : IsA368593 A) :
    reduce₂ A = 1 + X * (reduce₂ A)^2 := by
  obtain ⟨S, _, hs, ha⟩ := ha
  rw [neg_eq] at hs ha
  let O := oddPart A
  have two_ne : (2 : ℤ⟦X⟧) ≠ 0 := by
    intro h
    have h' := congrArg (constantCoeff (R := ℤ)) h
    norm_num [map_ofNat] at h'
  have sq : S^2 = A^4 + 2*(-2*A^3*O+6*A^2*O^2-8*A*O^3+4*O^4) := by
    apply mul_left_cancel₀ two_ne
    dsimp only [O]
    linear_combination hs
  have eqA : A = 1 + 2*X*O*(A-O) + X*S := by
    apply mul_left_cancel₀ two_ne
    dsimp only [O]
    linear_combination ha
  have hz : (2 : (ZMod 2)⟦X⟧) = 0 := by
    rw [← map_ofNat (C (R := ZMod 2)) 2, show (2 : ZMod 2) = 0 by decide, map_zero]
  have hsq := congrArg reduce₂ sq
  have hA := congrArg reduce₂ eqA
  simp only [map_pow,map_add,map_mul,map_ofNat,map_one,hz, zero_mul, add_zero,
    zero_add, map_X] at hsq hA
  have hS : reduce₂ S = (reduce₂ A)^2 := by
    have h₁ : reduce₂ S ^ 2 = ((reduce₂ A)^2)^2 := by simpa [← pow_mul] using hsq
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h₁ with e | e
    · exact e
    · linear_combination e - ((reduce₂ A)^2)*hz
  calc
    reduce₂ A = 1+X*reduce₂ S := hA
    _ = _ := by rw [hS]

private theorem square_expand (f : (ZMod 2)⟦X⟧) :
    f^2 = expand 2 (by decide) f := by
  have h := MvPowerSeries.map_frobenius_expand (R := ZMod 2) (f := f) 2 (by decide)
  rw [ZMod.frobenius_zmod, MvPowerSeries.map_id] at h
  exact h.symm

private theorem support {f : (ZMod 2)⟦X⟧} (hf : f = 1+X*f^2) (n : ℕ) :
    coeff n f = 1 ↔ ∃ k : ℕ, n+1 = 2^k := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      have h₀ := congrArg (constantCoeff (R := ZMod 2)) hf
      simp at h₀
      simp [coeff_zero_eq_constantCoeff_apply,h₀]
      exact ⟨0,rfl⟩
    | succ m =>
      have h₁ := congrArg (coeff (R := ZMod 2) (m+1)) hf
      simp only [map_add,coeff_one,Nat.succ_ne_zero,↓reduceIte,zero_add,
        coeff_succ_X_mul,square_expand] at h₁
      rcases Nat.even_or_odd m with ⟨j,hj⟩ | ⟨j,hj⟩
      · rw [show m=2*j by omega, coeff_expand_mul] at h₁
        rw [show m=2*j by omega, h₁, ih j (by omega)]
        constructor
        · rintro ⟨k,hk⟩
          exact ⟨k+1,by rw [pow_succ,← hk]; omega⟩
        · rintro ⟨k,hk⟩
          cases k with
          | zero => simp at hk
          | succ k =>
            rw [pow_succ] at hk
            exact ⟨k,by omega⟩
      · rw [coeff_expand_of_not_dvd _ _ _ (by omega)] at h₁
        rw [h₁]
        constructor
        · intro h; exact False.elim (zero_ne_one h)
        · rintro ⟨k,hk⟩
          cases k with
          | zero => simp at hk
          | succ k => rw [pow_succ] at hk; omega

theorem parity {A : ℤ⟦X⟧} (ha : IsA368593 A) (n : ℕ) :
    coeff n A % 2 = 1 ↔ ∃ k : ℕ, n = 2^k-1 := by
  have h := support (in_char_two ha) n
  rw [reduce₂,coeff_map] at h
  have cast_iff (z : ℤ) : z % 2 = 1 ↔ (z : ZMod 2) = 1 := by
    rw [ZMod.intCast_eq_one_iff_odd, Int.odd_iff]
  rw [cast_iff]
  apply h.trans
  apply exists_congr
  intro k
  have := Nat.two_pow_pos k
  omega

end HannaParity

theorem OMA.solution : type_of% @OMA.S_oeis_a368593.main := by
  intro A ha n
  exact HannaParity.parity ha n
