import OMAStatements.S_mo_478653

/-!
# Proof of `mo-478653`: Squared quadratic Gauss sum over a binary linear subspace

We prove `OMA.S_mo_478653.main`: for any subspace `S : Submodule (ZMod 2) (Fin n → ZMod 2)` and
quadratic form `q : QuadraticForm (ZMod 2) (Fin n → ZMod 2)`,
`quadraticSum (q.comp S.subtype) ^ 2 = (Nat.card S : ℤ) * radicalSum (q.comp S.subtype)`.

## Proof outline
1. Verify `sign (u + v) = sign u * sign v` on `ZMod 2` by `fin_cases`.
2. For any finite `ZMod 2`-vector space `V` and `Q : QuadraticForm (ZMod 2) V`, the polar bilinear
   form satisfies `Q.polarBilin x y = Q (x + y) - Q x - Q y`, which in characteristic `2` gives
   `Q y + Q (y + x) = Q x + Q.polarBilin x y`, hence
   `sign (Q y) * sign (Q (y + x)) = sign (Q x) * sign (Q.polarBilin x y)`.
3. Expanding `quadraticSum Q ^ 2`, shifting the inner summation variable `z ↦ y + x`, and
   swapping sums yields `∑ x : V, sign (Q x) * ∑ y : V, sign (Q.polarBilin x y)`.
4. For each `x : V`, `y ↦ Q.polarBilin x y` is linear, so `∑ y : V, sign (Q.polarBilin x y)` equals
   `Fintype.card V` when `∀ y, Q.polarBilin x y = 0` and vanishes otherwise (shifting by any `y₀`
   with `Q.polarBilin x y₀ = 1` negates the sum). Factoring out `(Nat.card V : ℤ)` yields the
   identity.
-/

namespace MO478653

open OMA.S_mo_478653
open scoped BigOperators Classical

lemma sign_add (u v : ZMod 2) : sign (u + v) = sign u * sign v := by
  fin_cases u <;> fin_cases v <;> decide

lemma zmod2_add_self (u : ZMod 2) : u + u = 0 := by
  fin_cases u <;> decide

lemma zmod2_eq_one_of_ne_zero {u : ZMod 2} (hu : u ≠ 0) : u = 1 := by
  fin_cases u
  · exact (hu rfl).elim
  · rfl

lemma quad_shift_identity {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (Q : QuadraticForm (ZMod 2) V) (x y : V) :
    sign (Q y) * sign (Q (y + x)) = sign (Q x) * sign (Q.polarBilin x y) := by
  have hpol : Q.polarBilin x y = Q (x + y) - Q x - Q y := by
    simp [QuadraticMap.polar]
  have hsum : Q (y + x) = Q x + Q y + Q.polarBilin x y := by
    rw [add_comm y x, hpol]
    abel
  have hadd : Q y + Q (y + x) = Q x + Q.polarBilin x y := by
    calc
      Q y + Q (y + x) = (Q y + Q y) + Q x + Q.polarBilin x y := by rw [hsum]; abel
      _ = Q x + Q.polarBilin x y := by rw [zmod2_add_self, zero_add]
  rw [← sign_add, hadd, sign_add]

lemma sum_polarBilin_sign {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    (Q : QuadraticForm (ZMod 2) V) (x : V) :
    ∑ y : V, sign (Q.polarBilin x y) =
      if ∀ y : V, Q.polarBilin x y = 0 then (Fintype.card V : ℤ) else 0 := by
  by_cases hrad : ∀ y : V, Q.polarBilin x y = 0
  · rw [if_pos hrad]
    have h1 : ∀ y : V, sign (Q.polarBilin x y) = 1 := fun y => by rw [hrad y]; decide
    calc
      ∑ y : V, sign (Q.polarBilin x y) = ∑ _y : V, (1 : ℤ) :=
        Finset.sum_congr rfl fun y _ => h1 y
      _ = (Fintype.card V : ℤ) := by simp
  · rw [if_neg hrad]
    push Not at hrad
    obtain ⟨y₀, hy₀⟩ := hrad
    have hy₀1 : Q.polarBilin x y₀ = 1 := zmod2_eq_one_of_ne_zero hy₀
    have hsign_y₀ : sign (Q.polarBilin x y₀) = -1 := by rw [hy₀1]; decide
    set S : ℤ := ∑ y : V, sign (Q.polarBilin x y)
    have hshift : S = -S := by
      calc
        S = ∑ y : V, sign (Q.polarBilin x (y + y₀)) :=
          (Equiv.sum_comp (Equiv.addRight y₀) (fun y : V => sign (Q.polarBilin x y))).symm
        _ = ∑ y : V, sign (Q.polarBilin x y + Q.polarBilin x y₀) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [map_add]
        _ = ∑ y : V, sign (Q.polarBilin x y) * (-1) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [sign_add, hsign_y₀]
        _ = -(∑ y : V, sign (Q.polarBilin x y)) := by
          rw [← Finset.sum_mul, mul_neg, mul_one]
        _ = -S := rfl
    omega

lemma quadraticSum_sq_eq {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
    (Q : QuadraticForm (ZMod 2) V) :
    quadraticSum Q ^ 2 = (Nat.card V : ℤ) * radicalSum Q := by
  let _ : Fintype V := Fintype.ofFinite V
  have hq : quadraticSum Q = ∑ x : V, sign (Q x) := rfl
  have hr : radicalSum Q =
      ∑ x : V, if ∀ y : V, Q.polarBilin x y = 0 then sign (Q x) else 0 := by
    unfold radicalSum
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> rfl
  rw [hq, hr, Nat.card_eq_fintype_card, sq, Finset.sum_mul]
  calc
    ∑ y : V, sign (Q y) * ∑ z : V, sign (Q z)
        = ∑ y : V, ∑ z : V, sign (Q y) * sign (Q z) :=
          Finset.sum_congr rfl fun y _ => Finset.mul_sum _ _ _
    _ = ∑ y : V, ∑ x : V, sign (Q y) * sign (Q (y + x)) :=
          Finset.sum_congr rfl fun y _ =>
            (Equiv.sum_comp (Equiv.addLeft y) (fun z : V => sign (Q y) * sign (Q z))).symm
    _ = ∑ x : V, ∑ y : V, sign (Q y) * sign (Q (y + x)) := Finset.sum_comm
    _ = ∑ x : V, ∑ y : V, sign (Q x) * sign (Q.polarBilin x y) :=
          Finset.sum_congr rfl fun x _ =>
            Finset.sum_congr rfl fun y _ => quad_shift_identity Q x y
    _ = ∑ x : V, sign (Q x) * ∑ y : V, sign (Q.polarBilin x y) :=
          Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ x : V, sign (Q x) *
          (if ∀ y : V, Q.polarBilin x y = 0 then (Fintype.card V : ℤ) else 0) :=
          Finset.sum_congr rfl fun x _ => by rw [sum_polarBilin_sign Q x]
    _ = ∑ x : V, (Fintype.card V : ℤ) *
          (if ∀ y : V, Q.polarBilin x y = 0 then sign (Q x) else 0) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          split_ifs <;> ring
    _ = (Fintype.card V : ℤ) *
          ∑ x : V, if ∀ y : V, Q.polarBilin x y = 0 then sign (Q x) else 0 :=
          (Finset.mul_sum _ _ _).symm

/-- Main proof of `OMA.S_mo_478653.main`. -/
theorem main_proof : type_of% @OMA.S_mo_478653.main :=
  fun _ S q => quadraticSum_sq_eq (q.comp S.subtype)

end MO478653

theorem OMA.solution : type_of% @OMA.S_mo_478653.main :=
  MO478653.main_proof
