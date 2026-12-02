import OMAReductions.R_Erdos101_erdos_101_R4_H2_R2_H1_R2_H1_R2
import Mathlib

/-!
# Proof of `Erdos101.erdos_101.R4.H2.R2.H1.R2.H1.R2.H3`

Any nonzero bivariate polynomial `F` of total degree at most `d` vanishing on a
`c`-fraction of the fibers `S a` provides a nonzero coefficient vector
annihilating the monomial evaluation rows of every transversal chosen from the
covered fibers, forcing linear dependence on at least `(c * |A|)^((d+2)^2)` tuples.
-/

-- Credit: @NOELOO6

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R4_H2_R2_H1_R2_H1_R2.H3 := by
  classical
  intro α A S d c hc F hF hdeg hmass
  intro k I
  let Acov : Finset α := A.filter (fun a => ∀ p ∈ S a, MvPolynomial.eval (fun j => p j) F = 0)
  let AcovSub : Finset ↥A := Finset.univ.filter (fun a : ↥A => a.val ∈ Acov)
  have hAcovSub_card : AcovSub.card = Acov.card := by
    have hbij : AcovSub.image Subtype.val = Acov := by
      ext a
      simp only [AcovSub, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨x, _⟩, hx, rfl⟩; exact hx
      · intro ha; exact ⟨⟨a, (Finset.mem_filter.mp ha).1⟩, ha, rfl⟩
    rw [← hbij, Finset.card_image_of_injective _ Subtype.val_injective]
  let Good : Finset (I → ↥A) := Fintype.piFinset (fun _ : I => AcovSub)
  have hGood_card : Good.card = Acov.card ^ (k * k) := by
    dsimp only [Good]
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, hAcovSub_card]
    simp [I]
  let φ : I → (Fin 2 →₀ ℕ) := fun j => Finsupp.single 0 j.1.val + Finsupp.single 1 j.2.val
  have hφ_apply : ∀ j : I, φ j 0 = j.1.val ∧ φ j 1 = j.2.val := by
    intro j
    dsimp only [φ]
    simp
  have hφ_inj : Function.Injective φ := by
    intro j₁ j₂ heq
    have h0 : φ j₁ 0 = φ j₂ 0 := congrArg (fun f => f 0) heq
    have h1 : φ j₁ 1 = φ j₂ 1 := congrArg (fun f => f 1) heq
    rw [(hφ_apply j₁).1, (hφ_apply j₂).1] at h0
    rw [(hφ_apply j₁).2, (hφ_apply j₂).2] at h1
    exact Prod.ext (Fin.ext h0) (Fin.ext h1)
  have hsupp_sub : F.support ⊆ Finset.univ.image φ := by
    intro m hm
    have hle : m.sum (fun _ e => e) ≤ d := le_trans (MvPolynomial.le_totalDegree hm) hdeg
    have hsum : m.sum (fun _ e => e) = m 0 + m 1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
    have hm0 : m 0 < k := by dsimp only [k]; omega
    have hm1 : m 1 < k := by dsimp only [k]; omega
    refine Finset.mem_image.mpr ⟨(⟨m 0, hm0⟩, ⟨m 1, hm1⟩), Finset.mem_univ _, ?_⟩
    ext x
    fin_cases x <;> simp [φ]
  let v : I → ℝ := fun j => MvPolynomial.coeff (φ j) F
  have hv_ne : ∃ j0 : I, v j0 ≠ 0 := by
    obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hF
    obtain ⟨j0, _, hj0⟩ := Finset.mem_image.mp (hsupp_sub hm)
    refine ⟨j0, ?_⟩
    dsimp only [v]
    rw [hj0]
    exact MvPolynomial.mem_support_iff.mp hm
  have hGood_sub : Good ⊆ Finset.univ.filter (fun t : I → ↥A =>
      ∀ p : I → EuclideanSpace ℝ (Fin 2), (∀ i, p i ∈ S (t i).val) →
        ¬ LinearIndependent ℝ (fun i (j : I) => (p i 0) ^ j.1.val * (p i 1) ^ j.2.val)) := by
    intro t ht
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    intro p hp hli
    let M : I → (I → ℝ) := fun i j => (p i 0) ^ j.1.val * (p i 1) ^ j.2.val
    let L : (I → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun w => ∑ j : I, w j * v j
        map_add' := fun w₁ w₂ => by
          simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
        map_smul' := fun r w => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum] }
    have hLM : ∀ i : I, L (M i) = 0 := by
      intro i
      have hti : (t i).val ∈ Acov := (Finset.mem_filter.mp (Fintype.mem_piFinset.mp ht i)).2
      have heval : MvPolynomial.eval (fun r => p i r) F = 0 :=
        (Finset.mem_filter.mp hti).2 (p i) (hp i)
      dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk, M, v]
      rw [← heval, MvPolynomial.eval_eq']
      have h1 :
          ∑ m ∈ F.support, MvPolynomial.coeff m F * ∏ r : Fin 2, (p i r) ^ m r =
          ∑ m ∈ Finset.univ.image φ, MvPolynomial.coeff m F * ∏ r : Fin 2, (p i r) ^ m r := by
        refine Finset.sum_subset hsupp_sub ?_
        intro m _ hmnot
        rw [MvPolynomial.notMem_support_iff.mp hmnot, zero_mul]
      rw [h1, Finset.sum_image (fun x _ y _ h => hφ_inj h)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Fin.prod_univ_two, (hφ_apply j).1, (hφ_apply j).2, mul_comm]
    have hspan : Submodule.span ℝ (Set.range M) = ⊤ :=
      hli.span_eq_top_of_card_eq_finrank (by simp [I])
    have hLv : L v = 0 := by
      have hv_mem : v ∈ Submodule.span ℝ (Set.range M) := by rw [hspan]; trivial
      have hsub : Submodule.span ℝ (Set.range M) ≤ LinearMap.ker L := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        exact hLM i
      exact hsub hv_mem
    obtain ⟨j0, hj0⟩ := hv_ne
    have hsq_pos : 0 < v j0 * v j0 := mul_self_pos.mpr hj0
    have hsum_ge : v j0 * v j0 ≤ ∑ j : I, v j * v j :=
      Finset.single_le_sum (fun j _ => mul_self_nonneg (v j)) (Finset.mem_univ j0)
    change ∑ j : I, v j * v j = 0 at hLv
    linarith
  have hcard_le : (Good.card : ℝ) ≤ ((Finset.univ.filter (fun t : I → ↥A =>
      ∀ p : I → EuclideanSpace ℝ (Fin 2), (∀ i, p i ∈ S (t i).val) →
        ¬ LinearIndependent ℝ (fun i (j : I) => (p i 0) ^ j.1.val * (p i 1) ^ j.2.val))).card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card hGood_sub)
  have hpow_le : c ^ (k * k) * (A.card : ℝ) ^ (k * k) ≤ (Acov.card : ℝ) ^ (k * k) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (le_of_lt hc) (Nat.cast_nonneg _)) hmass (k * k)
  have hGood_cast : (Good.card : ℝ) = (Acov.card : ℝ) ^ (k * k) := by
    rw [hGood_card, Nat.cast_pow]
  linarith
