import OMAStatements.S_arxiv_2602_07220

open Set Metric
open scoped InnerProductSpace

namespace DisproofArxiv260207220

open OMA.S_arxiv_2602_07220

private abbrev S1 := Space 1

private noncomputable def c : S1 := WithLp.toLp 2 (fun _ : Fin 1 => (1 : ℂ))

private lemma norm_c : ‖c‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [c]

private def K0 : Set S1 := closedBall (0 : S1) 1

private noncomputable def K1 : Set S1 := closedBall c 1

private lemma nonempty_interior_closedBall (x : S1) :
    (interior (closedBall x (1 : ℝ))).Nonempty :=
  ⟨x, interior_maximal ball_subset_closedBall isOpen_ball (mem_ball_self zero_lt_one)⟩

private lemma norm_rotate (z : Fin 1 → ℂ) (hz : ∀ i, ‖z i‖ = 1) (x : S1) :
    ‖rotate z x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [rotate, hz i]

private lemma toric_K0 : Toric K0 := by
  intro z hz
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    change dist (rotate z x) 0 ≤ 1
    rw [dist_zero_right, norm_rotate z hz x]
    simpa [K0, dist_zero_right] using hx
  · intro hy
    refine ⟨rotate (fun i => (z i)⁻¹) y, ?_, ?_⟩
    · change dist (rotate (fun i => (z i)⁻¹) y) 0 ≤ 1
      have hz' : ∀ i, ‖(z i)⁻¹‖ = 1 := fun i => by simp [hz i]
      rw [dist_zero_right, norm_rotate _ hz' y]
      simpa [K0, dist_zero_right] using hy
    · ext i
      have hzi : z i ≠ 0 := by
        intro h0
        have := hz i
        simp [h0] at this
      simp [rotate, mul_inv_cancel_left₀ hzi]

private lemma translate_isSymplectic (v : S1) : IsSymplectic (fun x : S1 => x + v) := by
  refine ⟨contDiff_id.add contDiff_const,
    ⟨fun x => x - v, contDiff_id.sub contDiff_const, fun x => add_sub_cancel_right x v,
      fun x => sub_add_cancel x v⟩, ?_⟩
  intro x u w
  have hf : fderiv ℝ (fun y : S1 => y + v) x = ContinuousLinearMap.id ℝ S1 :=
    ((hasFDerivAt_id x).add_const v).fderiv
  simp [hf]

private lemma comp_isSymplectic {f g : S1 → S1} (hf : IsSymplectic f) (hg : IsSymplectic g) :
    IsSymplectic (f ∘ g) := by
  rcases hf with ⟨hf_cd, ⟨finv, hfinv_cd, hfl, hfr⟩, hf_sp⟩
  rcases hg with ⟨hg_cd, ⟨ginv, hginv_cd, hgl, hgr⟩, hg_sp⟩
  refine ⟨hf_cd.comp hg_cd, ⟨ginv ∘ finv, hginv_cd.comp hfinv_cd, hfl.comp hgl, hfr.comp hgr⟩, ?_⟩
  intro x u w
  have hdf : DifferentiableAt ℝ f (g x) := hf_cd.differentiable (by simp) (g x)
  have hdg : DifferentiableAt ℝ g x := hg_cd.differentiable (by simp) x
  rw [fderiv_comp x hdf hdg]
  simp only [ContinuousLinearMap.comp_apply]
  rw [hf_sp (g x) (fderiv ℝ g x u) (fderiv ℝ g x w), hg_sp x u w]

private lemma K1_eq_translate : K1 = (fun x : S1 => x + c) '' K0 := by
  ext y
  constructor
  · intro hy
    refine ⟨y - c, ?_, sub_add_cancel y c⟩
    change dist (y - c) 0 ≤ 1
    simpa [K1, dist_eq_norm] using hy
  · rintro ⟨x, hx, rfl⟩
    change dist (x + c) c ≤ 1
    simpa [K0, dist_eq_norm] using hx

private lemma directionalWidth_translate (K : Set S1) (v u : S1) :
    directionalWidth ((fun x => x + v) '' K) u = directionalWidth K u := by
  unfold directionalWidth
  congr 1
  ext r
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    refine ⟨x, hx, y, hy, ?_⟩
    simp [add_sub_add_right_eq_sub]
  · rintro ⟨x, hx, y, hy, rfl⟩
    refine ⟨x + v, ⟨x, hx, rfl⟩, y + v, ⟨y, hy, rfl⟩, ?_⟩
    simp [add_sub_add_right_eq_sub]

private lemma meanWidth_K1 : meanWidth K1 = meanWidth K0 := by
  unfold meanWidth
  rw [K1_eq_translate]
  simp_rw [directionalWidth_translate]

private lemma rotate_neg_one (x : S1) : rotate (fun _ : Fin 1 => (-1 : ℂ)) x = -x := by
  ext i
  simp [rotate]

end DisproofArxiv260207220

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2602_07220.main) := by
  intro hmain
  have h0 := hmain 1 Nat.zero_lt_one DisproofArxiv260207220.K0
    (isCompact_closedBall 0 1) (convex_closedBall 0 1)
    (DisproofArxiv260207220.nonempty_interior_closedBall 0)
  have hmin0 : OMA.S_arxiv_2602_07220.MinimalWidth DisproofArxiv260207220.K0 := by
    apply h0.mpr
    refine ⟨LinearIsometryEquiv.refl ℂ DisproofArxiv260207220.S1, ?_⟩
    simpa using DisproofArxiv260207220.toric_K0
  have hmin1 : OMA.S_arxiv_2602_07220.MinimalWidth DisproofArxiv260207220.K1 := by
    intro f hf
    rw [DisproofArxiv260207220.meanWidth_K1, DisproofArxiv260207220.K1_eq_translate,
      ← Set.image_comp]
    exact hmin0 (f ∘ fun x => x + DisproofArxiv260207220.c)
      (DisproofArxiv260207220.comp_isSymplectic hf
        (DisproofArxiv260207220.translate_isSymplectic DisproofArxiv260207220.c))
  have h1 := hmain 1 Nat.zero_lt_one DisproofArxiv260207220.K1
    (isCompact_closedBall DisproofArxiv260207220.c 1)
    (convex_closedBall DisproofArxiv260207220.c 1)
    (DisproofArxiv260207220.nonempty_interior_closedBall DisproofArxiv260207220.c)
  rcases h1.mp hmin1 with ⟨Q, hQ⟩
  have hrot := hQ (fun _ : Fin 1 => (-1 : ℂ)) (by simp)
  have hx_mem : (2 : ℝ) • DisproofArxiv260207220.c ∈ DisproofArxiv260207220.K1 := by
    change dist ((2 : ℝ) • DisproofArxiv260207220.c) DisproofArxiv260207220.c ≤ 1
    rw [dist_eq_norm]
    have hsub : (2 : ℝ) • DisproofArxiv260207220.c - DisproofArxiv260207220.c =
        DisproofArxiv260207220.c := by
      rw [two_smul, add_sub_cancel_right]
    rw [hsub, DisproofArxiv260207220.norm_c]
  have hneg_mem : -(Q ((2 : ℝ) • DisproofArxiv260207220.c)) ∈
      Q '' DisproofArxiv260207220.K1 := by
    rw [← hrot]
    refine ⟨Q ((2 : ℝ) • DisproofArxiv260207220.c), ⟨_, hx_mem, rfl⟩, ?_⟩
    exact DisproofArxiv260207220.rotate_neg_one _
  rcases hneg_mem with ⟨y, hy, hyQ⟩
  have hy_eq : y = -((2 : ℝ) • DisproofArxiv260207220.c) := by
    apply Q.injective
    rw [hyQ, map_neg]
  rw [hy_eq] at hy
  change dist (-((2 : ℝ) • DisproofArxiv260207220.c)) DisproofArxiv260207220.c ≤ 1 at hy
  rw [dist_eq_norm] at hy
  have h3 : -((2 : ℝ) • DisproofArxiv260207220.c) - DisproofArxiv260207220.c =
      (-3 : ℝ) • DisproofArxiv260207220.c := by
    module
  rw [h3, norm_smul, Real.norm_eq_abs, DisproofArxiv260207220.norm_c] at hy
  norm_num at hy
