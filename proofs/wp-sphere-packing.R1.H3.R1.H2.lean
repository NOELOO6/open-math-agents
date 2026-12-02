import OMAReductions.R_wp_sphere_packing_R1_H3_R1

open MeasureTheory OMA.S_wp_sphere_packing OMA.R_wp_sphere_packing_R1

private lemma packing_bounded_finite {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC : IsSpherePacking n C) {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS : Bornology.IsBounded S) : (C ∩ S).Finite := by
  by_contra hinf
  rw [Set.not_finite] at hinf
  obtain ⟨r, hr⟩ := hS.subset_ball (0 : EuclideanSpace ℝ (Fin n))
  have hVpos : 0 < (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  set Bvol := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (max r 0 + 1))).toReal
  obtain ⟨N, hN⟩ := exists_nat_gt (Bvol / (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal)
  obtain ⟨F, hFC, hFcard⟩ := hinf.exists_subset_card_eq N
  have hdisj : (F : Set (EuclideanSpace ℝ (Fin n))).PairwiseDisjoint (fun x => Metric.ball x (1 : ℝ)) := by
    intro x hx y hy hxy
    exact Metric.ball_disjoint_ball (by linarith [hC x (hFC hx).1 y (hFC hy).1 hxy])
  have hsub : (⋃ x ∈ F, Metric.ball x (1 : ℝ)) ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (max r 0 + 1) := by
    intro y hy
    simp only [Set.mem_iUnion, Metric.mem_ball, exists_prop] at hy
    obtain ⟨x, hx, hxy⟩ := hy
    have hxS : dist x 0 < r := hr (hFC hx).2
    rw [Metric.mem_ball]
    calc dist y 0 ≤ dist y x + dist x 0 := dist_triangle y x 0
      _ < 1 + r := by linarith
      _ ≤ max r 0 + 1 := by linarith [le_max_left r 0]
  have hmeas : (N : ENNReal) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) ≤
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (max r 0 + 1)) := by
    calc (N : ENNReal) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
        = (F.card : ENNReal) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by rw [hFcard]
      _ = ∑ x ∈ F, volume (Metric.ball x (1 : ℝ)) := by simp [Measure.addHaar_ball_center]
      _ = volume (⋃ x ∈ F, Metric.ball x (1 : ℝ)) :=
          (measure_biUnion_finset hdisj (fun _ _ => measurableSet_ball)).symm
      _ ≤ volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (max r 0 + 1)) := measure_mono hsub
  have hreal := ENNReal.toReal_mono measure_ball_lt_top.ne hmeas
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hreal
  have hlt : Bvol < (N : ℝ) * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal :=
    (div_lt_iff₀ hVpos).mp hN
  linarith

private lemma fundamentalDomain_translate_disjoint
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    (b : Module.Basis ι ℝ E) {z₁ z₂ : E}
    (hz₁ : z₁ ∈ Submodule.span ℤ (Set.range b))
    (hz₂ : z₂ ∈ Submodule.span ℤ (Set.range b)) (hne : z₁ ≠ z₂) :
    Disjoint ((fun y => -z₁ + y) ⁻¹' ZSpan.fundamentalDomain b)
      ((fun y => -z₂ + y) ⁻¹' ZSpan.fundamentalDomain b) := by
  rw [Set.disjoint_left]
  intro y hy₁ hy₂
  have hmem : z₂ - z₁ ∈ Submodule.span ℤ (Set.range b) := Submodule.sub_mem _ hz₂ hz₁
  have hint : ∀ x ∈ Submodule.span ℤ (Set.range b), ∀ i, ∃ m : ℤ, b.repr x i = m := by
    intro x hx i
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      classical
      exact ⟨if j = i then 1 else 0, by simp [Finsupp.single_apply]⟩
    | zero => exact ⟨0, by simp⟩
    | add x₁ x₂ _ _ ih₁ ih₂ =>
      obtain ⟨m₁, hm₁⟩ := ih₁
      obtain ⟨m₂, hm₂⟩ := ih₂
      exact ⟨m₁ + m₂, by simp [hm₁, hm₂]⟩
    | smul a x _ ih =>
      obtain ⟨m, hm⟩ := ih
      exact ⟨a * m, by simp [hm]⟩
  have hzero : b.repr (z₂ - z₁) = 0 := by
    ext i
    have h1 : b.repr (-z₁ + y) i ∈ Set.Ico (0 : ℝ) 1 := hy₁ i
    have h2 : b.repr (-z₂ + y) i ∈ Set.Ico (0 : ℝ) 1 := hy₂ i
    have hsub : b.repr (z₂ - z₁) i = b.repr (-z₁ + y) i - b.repr (-z₂ + y) i := by
      have : z₂ - z₁ = (-z₁ + y) - (-z₂ + y) := by abel
      rw [this, map_sub, Finsupp.coe_sub, Pi.sub_apply]
    obtain ⟨m, hm⟩ := hint (z₂ - z₁) hmem i
    have hlt1 : (m : ℝ) < 1 := by linarith [h1.2, h2.1, hsub, hm]
    have hgt1 : (-1 : ℝ) < (m : ℝ) := by linarith [h1.1, h2.2, hsub, hm]
    have hm_lt : m < 1 := by exact_mod_cast hlt1
    have hm_gt : -1 < m := by exact_mod_cast hgt1
    have hm0 : m = 0 := by omega
    rw [show (0 : ι →₀ ℝ) i = 0 from rfl, hm, hm0]
    norm_num
  have hdiff0 : z₂ - z₁ = 0 := b.repr.map_eq_zero_iff.mp hzero
  exact hne (sub_eq_zero.mp hdiff0).symm

private lemma norm_le_of_mem_fundamentalDomain
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    (b : Module.Basis ι ℝ E) {u : E} (hu : u ∈ ZSpan.fundamentalDomain b) :
    ‖u‖ ≤ ∑ i, ‖b i‖ := by
  have hsum : u = ∑ i, b.repr u i • b i := (b.sum_repr u).symm
  rw [hsum]
  calc ‖∑ i, b.repr u i • b i‖
      ≤ ∑ i, ‖b.repr u i • b i‖ := norm_sum_le _ _
    _ = ∑ i, |b.repr u i| * ‖b i‖ := by simp [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ i, 1 * ‖b i‖ := by
        apply Finset.sum_le_sum
        intro i _
        have hi := hu i
        have habs : |b.repr u i| ≤ 1 := by
          rw [abs_of_nonneg hi.1]
          exact hi.2.le
        exact mul_le_mul_of_nonneg_right habs (norm_nonneg _)
    _ = ∑ i, ‖b i‖ := by simp

theorem OMA.solution : OMA.R_wp_sphere_packing_R1_H3_R1.H2 := by
  classical
  intro L D hL hD hcount C hC
  let E := EuclideanSpace ℝ (Fin 6)
  let M : Matrix (Fin 6) (Fin 6) ℝ := Matrix.diagonal (fun _ : Fin 6 => L)
  have hdet : M.det = L ^ 6 := by
    simp [M, Matrix.det_diagonal]
  have hdet_ne : M.det ≠ 0 := by
    rw [hdet]
    positivity
  obtain ⟨b, hb, hvol⟩ := exists_basis_of_det_ne_zero M hdet_ne
  have hvol_eq : volume (ZSpan.fundamentalDomain b) = ENNReal.ofReal (L ^ 6) := by
    rw [hvol, hdet, abs_of_pos (pow_pos hL 6)]
  have hcoord : ∀ u : E, u ∈ ZSpan.fundamentalDomain b →
      ∀ i : Fin 6, u i ∈ Set.Icc (0 : ℝ) L := by
    intro u hu i
    have hsum : u = ∑ j, b.repr u j • b j := (b.sum_repr u).symm
    have hval : u i = b.repr u i * L := by
      have hsum_i : u i = ∑ j, b.repr u j * (b j) i := by
        have h1 : (WithLp.linearEquiv 2 ℝ (Fin 6 → ℝ)) u =
            (WithLp.linearEquiv 2 ℝ (Fin 6 → ℝ)) (∑ j, b.repr u j • b j) :=
          congrArg (WithLp.linearEquiv 2 ℝ (Fin 6 → ℝ)) hsum
        rw [map_sum] at h1
        have h2 := congrFun h1 i
        rw [Finset.sum_apply] at h2
        simp only [WithLp.linearEquiv_apply, map_smul, Pi.smul_apply, smul_eq_mul] at h2
        exact h2
      rw [hsum_i, Finset.sum_eq_single i]
      · simp [hb, M, Matrix.diagonal]
      · intro j _ hji
        simp [hb, M, Matrix.diagonal, hji]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    rw [hval]
    have hi := hu i
    exact ⟨mul_nonneg hi.1 hL.le, by nlinarith [hi.2]⟩
  set δ : ℝ := ∑ i, ‖b i‖
  have hδ0 : 0 ≤ δ := Finset.sum_nonneg (fun i _ => norm_nonneg _)
  have hVpos : 0 < (volume (Metric.ball (0 : E) 1)).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  have hlim : Filter.Tendsto (fun R : ℝ => D * ((R + 1 + 2 * δ) / R) ^ 6) Filter.atTop (nhds D) := by
    have h1 : Filter.Tendsto (fun R : ℝ => (R + 1 + 2 * δ) / R) Filter.atTop (nhds 1) := by
      have h0 : Filter.Tendsto (fun R : ℝ => 1 + (1 + 2 * δ) / R) Filter.atTop (nhds (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop Filter.tendsto_id)
      rw [add_zero] at h0
      refine h0.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
      field_simp
      ring
    simpa using (h1.pow 6).const_mul D
  unfold upperDensity
  rw [← hlim.limsup_eq]
  refine Filter.limsup_le_limsup ?_ ?_ hlim.isBoundedUnder_le
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
    have hfin_lat : (Metric.closedBall (0 : E) (R + 1 + δ) ∩
        (Submodule.span ℤ (Set.range b) : Set E)).Finite :=
      ZSpan.setFinite_inter b Metric.isBounded_closedBall
    let S : Finset E := hfin_lat.toFinset.filter (fun z =>
      ∃ y ∈ Metric.ball (0 : E) (R + 1), (ZSpan.floor b y : E) = z)
    have hS_lat : ∀ z ∈ S, z ∈ Submodule.span ℤ (Set.range b) := by
      intro z hz
      have hz' := (Finset.mem_filter.mp hz).1
      exact ((hfin_lat.mem_toFinset).mp hz').2
    have hcell_fin : ∀ z : E, (C ∩ ((fun y => -z + y) ⁻¹' ZSpan.fundamentalDomain b)).Finite := by
      intro z
      refine packing_bounded_finite hC ?_
      rw [Metric.isBounded_iff_subset_ball z]
      refine ⟨δ + 1, fun w hw => ?_⟩
      rw [Metric.mem_ball, dist_eq_norm]
      have hnorm : ‖-z + w‖ ≤ δ := norm_le_of_mem_fundamentalDomain b hw
      have hrew : w - z = -z + w := by abel
      rw [hrew]
      linarith
    have hcell_bound : ∀ z : E,
        (((hcell_fin z).toFinset.card : ℝ) * (volume (Metric.ball (0 : E) 1)).toReal) ≤
          D * L ^ 6 := by
      intro z
      let F : Finset E := (hcell_fin z).toFinset.image (fun x => -z + x)
      have hFcard : F.card = (hcell_fin z).toFinset.card := by
        apply Finset.card_image_of_injective
        intro x₁ x₂ hx
        simpa using hx
      have hFpack : IsSpherePacking 6 (↑F : Set E) := by
        intro u hu v hv huv
        simp only [F, Finset.coe_image, Set.mem_image] at hu hv
        obtain ⟨x, hx, rfl⟩ := hu
        obtain ⟨y, hy, rfl⟩ := hv
        have hxy : x ≠ y := fun h => huv (by rw [h])
        have hxC : x ∈ C := ((hcell_fin z).mem_toFinset.mp hx).1
        have hyC : y ∈ C := ((hcell_fin z).mem_toFinset.mp hy).1
        simpa [dist_eq_norm] using hC x hxC y hyC hxy
      have hFbox : ∀ u ∈ F, ∀ i : Fin 6, u i ∈ Set.Icc (0 : ℝ) L := by
        intro u hu i
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
        exact hcoord (-z + x) ((hcell_fin z).mem_toFinset.mp hx).2 i
      rw [← hFcard]
      exact hcount F hFpack hFbox
    have hcov : ((⋃ x ∈ C, Metric.ball x (1 : ℝ)) ∩ Metric.ball (0 : E) R) ⊆
        ⋃ z ∈ S, ⋃ x ∈ (hcell_fin z).toFinset, Metric.ball x (1 : ℝ) := by
      intro y hy
      obtain ⟨hyC, hyR⟩ := hy
      simp only [Set.mem_iUnion, Metric.mem_ball, exists_prop] at hyC
      obtain ⟨x, hxC, hyx⟩ := hyC
      have hxR1 : x ∈ Metric.ball (0 : E) (R + 1) := by
        rw [Metric.mem_ball] at hyR ⊢
        calc dist x 0 ≤ dist x y + dist y 0 := dist_triangle x y 0
          _ = dist y x + dist y 0 := by rw [dist_comm]
          _ < 1 + R := by linarith
          _ = R + 1 := by ring
      let z : E := (ZSpan.floor b x : E)
      have hzS : z ∈ S := by
        rw [Finset.mem_filter]
        refine ⟨?_, ⟨x, hxR1, rfl⟩⟩
        rw [hfin_lat.mem_toFinset]
        refine ⟨?_, (ZSpan.floor b x).2⟩
        rw [Metric.mem_closedBall, dist_zero_right]
        have hf : ‖ZSpan.fract b x‖ ≤ δ := ZSpan.norm_fract_le b x
        have hz_eq : z = x - ZSpan.fract b x := by
          dsimp [z]
          rw [ZSpan.fract_apply]
          abel
        rw [hz_eq]
        have hxnorm : ‖x‖ < R + 1 := by simpa [Metric.mem_ball, dist_zero_right] using hxR1
        have := norm_sub_le x (ZSpan.fract b x)
        linarith
      have hxz : x ∈ (hcell_fin z).toFinset := by
        rw [(hcell_fin z).mem_toFinset]
        refine ⟨hxC, ?_⟩
        change -z + x ∈ ZSpan.fundamentalDomain b
        have : -z + x = ZSpan.fract b x := by
          dsimp [z]
          rw [ZSpan.fract_apply]
          abel
        rw [this]
        exact ZSpan.fract_mem_fundamentalDomain b x
      simp only [Set.mem_iUnion, exists_prop]
      exact ⟨z, hzS, x, hxz, by simpa [Metric.mem_ball] using hyx⟩
    have hvol_le : volume ((⋃ x ∈ C, Metric.ball x (1 : ℝ)) ∩ Metric.ball (0 : E) R) ≤
        ∑ z ∈ S, ((hcell_fin z).toFinset.card : ENNReal) * volume (Metric.ball (0 : E) 1) := by
      calc volume ((⋃ x ∈ C, Metric.ball x (1 : ℝ)) ∩ Metric.ball (0 : E) R)
          ≤ volume (⋃ z ∈ S, ⋃ x ∈ (hcell_fin z).toFinset, Metric.ball x (1 : ℝ)) :=
            measure_mono hcov
        _ ≤ ∑ z ∈ S, volume (⋃ x ∈ (hcell_fin z).toFinset, Metric.ball x (1 : ℝ)) :=
            measure_biUnion_finset_le _ _
        _ ≤ ∑ z ∈ S, ∑ x ∈ (hcell_fin z).toFinset, volume (Metric.ball x (1 : ℝ)) :=
            Finset.sum_le_sum (fun z _ => measure_biUnion_finset_le _ _)
        _ = ∑ z ∈ S, ((hcell_fin z).toFinset.card : ENNReal) * volume (Metric.ball (0 : E) 1) := by
            simp [Measure.addHaar_ball_center]
    have hsum_ne_top : (∑ z ∈ S, ((hcell_fin z).toFinset.card : ENNReal) *
        volume (Metric.ball (0 : E) 1)) ≠ ⊤ := by
      refine (ENNReal.sum_lt_top.mpr (fun z _ => ?_)).ne
      exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) measure_ball_lt_top
    have hnum_real : (volume ((⋃ x ∈ C, Metric.ball x (1 : ℝ)) ∩ Metric.ball (0 : E) R)).toReal ≤
        (S.card : ℝ) * (D * L ^ 6) := by
      have h1 := ENNReal.toReal_mono hsum_ne_top hvol_le
      rw [ENNReal.toReal_sum (fun z _ =>
        ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) measure_ball_lt_top.ne)] at h1
      calc (volume ((⋃ x ∈ C, Metric.ball x (1 : ℝ)) ∩ Metric.ball (0 : E) R)).toReal
          ≤ ∑ z ∈ S, (((hcell_fin z).toFinset.card : ENNReal) *
              volume (Metric.ball (0 : E) 1)).toReal := h1
        _ = ∑ z ∈ S, ((hcell_fin z).toFinset.card : ℝ) *
              (volume (Metric.ball (0 : E) 1)).toReal := by
            refine Finset.sum_congr rfl (fun z _ => ?_)
            rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]
        _ ≤ ∑ _z ∈ S, (D * L ^ 6) := Finset.sum_le_sum (fun z _ => hcell_bound z)
        _ = (S.card : ℝ) * (D * L ^ 6) := by simp
    have hdisj_cells : (S : Set E).PairwiseDisjoint
        (fun z => (fun y => -z + y) ⁻¹' ZSpan.fundamentalDomain b) := by
      intro z₁ hz₁ z₂ hz₂ hne
      exact fundamentalDomain_translate_disjoint b (hS_lat z₁ hz₁) (hS_lat z₂ hz₂) hne
    have hmeas_cell : ∀ z : E, MeasurableSet ((fun y => -z + y) ⁻¹' ZSpan.fundamentalDomain b) := by
      intro z
      exact (ZSpan.fundamentalDomain_measurableSet b).preimage (measurable_const.add measurable_id)
    have hcells_sub : (⋃ z ∈ S, (fun y => -z + y) ⁻¹' ZSpan.fundamentalDomain b) ⊆
        Metric.ball (0 : E) (R + 1 + 2 * δ) := by
      intro w hw
      simp only [Set.mem_iUnion, Set.mem_preimage, exists_prop] at hw
      obtain ⟨z, hzS, hwz⟩ := hw
      obtain ⟨y, hy, rfl⟩ := (Finset.mem_filter.mp hzS).2
      rw [Metric.mem_ball, dist_zero_right] at hy ⊢
      have hf1 : ‖ZSpan.fract b y‖ ≤ δ := ZSpan.norm_fract_le b y
      have hf2 : ‖-(ZSpan.floor b y : E) + w‖ ≤ δ := norm_le_of_mem_fundamentalDomain b hwz
      have hw_eq : w = y - ZSpan.fract b y + (-(ZSpan.floor b y : E) + w) := by
        rw [ZSpan.fract_apply]
        abel
      rw [hw_eq]
      have h1 := norm_add_le (y - ZSpan.fract b y) (-(ZSpan.floor b y : E) + w)
      have h2 := norm_sub_le y (ZSpan.fract b y)
      linarith
    have hS_vol : (S.card : ENNReal) * ENNReal.ofReal (L ^ 6) ≤
        volume (Metric.ball (0 : E) (R + 1 + 2 * δ)) := by
      calc (S.card : ENNReal) * ENNReal.ofReal (L ^ 6)
          = ∑ z ∈ S, volume ((fun y => -z + y) ⁻¹' ZSpan.fundamentalDomain b) := by
            simp [measure_preimage_add, hvol_eq]
        _ = volume (⋃ z ∈ S, (fun y => -z + y) ⁻¹' ZSpan.fundamentalDomain b) :=
            (measure_biUnion_finset hdisj_cells (fun z _ => hmeas_cell z)).symm
        _ ≤ volume (Metric.ball (0 : E) (R + 1 + 2 * δ)) := measure_mono hcells_sub
    have hS_real : (S.card : ℝ) * L ^ 6 ≤ (volume (Metric.ball (0 : E) (R + 1 + 2 * δ))).toReal := by
      have h1 := ENNReal.toReal_mono measure_ball_lt_top.ne hS_vol
      rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast,
        ENNReal.toReal_ofReal (pow_nonneg hL.le 6)] at h1
    have hRbig : 0 < R + 1 + 2 * δ := by linarith
    have hballR : (volume (Metric.ball (0 : E) R)).toReal =
        R ^ 6 * (volume (Metric.ball (0 : E) 1)).toReal := by
      rw [Measure.addHaar_ball_of_pos volume 0 hR, finrank_euclideanSpace_fin,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hR.le 6)]
    have hballBig : (volume (Metric.ball (0 : E) (R + 1 + 2 * δ))).toReal =
        (R + 1 + 2 * δ) ^ 6 * (volume (Metric.ball (0 : E) 1)).toReal := by
      rw [Measure.addHaar_ball_of_pos volume 0 hRbig, finrank_euclideanSpace_fin,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hRbig.le 6)]
    have hden_pos : 0 < (volume (Metric.ball (0 : E) R)).toReal := by
      rw [hballR]
      positivity
    rw [div_le_iff₀ hden_pos]
    calc (volume ((⋃ x ∈ C, Metric.ball x (1 : ℝ)) ∩ Metric.ball (0 : E) R)).toReal
        ≤ (S.card : ℝ) * (D * L ^ 6) := hnum_real
      _ = D * ((S.card : ℝ) * L ^ 6) := by ring
      _ ≤ D * (volume (Metric.ball (0 : E) (R + 1 + 2 * δ))).toReal :=
          mul_le_mul_of_nonneg_left hS_real hD
      _ = D * ((R + 1 + 2 * δ) / R) ^ 6 * (volume (Metric.ball (0 : E) R)).toReal := by
          rw [hballBig, hballR, div_pow]
          field_simp
  · refine Filter.isCoboundedUnder_le_of_le (x := (0 : ℝ)) Filter.atTop (fun R => ?_)
    exact div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
