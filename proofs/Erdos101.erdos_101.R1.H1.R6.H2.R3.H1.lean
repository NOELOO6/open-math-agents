import OMAReductions.R_Erdos101_erdos_101_R1_H1_R6_H2_R3

/-!
# Proof of `Erdos101.erdos_101.R1.H1.R6.H2.R3.H1`: Packing common four-point pencil blocks

We prove `OMA.R_Erdos101_erdos_101_R1_H1_R6_H2_R3.H1`: given anchors `as : List ℝ²` in `S`, a dense
common-neighbour set `W ⊆ S` with `S.card ≤ D * W.card` and `8 * D * as.length ^ 2 ≤ S.card` where
every `line[ℝ, a, w]` (`a ∈ as`, `w ∈ W`) is a four-point line in `S`, there exist a subset
`U ⊆ W` with `S.card ≤ D * (2 * ((1 + 2 * as.length) * (1 + 3 * as.length))) * U.card` and a
companion selector `f : ℝ² → ℝ² → Fin 2 → ℝ²` choosing two distinct companion points on each
`line[ℝ, a, w]` (`a ∈ as`, `w ∈ U`) outside `U` and `as`, injectively on
`as.toFinset × U × Fin 2`.

## Proof outline
1. Let `A = as.toFinset` (`|A| ≤ m := as.length`) and discard from `W` every `w` lying on
   `line[ℝ, a, b]` for distinct `a, b ∈ A`. Each such line meeting `W` coincides with `line[ℝ, a, w]`
   and hence is a four-point line in `S`, so at most `4 * m ^ 2` neighbours are discarded. Since
   `8 * m ^ 2 ≤ |W|`, the remaining subset `W' ⊆ W` satisfies `|W| ≤ 2 * |W'|`.
2. For each `w ∈ W'` and `a ∈ A`, the line `line[ℝ, a, w]` contains no other anchor from `A`, so
   `comp a w = ((S.filter (· ∈ line[ℝ, a, w])).erase a).erase w` has exact cardinality `2` and avoids
   `A` and `w`. Pick `f a w 0 ≠ f a w 1` enumerating `comp a w`.
3. Define `block w = insert w ((A ×ˢ univ).image (fun v => f v.1 w v.2))`. Each block has size at
   most `1 + 2 * m`, and every point `q : ℝ²` lies in `block w` for at most `1 + 3 * m` centres
   `w ∈ W'` (at most `1` with `w = q`, plus at most `3` per anchor `a ∈ A` along `line[ℝ, a, q]`).
4. Choose a maximum-cardinality subset `U ⊆ W'` with pairwise-disjoint blocks. Maximality yields
   `|W'| ≤ (1 + 2 * m) * (1 + 3 * m) * |U|`, whence the required bound on `|S|`. Block
   disjointness guarantees `f a w i ∉ U` and separates `w` across `U`, while the absence of extra
   anchors on `line[ℝ, a, w]` separates `a` across `A`, establishing full injectivity on
   `A × U × Fin 2`.
-/

namespace Erdos101AnchorBlockPacking

open EuclideanGeometry
open scoped Classical Finset BigOperators
open OMA.R_Erdos101_erdos_101_R1 (four_points line_through)

/-- Main proof of `OMA.R_Erdos101_erdos_101_R1_H1_R6_H2_R3.H1`. -/
theorem main_proof : OMA.R_Erdos101_erdos_101_R1_H1_R6_H2_R3.H1 := by
  intro D hD S W as hS_large has_sub hWS hS_le_DW hW_lines
  let A : Finset ℝ² := as.toFinset
  let m : ℕ := as.length
  have hAm : A.card ≤ m := List.toFinset_card_le as
  have hA_mem : ∀ a : ℝ², a ∈ A ↔ a ∈ as := fun a => List.mem_toFinset
  have hA_sub : ∀ a ∈ A, a ∈ S := fun a ha => has_sub a ((hA_mem a).mp ha)
  have hAW : ∀ a ∈ A, ∀ w ∈ W, a ≠ w ∧ line[ℝ, a, w] ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
    fun a ha w hw => hW_lines a ((hA_mem a).mp ha) w hw
  -- Step 1: Remove points of W lying on secants joining two distinct anchors.
  let badPairs : Finset (ℝ² × ℝ²) := (A ×ˢ A).filter (fun p => p.1 ≠ p.2)
  let badLines : Finset (AffineSubspace ℝ ℝ²) := badPairs.image (fun p => line[ℝ, p.1, p.2])
  let goodBadLines : Finset (AffineSubspace ℝ ℝ²) :=
    badLines.filter (fun L => L ∈ linesWithPointsFor 4 (S : Set ℝ²))
  let bad : Finset ℝ² := W.filter (fun w => ∃ L ∈ badLines, w ∈ L)
  let W' : Finset ℝ² := W \ bad
  have hbad_sub_union : bad ⊆ goodBadLines.biUnion (fun L => S.filter (fun p => p ∈ L)) := by
    intro w hw
    obtain ⟨hwW, L, hL_bad, hwL⟩ := Finset.mem_filter.mp hw
    obtain ⟨p, hp_pairs, rfl⟩ := Finset.mem_image.mp hL_bad
    obtain ⟨hp_prod, hp_ne⟩ := Finset.mem_filter.mp hp_pairs
    obtain ⟨hp1A, _⟩ := Finset.mem_product.mp hp_prod
    obtain ⟨hne_aw, hLaw_4⟩ := hAW p.1 hp1A w hwW
    have hline_eq : line[ℝ, p.1, w] = line[ℝ, p.1, p.2] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ p.1 p.2) hwL hne_aw
    have hL4 : line[ℝ, p.1, p.2] ∈ linesWithPointsFor 4 (S : Set ℝ²) := hline_eq ▸ hLaw_4
    refine Finset.mem_biUnion.mpr ⟨line[ℝ, p.1, p.2], ?_, Finset.mem_filter.mpr ⟨hWS hwW, hwL⟩⟩
    exact Finset.mem_filter.mpr ⟨hL_bad, hL4⟩
  have hbad_card : bad.card ≤ 4 * m ^ 2 := by
    have hfour : ∀ L ∈ goodBadLines, (S.filter (fun p => p ∈ L)).card = 4 :=
      fun L hL => four_points (Finset.mem_filter.mp hL).2
    calc
      bad.card ≤ (goodBadLines.biUnion (fun L => S.filter (fun p => p ∈ L))).card :=
        Finset.card_le_card hbad_sub_union
      _ ≤ ∑ L ∈ goodBadLines, (S.filter (fun p => p ∈ L)).card := Finset.card_biUnion_le
      _ = ∑ _L ∈ goodBadLines, 4 := Finset.sum_congr rfl hfour
      _ = 4 * goodBadLines.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ 4 * badLines.card := Nat.mul_le_mul_left 4 (Finset.card_filter_le _ _)
      _ ≤ 4 * badPairs.card := Nat.mul_le_mul_left 4 Finset.card_image_le
      _ ≤ 4 * (A ×ˢ A).card := Nat.mul_le_mul_left 4 (Finset.card_filter_le _ _)
      _ = 4 * (A.card * A.card) := by rw [Finset.card_product]
      _ ≤ 4 * (m * m) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul hAm hAm)
      _ = 4 * m ^ 2 := by rw [sq]
  have hW_ge_8m2 : 8 * m ^ 2 ≤ W.card := by
    have h1 : D * (8 * m ^ 2) ≤ D * W.card := by
      calc
        D * (8 * m ^ 2) = 8 * D * m ^ 2 := by ring
        _ ≤ S.card := hS_large
        _ ≤ D * W.card := hS_le_DW
    exact Nat.le_of_mul_le_mul_left h1 hD
  have hW_le_2W' : W.card ≤ 2 * W'.card := by
    have hsplit : W'.card + bad.card = W.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    omega
  have hW'_sub_W : W' ⊆ W := Finset.sdiff_subset
  have hW'_sub_S : W' ⊆ S := hW'_sub_W.trans hWS
  -- Step 2: Anchor lines through w ∈ W' meet A only at their defining anchor.
  have hW'_no_anchor : ∀ w ∈ W', ∀ a ∈ A, ∀ b ∈ A, b ∈ line[ℝ, a, w] → b = a := by
    intro w hw a ha b hb hbL
    by_contra hba
    have hab : a ≠ b := Ne.symm hba
    have hline_eq : line[ℝ, a, b] = line[ℝ, a, w] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ a w) hbL hab
    have hw_on_ab : w ∈ line[ℝ, a, b] := by
      rw [hline_eq]
      exact right_mem_affineSpan_pair ℝ a w
    have hL_bad : line[ℝ, a, b] ∈ badLines := by
      refine Finset.mem_image.mpr ⟨(a, b), ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩
    obtain ⟨hwW, hw_nbad⟩ := Finset.mem_sdiff.mp hw
    exact hw_nbad (Finset.mem_filter.mpr ⟨hwW, line[ℝ, a, b], hL_bad, hw_on_ab⟩)
  -- Step 3: Companion pair comp a w and explicit selector f.
  let comp : ℝ² → ℝ² → Finset ℝ² := fun a w =>
    ((S.filter (fun p => p ∈ line[ℝ, a, w])).erase a).erase w
  have hcomp_card : ∀ a ∈ A, ∀ w ∈ W', (comp a w).card = 2 := by
    intro a ha w hw
    have hwW : w ∈ W := hW'_sub_W hw
    obtain ⟨haw, hL4⟩ := hAW a ha w hwW
    have h4 : (S.filter (fun p => p ∈ line[ℝ, a, w])).card = 4 := four_points hL4
    have ha_mem : a ∈ S.filter (fun p => p ∈ line[ℝ, a, w]) :=
      Finset.mem_filter.mpr ⟨hA_sub a ha, left_mem_affineSpan_pair ℝ a w⟩
    have hw_mem : w ∈ (S.filter (fun p => p ∈ line[ℝ, a, w])).erase a :=
      Finset.mem_erase.mpr
        ⟨haw.symm, Finset.mem_filter.mpr ⟨hWS hwW, right_mem_affineSpan_pair ℝ a w⟩⟩
    dsimp only [comp]
    rw [Finset.card_erase_of_mem hw_mem, Finset.card_erase_of_mem ha_mem, h4]
  have hcomp_props : ∀ a ∈ A, ∀ w ∈ W', ∀ q ∈ comp a w,
      q ∈ S ∧ q ≠ w ∧ q ∉ A ∧ q ∈ line[ℝ, a, w] := by
    intro a ha w hw q hq
    obtain ⟨hqw, hq1⟩ := Finset.mem_erase.mp hq
    obtain ⟨hqa, hq2⟩ := Finset.mem_erase.mp hq1
    obtain ⟨hqS, hqL⟩ := Finset.mem_filter.mp hq2
    have hqA : q ∉ A := fun hqA => hqa (hW'_no_anchor w hw a ha q hqA hqL)
    exact ⟨hqS, hqw, hqA, hqL⟩
  let f : ℝ² → ℝ² → Fin 2 → ℝ² := fun a w i =>
    if h : (comp a w).card = 2 then
      let hex := Finset.card_eq_two.mp h
      if i = 0 then hex.choose else hex.choose_spec.choose
    else 0
  have hf_mem : ∀ a ∈ A, ∀ w ∈ W', ∀ i : Fin 2, f a w i ∈ comp a w := by
    intro a ha w hw i
    have hc : (comp a w).card = 2 := hcomp_card a ha w hw
    have hspec := (Finset.card_eq_two.mp hc).choose_spec.choose_spec
    have hmem : ∀ u, u ∈ ({(Finset.card_eq_two.mp hc).choose,
        (Finset.card_eq_two.mp hc).choose_spec.choose} : Finset ℝ²) → u ∈ comp a w :=
      fun u hu => hspec.2.symm ▸ hu
    dsimp only [f]
    rw [dif_pos hc]
    split_ifs
    · exact hmem _ (by simp)
    · exact hmem _ (by simp)
  have hf_inj_fin : ∀ a ∈ A, ∀ w ∈ W', Function.Injective (f a w) := by
    intro a ha w hw i j hij
    have hc : (comp a w).card = 2 := hcomp_card a ha w hw
    have hne : (Finset.card_eq_two.mp hc).choose ≠ (Finset.card_eq_two.mp hc).choose_spec.choose :=
      (Finset.card_eq_two.mp hc).choose_spec.choose_spec.1
    simp only [f, dif_pos hc] at hij
    fin_cases i <;> fin_cases j
    · rfl
    · exfalso; exact hne (by simpa using hij)
    · exfalso; exact hne (by simpa using hij.symm)
    · rfl
  -- Step 4: Blocks and incidence multiplicity bounds.
  let block : ℝ² → Finset ℝ² := fun w =>
    insert w ((A ×ˢ (Finset.univ : Finset (Fin 2))).image (fun v => f v.1 w v.2))
  have hblock_card : ∀ w : ℝ², (block w).card ≤ 1 + 2 * m := by
    intro w
    have h1 : (block w).card ≤
        ((A ×ˢ (Finset.univ : Finset (Fin 2))).image (fun v => f v.1 w v.2)).card + 1 :=
      Finset.card_insert_le _ _
    have h2 : ((A ×ˢ (Finset.univ : Finset (Fin 2))).image (fun v => f v.1 w v.2)).card ≤
        (A ×ˢ (Finset.univ : Finset (Fin 2))).card := Finset.card_image_le
    have h3 : (A ×ˢ (Finset.univ : Finset (Fin 2))).card = A.card * 2 := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    omega
  have hpoint_mult : ∀ q : ℝ², (W'.filter (fun w => q ∈ block w)).card ≤ 1 + 3 * m := by
    intro q
    let Aq : Finset ℝ² :=
      A.filter (fun a => a ≠ q ∧ line[ℝ, a, q] ∈ linesWithPointsFor 4 (S : Set ℝ²))
    let fib : ℝ² → Finset ℝ² := fun a => (S.filter (fun p => p ∈ line[ℝ, a, q])).erase a
    have hsub_q : W'.filter (fun w => q ∈ block w) ⊆ insert q (Aq.biUnion fib) := by
      intro w hw
      obtain ⟨hwW', hq_blk⟩ := Finset.mem_filter.mp hw
      rcases Finset.mem_insert.mp hq_blk with rfl | hq_img
      · exact Finset.mem_insert_self q _
      · obtain ⟨⟨a, i⟩, hai_prod, hfaq⟩ := Finset.mem_image.mp hq_img
        have haA : a ∈ A := (Finset.mem_product.mp hai_prod).1
        have hq_comp : q ∈ comp a w := hfaq ▸ hf_mem a haA w hwW' i
        obtain ⟨_, _, hqA, hqL⟩ := hcomp_props a haA w hwW' q hq_comp
        have haq : a ≠ q := fun h => hqA (h ▸ haA)
        have hline_eq : line[ℝ, a, q] = line[ℝ, a, w] :=
          affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ a w) hqL haq
        obtain ⟨haw, hLaw4⟩ := hAW a haA w (hW'_sub_W hwW')
        have ha_Aq : a ∈ Aq :=
          Finset.mem_filter.mpr ⟨haA, haq, hline_eq.symm ▸ hLaw4⟩
        have hw_fib : w ∈ fib a := by
          refine Finset.mem_erase.mpr ⟨haw.symm, Finset.mem_filter.mpr ⟨hW'_sub_S hwW', ?_⟩⟩
          rw [hline_eq]
          exact right_mem_affineSpan_pair ℝ a w
        exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨a, ha_Aq, hw_fib⟩)
    have hfib_card : ∀ a ∈ Aq, (fib a).card = 3 := by
      intro a ha
      obtain ⟨haA, _, hLaq4⟩ := Finset.mem_filter.mp ha
      have h4 : (S.filter (fun p => p ∈ line[ℝ, a, q])).card = 4 := four_points hLaq4
      have ha_mem : a ∈ S.filter (fun p => p ∈ line[ℝ, a, q]) :=
        Finset.mem_filter.mpr ⟨hA_sub a haA, left_mem_affineSpan_pair ℝ a q⟩
      dsimp only [fib]
      rw [Finset.card_erase_of_mem ha_mem, h4]
    have hstep1 : (W'.filter (fun w => q ∈ block w)).card ≤ (insert q (Aq.biUnion fib)).card :=
      Finset.card_le_card hsub_q
    have hstep2 : (insert q (Aq.biUnion fib)).card ≤ (Aq.biUnion fib).card + 1 :=
      Finset.card_insert_le _ _
    have hstep3 : (Aq.biUnion fib).card ≤ 3 * m := by
      calc
        (Aq.biUnion fib).card ≤ ∑ a ∈ Aq, (fib a).card := Finset.card_biUnion_le
        _ = ∑ _a ∈ Aq, 3 := Finset.sum_congr rfl hfib_card
        _ = 3 * Aq.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ 3 * A.card := Nat.mul_le_mul_left 3 (Finset.card_filter_le _ _)
        _ ≤ 3 * m := Nat.mul_le_mul_left 3 hAm
    omega
  -- Step 5: Choose a maximum-cardinality pairwise-disjoint packing U ⊆ W'.
  let packings : Finset (Finset ℝ²) :=
    W'.powerset.filter (fun U => (U : Set ℝ²).PairwiseDisjoint block)
  have hempty_mem : (∅ : Finset ℝ²) ∈ packings := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset W'), ?_⟩
    simp
  obtain ⟨U, hU_pack, hU_max⟩ := Finset.exists_max_image packings Finset.card ⟨∅, hempty_mem⟩
  obtain ⟨hU_pow, hU_disj⟩ := Finset.mem_filter.mp hU_pack
  have hU_sub_W' : U ⊆ W' := Finset.mem_powerset.mp hU_pow
  have hU_sub_W : U ⊆ W := hU_sub_W'.trans hW'_sub_W
  have hW'_cover :
      W' ⊆ U.biUnion (fun u => (block u).biUnion (fun q => W'.filter (fun w => q ∈ block w))) := by
    intro w hwW'
    have hex_hit : ∃ u ∈ U, ¬ Disjoint (block w) (block u) := by
      by_contra! hall_disj
      have hw_nmem : w ∉ U := by
        intro hwU
        have hnot := Finset.disjoint_left.mp (hall_disj w hwU)
          (Finset.mem_insert_self w _)
        exact hnot (Finset.mem_insert_self w _)
      have hins_disj : ((insert w U : Finset ℝ²) : Set ℝ²).PairwiseDisjoint block := by
        intro x hx y hy hxy
        rcases Finset.mem_insert.mp hx with rfl | hxU <;>
        rcases Finset.mem_insert.mp hy with rfl | hyU
        · exact (hxy rfl).elim
        · exact hall_disj y hyU
        · exact (hall_disj x hxU).symm
        · exact hU_disj hxU hyU hxy
      have hins_pack : insert w U ∈ packings := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hins_disj⟩
        exact Finset.insert_subset_iff.mpr ⟨hwW', hU_sub_W'⟩
      have hle := hU_max (insert w U) hins_pack
      rw [Finset.card_insert_of_notMem hw_nmem] at hle
      omega
    obtain ⟨u, huU, hndisj⟩ := hex_hit
    obtain ⟨q, hqw, hqu⟩ := Finset.not_disjoint_iff.mp hndisj
    exact Finset.mem_biUnion.mpr ⟨u, huU,
      Finset.mem_biUnion.mpr ⟨q, hqu, Finset.mem_filter.mpr ⟨hwW', hqw⟩⟩⟩
  have hW'_le_U : W'.card ≤ ((1 + 2 * m) * (1 + 3 * m)) * U.card := by
    calc
      W'.card ≤
          (U.biUnion (fun u => (block u).biUnion (fun q => W'.filter (fun w => q ∈ block w)))).card :=
        Finset.card_le_card hW'_cover
      _ ≤ ∑ u ∈ U, ((block u).biUnion (fun q => W'.filter (fun w => q ∈ block w))).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ u ∈ U, ∑ q ∈ block u, (W'.filter (fun w => q ∈ block w)).card :=
        Finset.sum_le_sum (fun u _ => Finset.card_biUnion_le)
      _ ≤ ∑ u ∈ U, ∑ _q ∈ block u, (1 + 3 * m) :=
        Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun q _ => hpoint_mult q))
      _ = ∑ u ∈ U, (block u).card * (1 + 3 * m) := by
        refine Finset.sum_congr rfl (fun u _ => ?_)
        rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ _u ∈ U, (1 + 2 * m) * (1 + 3 * m) :=
        Finset.sum_le_sum (fun u _ => Nat.mul_le_mul_right _ (hblock_card u))
      _ = ((1 + 2 * m) * (1 + 3 * m)) * U.card := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hS_bound : S.card ≤ D * (2 * ((1 + 2 * m) * (1 + 3 * m))) * U.card := by
    calc
      S.card ≤ D * W.card := hS_le_DW
      _ ≤ D * (2 * W'.card) := Nat.mul_le_mul_left D hW_le_2W'
      _ ≤ D * (2 * (((1 + 2 * m) * (1 + 3 * m)) * U.card)) :=
        Nat.mul_le_mul_left D (Nat.mul_le_mul_left 2 hW'_le_U)
      _ = D * (2 * ((1 + 2 * m) * (1 + 3 * m))) * U.card := by ring
  -- Step 6: Verify companion properties and full injectivity on A × U × Fin 2.
  refine ⟨U, hU_sub_W, hS_bound, f, ?_, ?_⟩
  · intro a ha_as w hwU i
    have haA : a ∈ A := (hA_mem a).mpr ha_as
    have hwW' : w ∈ W' := hU_sub_W' hwU
    have hf_comp : f a w i ∈ comp a w := hf_mem a haA w hwW' i
    obtain ⟨hfS, hfw, hfA, hfL⟩ := hcomp_props a haA w hwW' (f a w i) hf_comp
    have hf_not_U : f a w i ∉ U := by
      intro huU
      have hf_in_bw : f a w i ∈ block w :=
        Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨(a, i), Finset.mem_product.mpr ⟨haA, Finset.mem_univ i⟩, rfl⟩)
      have hf_in_bu : f a w i ∈ block (f a w i) := Finset.mem_insert_self _ _
      exact Finset.disjoint_left.mp (hU_disj hwU huU (Ne.symm hfw)) hf_in_bw hf_in_bu
    have hf_not_as : f a w i ∉ as := fun h => hfA ((hA_mem _).mpr h)
    exact ⟨hfS, hf_not_U, hf_not_as, hfL⟩
  · rintro ⟨a₁, w₁, i₁⟩ h1 ⟨a₂, w₂, i₂⟩ h2 heq
    obtain ⟨ha₁A, hw₁U, _⟩ := h1
    obtain ⟨ha₂A, hw₂U, _⟩ := h2
    change f a₁ w₁ i₁ = f a₂ w₂ i₂ at heq
    have hw_eq : w₁ = w₂ := by
      by_contra hne
      have hm1 : f a₁ w₁ i₁ ∈ block w₁ :=
        Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨(a₁, i₁), Finset.mem_product.mpr ⟨ha₁A, Finset.mem_univ i₁⟩, rfl⟩)
      have hm2 : f a₁ w₁ i₁ ∈ block w₂ := by
        rw [heq]
        exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨(a₂, i₂), Finset.mem_product.mpr ⟨ha₂A, Finset.mem_univ i₂⟩, rfl⟩)
      exact Finset.disjoint_left.mp (hU_disj hw₁U hw₂U hne) hm1 hm2
    subst hw_eq
    have hwW' : w₁ ∈ W' := hU_sub_W' hw₁U
    have ha_eq : a₁ = a₂ := by
      let q := f a₁ w₁ i₁
      have hq1 := hcomp_props a₁ ha₁A w₁ hwW' q (hf_mem a₁ ha₁A w₁ hwW' i₁)
      have hq_mem2 : q ∈ comp a₂ w₁ := by
        change f a₁ w₁ i₁ ∈ comp a₂ w₁
        rw [heq]
        exact hf_mem a₂ ha₂A w₁ hwW' i₂
      have hq2 := hcomp_props a₂ ha₂A w₁ hwW' q hq_mem2
      have hne_wq : w₁ ≠ q := Ne.symm hq1.2.1
      have hL1 : line[ℝ, w₁, q] = line[ℝ, a₁, w₁] :=
        affineSpan_pair_eq_of_mem_of_mem_of_ne
          (right_mem_affineSpan_pair ℝ a₁ w₁) hq1.2.2.2 hne_wq
      have hL2 : line[ℝ, w₁, q] = line[ℝ, a₂, w₁] :=
        affineSpan_pair_eq_of_mem_of_mem_of_ne
          (right_mem_affineSpan_pair ℝ a₂ w₁) hq2.2.2.2 hne_wq
      have ha₂_on : a₂ ∈ line[ℝ, a₁, w₁] := by
        rw [← hL1, hL2]
        exact left_mem_affineSpan_pair ℝ a₂ w₁
      exact (hW'_no_anchor w₁ hwW' a₁ ha₁A a₂ ha₂A ha₂_on).symm
    subst ha_eq
    have hi_eq : i₁ = i₂ := hf_inj_fin a₁ ha₁A w₁ hwW' heq
    subst hi_eq
    rfl

end Erdos101AnchorBlockPacking

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R6_H2_R3.H1 :=
  Erdos101AnchorBlockPacking.main_proof
