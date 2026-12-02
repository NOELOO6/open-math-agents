import OMAReductions.R_Erdos101_erdos_101_R10_H2_R3_H2_R2_H1_R2
import Mathlib

/-!
# Proof of `Erdos101.erdos_101.R10.H2.R3.H2.R2.H1.R2.H3`

Block-pigeonhole separating cuts for dense ordered linear 4-uniform hypergraphs.
-/

-- Credit: @NOELOO6

namespace OMA_Proof_Erdos101_R10_R2_H3

private lemma exists_large_fiber {γ β : Type*} [DecidableEq γ] [DecidableEq β]
    (K : Finset γ) (C : Finset β) (f : β → γ)
    (hf : ∀ x ∈ C, f x ∈ K) (hK : K.Nonempty) :
    ∃ s ∈ K, C.card ≤ K.card * (C.filter (fun x => f x = s)).card := by
  have hsum : ∑ s ∈ K, (C.filter (fun x => f x = s)).card = C.card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun ⟨_, _, hx, _⟩ => hx, fun hx => ⟨f x, hf x hx, hx, rfl⟩⟩
    · intro s₁ _ s₂ _ hne
      refine Finset.disjoint_left.mpr fun x hx₁ hx₂ => ?_
      exact hne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)
  obtain ⟨s, hsK, hsmax⟩ :=
    Finset.exists_max_image K (fun s => (C.filter (fun x => f x = s)).card) hK
  refine ⟨s, hsK, ?_⟩
  calc
    C.card = ∑ t ∈ K, (C.filter (fun x => f x = t)).card := hsum.symm
    _ ≤ ∑ _t ∈ K, (C.filter (fun x => f x = s)).card := Finset.sum_le_sum hsmax
    _ = K.card * (C.filter (fun x => f x = s)).card := by simp

private theorem main_proved :
    OMA.R_Erdos101_erdos_101_R10_H2_R3_H2_R2_H1_R2.H3 := by
  classical
  intro η hη
  let B : ℕ := max 4 (Nat.ceil (8 / η) + 1)
  have hB4 : 4 ≤ B := le_max_left _ _
  have hB_pos : 0 < B := by omega
  have hB_real_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB_pos
  have hB_ge_8 : 8 / η ≤ (B : ℝ) := by
    have h1 : Nat.ceil (8 / η) ≤ B := le_trans (Nat.le_succ _) (le_max_right _ _)
    exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr h1)
  let δ : ℝ := η / (2 * (2 : ℝ) ^ B)
  have hδ_pos : 0 < δ := by positivity
  refine ⟨δ, hδ_pos, B, ?_⟩
  intro α β U C inc h hM hinj hcard4 hlin hdense
  let N : ℕ := U.card
  have hBN : B ≤ N := hM
  have hN_pos : 0 < N := lt_of_lt_of_le hB_pos hBN
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  let s : ℕ := (N + B - 1) / B
  have hs_pos : 0 < s := by
    dsimp only [s]
    exact Nat.div_pos (by omega) hB_pos
  have hN_le_Bs : N ≤ B * s := by
    have hdm := Nat.div_add_mod (N + B - 1) B
    have hmlt := Nat.mod_lt (N + B - 1) hB_pos
    dsimp only [s]
    omega
  have hBs_le_2N : B * s ≤ 2 * N := by
    have h1 : B * s ≤ N + B - 1 := Nat.mul_div_le (N + B - 1) B
    omega
  let rank : α → ℕ := fun u => (U.filter (fun x => h x < h u)).card
  have hrank_lt : ∀ u ∈ U, rank u < N := by
    intro u hu
    dsimp only [rank, N]
    exact Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.filter_subset _ _, fun heq => by
          have := heq ▸ hu
          exact lt_irrefl (h u) (Finset.mem_filter.mp this).2⟩)
  have hrank_mono : ∀ u ∈ U, ∀ v ∈ U, h u < h v → rank u < rank v := by
    intro u hu v _ huv
    dsimp only [rank]
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun x hx => ?_, fun heq => ?_⟩
    · obtain ⟨hxU, hxu⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hxU, lt_trans hxu huv⟩
    · have hu_mem : u ∈ U.filter (fun x => h x < h v) := Finset.mem_filter.mpr ⟨hu, huv⟩
      rw [← heq] at hu_mem
      exact lt_irrefl (h u) (Finset.mem_filter.mp hu_mem).2
  have hrank_lt_iff : ∀ u ∈ U, ∀ v ∈ U, h u < h v ↔ rank u < rank v := by
    intro u hu v hv
    constructor
    · exact hrank_mono u hu v hv
    · intro hlt
      rcases lt_trichotomy (h u) (h v) with h1 | h2 | h3
      · exact h1
      · have huv : u = v := hinj hu hv h2
        subst huv
        exact absurd hlt (lt_irrefl _)
      · exact absurd (lt_trans hlt (hrank_mono v hv u hu h3)) (lt_irrefl _)
  have hrank_inj : Set.InjOn rank ↑U := by
    intro u hu v hv heq
    have hu' : u ∈ U := hu
    have hv' : v ∈ U := hv
    rcases lt_trichotomy (h u) (h v) with h1 | h2 | h3
    · exact absurd heq (ne_of_lt (hrank_mono u hu' v hv' h1))
    · exact hinj hu hv h2
    · exact absurd heq (ne_of_gt (hrank_mono v hv' u hu' h3))
  let blk : α → ℕ := fun u => rank u / s
  have hblk_lt : ∀ u ∈ U, blk u < B := by
    intro u hu
    dsimp only [blk]
    exact (Nat.div_lt_iff_lt_mul hs_pos).mpr (lt_of_lt_of_le (hrank_lt u hu) hN_le_Bs)
  let Ublk : ℕ → Finset α := fun b => U.filter (fun u => blk u = b)
  have hUblk_card : ∀ b : ℕ, (Ublk b).card ≤ s := by
    intro b
    have hcard_ico : (Finset.Ico (b * s) ((b + 1) * s)).card = s := by
      rw [Nat.card_Ico, add_mul, one_mul, Nat.add_sub_cancel_left]
    rw [← hcard_ico]
    refine Finset.card_le_card_of_injOn rank ?_ ?_
    · intro u hu
      obtain ⟨_, hbu⟩ := Finset.mem_filter.mp hu
      dsimp only [blk] at hbu
      rw [Finset.mem_coe, Finset.mem_Ico]
      constructor
      · rw [← hbu, mul_comm]; exact Nat.mul_div_le (rank u) s
      · rw [← hbu, add_mul, one_mul, mul_comm]
        have hdm := Nat.div_add_mod (rank u) s
        have hmlt := Nat.mod_lt (rank u) hs_pos
        omega
    · intro u hu v hv heq
      exact hrank_inj (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hv).1 heq
  let P : Finset (α × α) := (Finset.range B).biUnion (fun b => Ublk b ×ˢ Ublk b)
  have hP_card : P.card ≤ B * s ^ 2 := by
    calc
      P.card ≤ ∑ b ∈ Finset.range B, (Ublk b ×ˢ Ublk b).card := Finset.card_biUnion_le
      _ ≤ ∑ _b ∈ Finset.range B, s ^ 2 := by
        refine Finset.sum_le_sum fun b _ => ?_
        rw [Finset.card_product, sq]
        exact Nat.mul_le_mul (hUblk_card b) (hUblk_card b)
      _ = B * s ^ 2 := by simp
  let Cbad : Finset β :=
    C.filter (fun n => ∃ u ∈ U, ∃ v ∈ U, inc n u ∧ inc n v ∧ u ≠ v ∧ blk u = blk v)
  have hCbad_le_P : Cbad.card ≤ P.card := by
    have hex : ∀ n : β, n ∈ Cbad → ∃ p : α × α, p ∈ P ∧ p.1 ∈ U ∧ p.2 ∈ U ∧
        inc n p.1 ∧ inc n p.2 ∧ p.1 ≠ p.2 := by
      intro n hn
      obtain ⟨_, u, hu, v, hv, hiu, hiv, huv, hblk⟩ := Finset.mem_filter.mp hn
      refine ⟨(u, v), ?_, hu, hv, hiu, hiv, huv⟩
      refine Finset.mem_biUnion.mpr ⟨blk u, Finset.mem_range.mpr (hblk_lt u hu), ?_⟩
      exact Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨hu, rfl⟩, Finset.mem_filter.mpr ⟨hv, hblk.symm⟩⟩
    let pick : β → α × α := fun n => if h : n ∈ Cbad then Classical.choose (hex n h) else
      let u0 := Classical.choice (Finset.card_pos.mp hN_pos).to_subtype
      (u0.1, u0.1)
    refine Finset.card_le_card_of_injOn pick ?_ ?_
    · intro n hn
      have hn' : n ∈ Cbad := hn
      simp only [pick, dif_pos hn', Finset.mem_coe]
      exact (Classical.choose_spec (hex n hn')).1
    · intro n hn m hm heq
      have hn' : n ∈ Cbad := hn
      have hm' : m ∈ Cbad := hm
      simp only [pick, dif_pos hn', dif_pos hm'] at heq
      have hsn := Classical.choose_spec (hex n hn')
      have hsm := Classical.choose_spec (hex m hm')
      rw [heq] at hsn
      exact hlin n (Finset.mem_filter.mp hn').1 m (Finset.mem_filter.mp hm').1
        _ hsm.2.1 _ hsm.2.2.1 hsm.2.2.2.2.2 hsn.2.2.2.1 hsn.2.2.2.2.1 hsm.2.2.2.1 hsm.2.2.2.2.1
  have hCbad_real : (Cbad.card : ℝ) ≤ (η / 2) * (N : ℝ) ^ 2 := by
    have h1 : ((B * s ^ 2 : ℕ) : ℝ) * (B : ℝ) ≤ 4 * (N : ℝ) ^ 2 := by
      have hnat : B * s ^ 2 * B ≤ 4 * N ^ 2 := by
        have hsq : (B * s) ^ 2 ≤ (2 * N) ^ 2 := Nat.pow_le_pow_left hBs_le_2N 2
        nlinarith
      exact_mod_cast hnat
    have h2 : (Cbad.card : ℝ) ≤ 4 * (N : ℝ) ^ 2 / (B : ℝ) := by
      rw [le_div_iff₀ hB_real_pos]
      have hle : (Cbad.card : ℝ) ≤ ((B * s ^ 2 : ℕ) : ℝ) :=
        Nat.cast_le.mpr (le_trans hCbad_le_P hP_card)
      nlinarith
    have h3 : 4 / (B : ℝ) ≤ η / 2 := by
      rw [div_le_iff₀ hB_real_pos]
      have h8 := (div_le_iff₀ hη).mp hB_ge_8
      linarith
    have h4 : 4 * (N : ℝ) ^ 2 / (B : ℝ) = (4 / (B : ℝ)) * (N : ℝ) ^ 2 := by ring
    rw [h4] at h2
    exact le_trans h2 (mul_le_mul_of_nonneg_right h3 (sq_nonneg _))
  let Cgood : Finset β := C \ Cbad
  have hCgood_real : (η / 2) * (N : ℝ) ^ 2 ≤ (Cgood.card : ℝ) := by
    have hsub : Cbad ⊆ C := Finset.filter_subset _ _
    have hadd : Cgood.card + Cbad.card = C.card := Finset.card_sdiff_add_card_eq_card hsub
    have haddR : (Cgood.card : ℝ) + (Cbad.card : ℝ) = (C.card : ℝ) := by exact_mod_cast hadd
    linarith
  let K : Finset (Finset ℕ) := (Finset.range B).powerset
  have hK_ne : K.Nonempty := ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
  have hK_card : K.card = 2 ^ B := by simp [K]
  let sig : β → Finset ℕ := fun n => (U.filter (inc n)).image blk
  have hsig_mem : ∀ n ∈ Cgood, sig n ∈ K := by
    intro n _
    rw [Finset.mem_powerset]
    intro b hb
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hb
    exact Finset.mem_range.mpr (hblk_lt u (Finset.mem_filter.mp hu).1)
  obtain ⟨S, _, hS_pigeon⟩ := exists_large_fiber K Cgood sig hsig_mem hK_ne
  let D : Finset β := Cgood.filter (fun n => sig n = S)
  have hD_sub : D ⊆ C := fun n hn => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hn).1).1
  have hD_real : δ * (N : ℝ) ^ 2 ≤ (D.card : ℝ) := by
    have hpig : (Cgood.card : ℝ) ≤ (2 : ℝ) ^ B * (D.card : ℝ) := by
      have : Cgood.card ≤ 2 ^ B * D.card := by simpa [hK_card, D] using hS_pigeon
      exact_mod_cast this
    dsimp only [δ]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (2 : ℝ) ^ B)]
    linarith
  have hD_pos : 0 < D.card := by
    have hposR : (0 : ℝ) < (D.card : ℝ) := lt_of_lt_of_le (by positivity) hD_real
    exact_mod_cast hposR
  obtain ⟨n0, hn0⟩ := Finset.card_pos.mp hD_pos
  have hblk_inj_good : ∀ n ∈ Cgood, Set.InjOn blk ↑(U.filter (inc n)) := by
    intro n hn u hu v hv heq
    by_contra huv
    have hnC : n ∈ C := (Finset.mem_sdiff.mp hn).1
    have hn_not_bad : n ∉ Cbad := (Finset.mem_sdiff.mp hn).2
    have hu' := Finset.mem_filter.mp hu
    have hv' := Finset.mem_filter.mp hv
    exact hn_not_bad (Finset.mem_filter.mpr ⟨hnC, u, hu'.1, v, hv'.1, hu'.2, hv'.2, huv, heq⟩)
  have hS_card : S.card = 4 := by
    have hn0g : n0 ∈ Cgood := (Finset.mem_filter.mp hn0).1
    have hsig0 : sig n0 = S := (Finset.mem_filter.mp hn0).2
    rw [← hsig0]
    dsimp only [sig]
    rw [Finset.card_image_of_injOn (hblk_inj_good n0 hn0g)]
    exact hcard4 n0 (hD_sub hn0)
  let emb : Fin 4 ↪o ℕ := S.orderEmbOfFin hS_card
  have hemb_mem : ∀ j : Fin 4, emb j ∈ S := fun j => S.orderEmbOfFin_mem hS_card j
  have hUblk_ne : ∀ j : Fin 4, (Ublk (emb j)).Nonempty := by
    intro j
    have hmem : emb j ∈ sig n0 := by rw [(Finset.mem_filter.mp hn0).2]; exact hemb_mem j
    obtain ⟨u, hu, hbu⟩ := Finset.mem_image.mp hmem
    exact ⟨u, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, hbu⟩⟩
  have himg_ne : ∀ j : Fin 4, ((Ublk (emb j)).image h).Nonempty :=
    fun j => (hUblk_ne j).image h
  let hi : Fin 4 → ℝ := fun j => ((Ublk (emb j)).image h).max' (himg_ne j)
  let lo : Fin 4 → ℝ := fun j => ((Ublk (emb j)).image h).min' (himg_ne j)
  have hlo_le_hi : ∀ j : Fin 4, lo j ≤ hi j := fun j =>
    Finset.min'_le _ _ (Finset.max'_mem _ (himg_ne j))
  have hhi_lt_lo : ∀ j₁ j₂ : Fin 4, j₁ < j₂ → hi j₁ < lo j₂ := by
    intro j₁ j₂ hlt
    obtain ⟨u, hu, hhu⟩ := Finset.mem_image.mp (Finset.max'_mem _ (himg_ne j₁))
    obtain ⟨v, hv, hhv⟩ := Finset.mem_image.mp (Finset.min'_mem _ (himg_ne j₂))
    dsimp only [hi, lo]
    rw [← hhu, ← hhv]
    have huU := (Finset.mem_filter.mp hu).1
    have hvU := (Finset.mem_filter.mp hv).1
    have hbu := (Finset.mem_filter.mp hu).2
    have hbv := (Finset.mem_filter.mp hv).2
    have hblk_lt' : blk u < blk v := by rw [hbu, hbv]; exact emb.strictMono hlt
    have hrank_lt' : rank u < rank v := by
      dsimp only [blk] at hblk_lt'
      by_contra hge
      push_neg at hge
      exact not_lt_of_ge (Nat.div_le_div_right hge) hblk_lt'
    exact (hrank_lt_iff u huU v hvU).mpr hrank_lt'
  let cut : Fin 3 → ℝ := fun i => (hi i.castSucc + lo i.succ) / 2
  have hcut_between : ∀ i : Fin 3, hi i.castSucc < cut i ∧ cut i < lo i.succ := by
    intro i
    have hlt := hhi_lt_lo i.castSucc i.succ Fin.castSucc_lt_succ
    dsimp only [cut]
    exact ⟨by linarith, by linarith⟩
  have hcut_mono : StrictMono cut := by
    intro i₁ i₂ hlt
    have h1 := (hcut_between i₁).2
    have h2 := (hcut_between i₂).1
    have hle : i₁.succ ≤ i₂.castSucc := by
      change i₁.val + 1 ≤ i₂.val
      have : i₁.val < i₂.val := hlt
      omega
    rcases eq_or_lt_of_le hle with heq | hlt'
    · rw [heq] at h1
      exact lt_trans (lt_of_lt_of_le h1 (hlo_le_hi i₂.castSucc)) h2
    · exact lt_trans
        (lt_of_lt_of_le (lt_trans (lt_of_lt_of_le h1 (hlo_le_hi i₁.succ)) (hhi_lt_lo _ _ hlt'))
          (hlo_le_hi i₂.castSucc))
        h2
  refine ⟨D, cut, hD_sub, hD_real, hcut_mono, ?_⟩
  intro n hn i
  have hng : n ∈ Cgood := (Finset.mem_filter.mp hn).1
  have hsig_n : (U.filter (inc n)).image blk = S := (Finset.mem_filter.mp hn).2
  have h_sub_inj : Set.InjOn blk ↑(U.filter (fun u => inc n u ∧ h u < cut i)) := by
    intro u hu v hv heq
    have hu' := Finset.mem_filter.mp hu
    have hv' := Finset.mem_filter.mp hv
    exact hblk_inj_good n hng (Finset.mem_filter.mpr ⟨hu'.1, hu'.2.1⟩)
      (Finset.mem_filter.mpr ⟨hv'.1, hv'.2.1⟩) heq
  rw [← Finset.card_image_of_injOn h_sub_inj]
  have himg_eq :
      (U.filter (fun u => inc n u ∧ h u < cut i)).image blk =
        ((Finset.univ : Finset (Fin 4)).filter (fun j : Fin 4 => j.val ≤ i.val)).image emb := by
    ext b
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨u, ⟨huU, hiu, hlt⟩, rfl⟩
      have hbS : blk u ∈ S := by
        rw [← hsig_n]
        exact Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨huU, hiu⟩, rfl⟩
      have hrange : Set.range emb = (S : Set ℕ) := Finset.range_orderEmbOfFin S hS_card
      have hb_rng : blk u ∈ Set.range emb := by rw [hrange]; exact hbS
      obtain ⟨j, hj⟩ := hb_rng
      refine ⟨j, ?_, hj⟩
      by_contra hgt
      push Not at hgt
      have hle_j : i.succ ≤ j := by
        change i.val + 1 ≤ j.val
        omega
      have hu_in : u ∈ Ublk (emb j) := Finset.mem_filter.mpr ⟨huU, hj.symm⟩
      have hlo_le : lo j ≤ h u := Finset.min'_le _ _ (Finset.mem_image.mpr ⟨u, hu_in, rfl⟩)
      have hcut_lt : cut i < lo j := by
        rcases eq_or_lt_of_le hle_j with heq | hlt'
        · rw [← heq]; exact (hcut_between i).2
        · exact lt_trans (lt_of_lt_of_le (hcut_between i).2 (hlo_le_hi i.succ)) (hhi_lt_lo _ _ hlt')
      linarith
    · rintro ⟨j, hjle, rfl⟩
      have hjS : emb j ∈ (U.filter (inc n)).image blk := by rw [hsig_n]; exact hemb_mem j
      obtain ⟨u, hu, hbu⟩ := Finset.mem_image.mp hjS
      obtain ⟨huU, hiu⟩ := Finset.mem_filter.mp hu
      refine ⟨u, ⟨huU, hiu, ?_⟩, hbu⟩
      have hu_in : u ∈ Ublk (emb j) := Finset.mem_filter.mpr ⟨huU, hbu⟩
      have hle_hi : h u ≤ hi j := Finset.le_max' _ _ (Finset.mem_image.mpr ⟨u, hu_in, rfl⟩)
      have hj_le_cs : j ≤ i.castSucc := hjle
      have hhi_lt_cut : hi j < cut i := by
        rcases eq_or_lt_of_le hj_le_cs with heq | hlt'
        · rw [heq]; exact (hcut_between i).1
        · exact lt_trans (lt_of_lt_of_le (hhi_lt_lo _ _ hlt') (hlo_le_hi i.castSucc)) (hcut_between i).1
      linarith
  rw [himg_eq, Finset.card_image_of_injective _ emb.injective]
  fin_cases i <;> decide

end OMA_Proof_Erdos101_R10_R2_H3

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R10_H2_R3_H2_R2_H1_R2.H3 :=
  OMA_Proof_Erdos101_R10_R2_H3.main_proved
