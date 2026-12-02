import OMAReductions.R_Erdos101_erdos_101_R3_H2_R11_H2_R1_H2_R2

/-!
# Proof of `Erdos101.erdos_101.R3.H2.R11.H2.R1.H2.R2.H1`: Averaging over 4-colorings of disjoint witness blocks

We prove `OMA.R_Erdos101_erdos_101_R3_H2_R11_H2_R1_H2_R2.H1`: given a finite index set `I`,
edges `E : ι → Finset α` with `|E i| ≤ 4`, and witness blocks `W : α → Finset β` with
`|W p| ≤ 4` that are pairwise disjoint on each `E i`, there exist a 4-coloring `color : β → Fin 4`
and a subset `J ⊆ I` with `|I| ≤ 4 ^ 16 * |J|` such that every `i ∈ J` admits an injective
labeling `label : α → Fin 4` on `E i` with `color a = label p` for all `p ∈ E i`, `a ∈ W p`.

## Proof outline
1. Collect all active anchors `B = I.biUnion (fun i => (E i).biUnion W)` and average uniformly
   over the finite coloring space `Ω = ({b : β // b ∈ B} → Fin 4)` of size `4 ^ |B|`.
2. For each `i ∈ I`, fix an injection `label i : α → Fin 4` on `E i` (from `|E i| ≤ 4`).
   Because `W` is pairwise disjoint on `E i`, each anchor `a ∈ S i = (E i).biUnion W` belongs to
   a unique `p ∈ E i`, prescribing a single target color `target i a : Fin 4`, and
   `|S i| ≤ 4 * 4 = 16`.
3. By an explicit bijection between colorings matching `target i` on `S i` and unrestricted
   colorings on `B \ S i`, exactly `4 ^ (|B| - |S i|)` colorings in `Ω` satisfy `i`, so
   `4 ^ 16 * #{f ∈ Ω | f satisfies i} ≥ 4 ^ |B| = |Ω|`.
4. Summing over `i ∈ I` and swapping the order of summation yields a coloring `f ∈ Ω` for which
   `J = {i ∈ I | f satisfies i}` satisfies `|I| ≤ 4 ^ 16 * |J|`.
-/

namespace Erdos101FourColorDisjointBlocks

open Finset
open scoped Classical

private lemma card_agree_on_subset {β : Type*} [DecidableEq β]
    (B S : Finset β) (hSB : S ⊆ B) (target : β → Fin 4) :
    ((Finset.univ : Finset ({b : β // b ∈ B} → Fin 4)).filter
      (fun f => ∀ a : β, (ha : a ∈ S) → f ⟨a, hSB ha⟩ = target a)).card =
      4 ^ (B.card - S.card) := by
  let Ω := {b : β // b ∈ B} → Fin 4
  let e : {f : Ω // ∀ a : β, (ha : a ∈ S) → f ⟨a, hSB ha⟩ = target a} ≃
      ({b : β // b ∈ B \ S} → Fin 4) :=
    { toFun := fun f b => f.1 ⟨b.1, (Finset.mem_sdiff.mp b.2).1⟩
      invFun := fun g =>
        ⟨fun b => if h : b.1 ∈ S then target b.1 else g ⟨b.1, Finset.mem_sdiff.mpr ⟨b.2, h⟩⟩,
          fun a ha => by simp [ha]⟩
      left_inv := fun f => by
        ext b
        by_cases h : b.1 ∈ S
        · simp [h, f.2 b.1 h]
        · simp [h]
      right_inv := fun g => by
        ext b
        have hb : b.1 ∉ S := (Finset.mem_sdiff.mp b.2).2
        simp [hb] }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_coe, Finset.card_sdiff_of_subset hSB]

private lemma exists_inj_label {α : Type*} (s : Finset α) (hs : s.card ≤ 4) :
    ∃ label : α → Fin 4, Set.InjOn label (s : Set α) := by
  let emb : s ↪ Fin 4 := s.equivFin.toEmbedding.trans (Fin.castLEEmb hs)
  refine ⟨fun p => if hp : p ∈ s then emb ⟨p, hp⟩ else 0, ?_⟩
  intro p hp q hq heq
  have hp' : p ∈ s := hp
  have hq' : q ∈ s := hq
  simp only [dif_pos hp', dif_pos hq'] at heq
  exact congrArg Subtype.val (emb.injective heq)

theorem main_proof : OMA.R_Erdos101_erdos_101_R3_H2_R11_H2_R1_H2_R2.H1 := by
  intro α β ι I E W hEW
  let S : ι → Finset β := fun i => (E i).biUnion W
  let B : Finset β := I.biUnion S
  have hSB : ∀ i ∈ I, S i ⊆ B := fun i hi => Finset.subset_biUnion_of_mem S hi
  -- Choose an injective labeling on E i for each i ∈ I
  have hlab_all : ∀ i : ι, ∃ label : α → Fin 4, i ∈ I → Set.InjOn label (E i : Set α) := by
    intro i
    by_cases hi : i ∈ I
    · obtain ⟨label, hlabel⟩ := exists_inj_label (E i) (hEW i hi).1
      exact ⟨label, fun _ => hlabel⟩
    · exact ⟨fun _ => 0, fun h => (hi h).elim⟩
  obtain ⟨label, hlabel⟩ := Classical.axiomOfChoice hlab_all
  -- For each i ∈ I and a ∈ S i, pick the unique p ∈ E i containing a and prescribe its color
  let target : ι → β → Fin 4 := fun i a =>
    if h : ∃ p ∈ E i, a ∈ W p then label i (Classical.choose h) else 0
  have htarget_eq : ∀ i ∈ I, ∀ p ∈ E i, ∀ a ∈ W p, target i a = label i p := by
    intro i hi p hp a ha
    have hex : ∃ q ∈ E i, a ∈ W q := ⟨p, hp, ha⟩
    dsimp only [target]
    rw [dif_pos hex]
    have hspec := Classical.choose_spec hex
    have hq_eq : Classical.choose hex = p := by
      by_contra hne
      have hdisj : Disjoint (W (Classical.choose hex)) (W p) :=
        (hEW i hi).2.1 hspec.1 hp hne
      exact Finset.disjoint_left.mp hdisj hspec.2 ha
    rw [hq_eq]
  have hScard : ∀ i ∈ I, (S i).card ≤ 16 := by
    intro i hi
    calc
      (S i).card ≤ ∑ p ∈ E i, (W p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ E i, 4 := Finset.sum_le_sum (fun p hp => (hEW i hi).2.2 p hp)
      _ = (E i).card * 4 := by simp
      _ ≤ 4 * 4 := Nat.mul_le_mul_right 4 (hEW i hi).1
      _ = 16 := by decide
  let Ω := {b : β // b ∈ B} → Fin 4
  let good : ι → Ω → Prop := fun i f =>
    ∃ hi : i ∈ I, ∀ a : β, (ha : a ∈ S i) → f ⟨a, hSB i hi ha⟩ = target i a
  have hgood_card : ∀ i ∈ I,
      Fintype.card Ω ≤ 4 ^ 16 * ((Finset.univ : Finset Ω).filter (good i)).card := by
    intro i hi
    have hfilt : (Finset.univ : Finset Ω).filter (good i) =
        (Finset.univ : Finset Ω).filter
          (fun f => ∀ a : β, (ha : a ∈ S i) → f ⟨a, hSB i hi ha⟩ = target i a) := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, good]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hi, h⟩⟩
    rw [hfilt, card_agree_on_subset B (S i) (hSB i hi) (target i)]
    have hcardΩ : Fintype.card Ω = 4 ^ B.card := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    rw [hcardΩ, ← pow_add]
    apply Nat.pow_le_pow_right (by decide : 0 < 4)
    have hS16 := hScard i hi
    have hSleB : (S i).card ≤ B.card := Finset.card_le_card (hSB i hi)
    omega
  -- Double counting over Ω × I
  have hsum_ge : I.card * Fintype.card Ω ≤
      ∑ f : Ω, 4 ^ 16 * (I.filter (fun i => good i f)).card := by
    calc
      I.card * Fintype.card Ω = ∑ _i ∈ I, Fintype.card Ω := by simp
      _ ≤ ∑ i ∈ I, 4 ^ 16 * ((Finset.univ : Finset Ω).filter (good i)).card :=
            Finset.sum_le_sum hgood_card
      _ = 4 ^ 16 * ∑ i ∈ I, ((Finset.univ : Finset Ω).filter (good i)).card :=
            (Finset.mul_sum _ _ _).symm
      _ = 4 ^ 16 * ∑ f : Ω, (I.filter (fun i => good i f)).card := by
            congr 1
            simp_rw [Finset.card_filter]
            exact Finset.sum_comm
      _ = ∑ f : Ω, 4 ^ 16 * (I.filter (fun i => good i f)).card := Finset.mul_sum _ _ _
  have hΩ_pos : 0 < Fintype.card Ω := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact pow_pos (by decide) _
  have hex_f : ∃ f : Ω, I.card ≤ 4 ^ 16 * (I.filter (fun i => good i f)).card := by
    by_contra! hall
    have hstrict : ∑ f : Ω, 4 ^ 16 * (I.filter (fun i => good i f)).card <
        ∑ _f : Ω, I.card := by
      have hne : (Finset.univ : Finset Ω).Nonempty :=
        Finset.card_pos.mp (by simpa using hΩ_pos)
      exact Finset.sum_lt_sum_of_nonempty hne (fun f _ => hall f)
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hstrict
    rw [mul_comm] at hstrict
    omega
  obtain ⟨f, hf⟩ := hex_f
  let color : β → Fin 4 := fun a => if ha : a ∈ B then f ⟨a, ha⟩ else 0
  let J : Finset ι := I.filter (fun i => good i f)
  refine ⟨color, J, Finset.filter_subset _ _, hf, ?_⟩
  intro i hiJ
  obtain ⟨hiI, ⟨_, hfg⟩⟩ := Finset.mem_filter.mp hiJ
  refine ⟨label i, hlabel i hiI, ?_⟩
  intro p hp a ha
  have haS : a ∈ S i := Finset.mem_biUnion.mpr ⟨p, hp, ha⟩
  have haB : a ∈ B := hSB i hiI haS
  dsimp only [color]
  rw [dif_pos haB, hfg a haS, htarget_eq i hiI p hp a ha]

end Erdos101FourColorDisjointBlocks

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R11_H2_R1_H2_R2.H1 :=
  Erdos101FourColorDisjointBlocks.main_proof
