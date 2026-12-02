import OMAReductions.R_Erdos142_erdos_142_variants_lower_R10_H1_R3_H2_R1

/-!
# Characterization of `Set.IsAPOfLengthFree` on `ℕ` for `Erdos142.erdos_142.variants.lower.R10.H1.R3.H2.R1.H1`

Proves that a subset `S : Set ℕ` is free of arithmetic progressions of length `k : ℕ∞`
if and only if `k ≤ 1` or `S` contains no sequence `a + i * d` (`i < k`) with `0 < d`.
-/

namespace OMA.P_Erdos142_R10_H1_R3_H2_R1_H1

private lemma card_ap_set (a d : ℕ) (hd : 0 < d) (k : ℕ∞) :
    ENat.card ↥({a + n • d | (n : ℕ) (_ : (n : ℕ∞) < k)} : Set ℕ) = k := by
  let I : Set ℕ := {n : ℕ | (n : ℕ∞) < k}
  let t : Set ℕ := {a + n • d | (n : ℕ) (_ : (n : ℕ∞) < k)}
  let f : ↥I → ↥t := fun n => ⟨a + n.1 • d, n.1, n.2, rfl⟩
  have hf_inj : Function.Injective f := by
    intro x y hxy
    have hval : a + x.1 * d = a + y.1 * d := by
      simpa [f, smul_eq_mul] using congrArg Subtype.val hxy
    have hmul : x.1 * d = y.1 * d := Nat.add_left_cancel hval
    exact Subtype.ext (Nat.eq_of_mul_eq_mul_right hd hmul)
  have hf_surj : Function.Surjective f := by
    rintro ⟨_, n, hn, rfl⟩
    exact ⟨⟨n, hn⟩, rfl⟩
  have hcongr : ENat.card ↥t = ENat.card ↥I :=
    (ENat.card_congr (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩)).symm
  rw [hcongr]
  cases k with
  | top =>
    have hI : I = Set.univ := by
      ext n
      simp [I]
    have e : ↥I ≃ ℕ := (Equiv.setCongr hI).trans (Equiv.Set.univ ℕ)
    rw [ENat.card_congr e]
    exact ENat.card_eq_top_of_infinite
  | coe m =>
    let e : ↥I ≃ Fin m :=
      { toFun := fun x => ⟨x.1, ENat.natCast_lt_natCast.mp x.2⟩
        invFun := fun x => ⟨x.1, ENat.natCast_lt_natCast.mpr x.2⟩
        left_inv := fun x => Subtype.ext rfl
        right_inv := fun x => Fin.ext rfl }
    rw [ENat.card_congr e, ENat.card_eq_coe_fintype_card, Fintype.card_fin]

end OMA.P_Erdos142_R10_H1_R3_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R10_H1_R3_H2_R1.H1 := by
  intro S k
  by_cases hk : k ≤ 1
  · constructor
    · intro _
      exact Or.inl hk
    · intro _ _ _ _
      exact hk
  · constructor
    · intro hfree
      refine Or.inr ?_
      rintro ⟨a, d, hd, hmem⟩
      let t : Set ℕ := {a + n • d | (n : ℕ) (_ : (n : ℕ∞) < k)}
      have ht_sub : t ⊆ S := by
        rintro _ ⟨n, hn, rfl⟩
        simpa [smul_eq_mul] using hmem n hn
      have ht_ap : t.IsAPOfLength k :=
        ⟨a, d, OMA.P_Erdos142_R10_H1_R3_H2_R1_H1.card_ap_set a d hd k, rfl⟩
      exact hk (hfree t ht_sub ht_ap)
    · rintro (h | hno)
      · exact (hk h).elim
      · intro t ht_sub ⟨a, d, hcard, hteq⟩
        have hd : 0 < d := by
          by_contra hd0
          have hdz : d = 0 := by omega
          subst hdz
          have hall : ∀ x : ↥t, x.1 = a := by
            rintro ⟨xv, hxv⟩
            rw [hteq] at hxv
            rcases hxv with ⟨n, _, hnx⟩
            simpa using hnx.symm
          have hinj : Function.Injective (fun _ : ↥t => ()) := by
            intro x y _
            exact Subtype.ext ((hall x).trans (hall y).symm)
          have hle : ENat.card ↥t ≤ ENat.card Unit := ENat.card_le_card_of_injective hinj
          rw [hcard, ENat.card_eq_coe_fintype_card, Fintype.card_unique] at hle
          exact hk (by simpa using hle)
        exfalso
        apply hno
        refine ⟨a, d, hd, fun i hi => ht_sub ?_⟩
        rw [hteq]
        exact ⟨i, hi, by simp [smul_eq_mul]⟩
