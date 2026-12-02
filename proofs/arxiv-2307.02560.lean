import OMAStatements.S_arxiv_2307_02560

/-!
# Disproof of `arxiv-2307.02560` (Saturation Gap Conjecture)

Proves `¬ type_of% @OMA.S_arxiv_2307_02560.main` by instantiating the universal statement at
`K = ℂ`, `n = 1`, `d = 2`, `r = 1`. Since `hilbertRing 1 2 = Nat.choose 3 1 = 3`, the hypotheses
`0 < 1`, `0 < 2`, `0 < 1`, and `1 < 3 - 1` all hold. However, for `n = 1` the summation range
`Finset.range (1 - 3)` is empty (as `1 - 3 = 0` in `ℕ`), so `predicted 1 2 1 e` simplifies to
`0 < e ∧ (hilbertRing 1 (2 + e) : ℤ) - 1 ≤ 0`. Because `hilbertRing 1 (2 + e) = 3 + e`,
the left-hand side is `2 + e ≥ 3 > 0`, making `{e | predicted 1 2 1 e}` empty and contradicting
the existence of a least element `gamma`.
-/

namespace OMA.D_arxiv_2307_02560

open OMA.S_arxiv_2307_02560

private lemma hilbertRing_one_nonneg (t : ℤ) (ht : 0 ≤ t) :
    hilbertRing 1 t = 1 + t.toNat := by
  unfold hilbertRing
  rw [if_pos ht, Nat.choose_one_right]

private theorem disproof_main : ¬ type_of% @OMA.S_arxiv_2307_02560.main := by
  intro hmain
  obtain ⟨gamma, _, hleast⟩ :=
    hmain ℂ 1 2 1 (by decide) (by decide) (by decide) (by decide)
  have hpred : predicted 1 2 1 gamma := hleast.1
  rcases hpred with ⟨hpos, hle⟩
  have hrange : Finset.range (1 - 3) = ∅ := rfl
  rw [hrange, Finset.sum_empty] at hle
  rw [hilbertRing_one_nonneg _ (by omega)] at hle
  omega

end OMA.D_arxiv_2307_02560

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2307_02560.main) :=
  OMA.D_arxiv_2307_02560.disproof_main
