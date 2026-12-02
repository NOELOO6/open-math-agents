import OMAReductions.R_Erdos142_erdos_142_variants_lower_R41_H2_R2_H2_R1_H1_R1
import Mathlib

/-!
# Proof of `Erdos142.erdos_142.variants.lower.R41.H2.R2.H2.R1.H1.R1.H2`

For every `N ≥ 3`, `k : ℕ`, and nonempty `k`-AP-free subset `S ⊆ Icc 1 N`:
- If `k ≤ 1`, every set is `k`-AP-free, so the constant `1`-coloring suffices.
- If `2 ≤ k`, we greedily cover `Icc 1 N` by integer translates `S + t` (`t ∈ Icc (-N) (N - 1)`).
  Each step covers at least a `S.card / (2 * N)` fraction of the uncovered elements, so after
  `r = ⌊2 * N * log N / S.card⌋ + 1` translates the uncovered count is `< N * exp (-log N) = 1`,
  hence zero. Assigning each `n ∈ Icc 1 N` to a covering translate yields an `r`-coloring whose
  color classes are subsets of translates of `S`, hence `k`-AP-free, with
  `r * S.card ≤ 2 * N * log N + N ≤ 4 * N * log N`.
-/

open Filter Finset Real
open scoped BigOperators Classical

private lemma isAPOfLengthFree_iff_no_ap {S : Set ℕ} {k : ℕ} (hk : 2 ≤ k) :
    S.IsAPOfLengthFree k ↔ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S := by
  constructor
  · rintro hfree ⟨a, d, hd, hmem⟩
    let F : Finset ℕ := (Finset.range k).image (fun i => a + i * d)
    have hinj : Function.Injective (fun i : ℕ => a + i * d) := by
      intro i₁ i₂ heq
      exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel heq)
    have hcardF : F.card = k := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
    have hsub : (F : Set ℕ) ⊆ S := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      exact hmem i (Finset.mem_range.mp hi)
    have hap : (F : Set ℕ).IsAPOfLength (k : ℕ∞) := by
      refine ⟨a, d, ?_, ?_⟩
      · simp only [ENat.card_eq_coe_fintype_card, Finset.coe_sort_coe, Fintype.card_coe, hcardF]
      · ext x
        simp only [F, Finset.mem_coe, Finset.mem_image, Finset.mem_range, Set.mem_ofPred_eq,
          smul_eq_mul, Nat.cast_lt]
        exact ⟨fun ⟨n, hn, h⟩ => ⟨n, hn, h⟩, fun ⟨n, hn, h⟩ => ⟨n, hn, h⟩⟩
    have hle : (k : ℕ∞) ≤ 1 := hfree (F : Set ℕ) hsub hap
    have hle' : k ≤ 1 := by exact_mod_cast hle
    omega
  · intro hno t ht ⟨a, d, hcard, heq⟩
    by_contra hgt
    have hd0 : d ≠ 0 := by
      intro hd
      subst hd
      have hsub1 : t ⊆ {a} := by
        intro x hx
        rw [heq] at hx
        obtain ⟨n, -, rfl⟩ := hx
        simp
      have hle1 : ENat.card t ≤ ENat.card ({a} : Set ℕ) :=
        ENat.card_le_card_of_injective (Set.inclusion_injective hsub1)
      have hone : ENat.card ({a} : Set ℕ) = 1 := by
        rw [ENat.card_eq_coe_fintype_card]
        simp
      rw [hcard, hone] at hle1
      have : k ≤ 1 := by exact_mod_cast hle1
      omega
    apply hno
    refine ⟨a, d, Nat.pos_of_ne_zero hd0, fun i hi => ht ?_⟩
    rw [heq]
    exact ⟨i, by exact_mod_cast hi, by simp [smul_eq_mul]⟩

private lemma isAPOfLengthFree_of_translate {k : ℕ} (hk : 2 ≤ k) {S A : Finset ℕ} {t : ℤ}
    (hS : (S : Set ℕ).IsAPOfLengthFree k)
    (hA : ∀ n ∈ A, ∃ b ∈ S, (n : ℤ) = (b : ℤ) + t) :
    (A : Set ℕ).IsAPOfLengthFree k := by
  rw [isAPOfLengthFree_iff_no_ap hk] at hS ⊢
  rintro ⟨a, d, hd, hmem⟩
  obtain ⟨b₀, hb₀, heq₀⟩ := hA a (Finset.mem_coe.mp (by simpa using hmem 0 (by omega)))
  apply hS
  refine ⟨b₀, d, hd, fun i hi => ?_⟩
  obtain ⟨bi, hbi, heqi⟩ := hA (a + i * d) (Finset.mem_coe.mp (hmem i hi))
  have hcast : (bi : ℤ) = (b₀ + i * d : ℕ) := by
    push_cast at heqi ⊢
    linarith
  have hbeq : bi = b₀ + i * d := by exact_mod_cast hcast
  exact Finset.mem_coe.mpr (hbeq ▸ hbi)

private lemma greedy_Icc_step {N : ℕ} (hN : 0 < N) {S U : Finset ℕ}
    (hS : S ⊆ Finset.Icc 1 N) (hU : U ⊆ Finset.Icc 1 N) :
    ∃ t : ℤ,
      ((U.filter (fun (u : ℕ) => ¬ ∃ b ∈ S, (u : ℤ) = (b : ℤ) + t)).card : ℝ) ≤
        (U.card : ℝ) * (1 - (S.card : ℝ) / (2 * (N : ℝ))) := by
  let T : Finset ℤ := Finset.Icc (-(N : ℤ)) ((N : ℤ) - 1)
  have hTne : T.Nonempty := ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have hTcard : T.card = 2 * N := by
    simp only [T, Int.card_Icc]
    omega
  let cov : ℤ → Finset ℕ := fun t => U.filter (fun (u : ℕ) => ∃ b ∈ S, (u : ℤ) = (b : ℤ) + t)
  have hsum : ∑ t ∈ T, (cov t).card = U.card * S.card := by
    have h1 : ∑ t ∈ T, (cov t).card =
        ∑ t ∈ T, ∑ u ∈ U, if (∃ b ∈ S, (u : ℤ) = (b : ℤ) + t) then 1 else 0 :=
      Finset.sum_congr rfl fun t _ => by
        dsimp [cov]
        rw [Finset.card_filter]
    rw [h1, Finset.sum_comm]
    calc
      ∑ u ∈ U, ∑ t ∈ T, (if (∃ b ∈ S, (u : ℤ) = (b : ℤ) + t) then 1 else 0)
          = ∑ u ∈ U, (T.filter (fun t => ∃ b ∈ S, (u : ℤ) = (b : ℤ) + t)).card :=
            Finset.sum_congr rfl fun u _ => by rw [Finset.card_filter]
      _ = ∑ _u ∈ U, S.card := by
            refine Finset.sum_congr rfl fun u hu => ?_
            have huI := Finset.mem_Icc.mp (hU hu)
            have hfilt : T.filter (fun t => ∃ b ∈ S, (u : ℤ) = (b : ℤ) + t) =
                S.image (fun (b : ℕ) => (u : ℤ) - (b : ℤ)) := by
              ext t
              simp only [Finset.mem_filter, Finset.mem_image, T, Finset.mem_Icc]
              constructor
              · rintro ⟨-, b, hb, heq⟩
                exact ⟨b, hb, by omega⟩
              · rintro ⟨b, hb, rfl⟩
                have hbI := Finset.mem_Icc.mp (hS hb)
                exact ⟨⟨by omega, by omega⟩, b, hb, by omega⟩
            rw [hfilt, Finset.card_image_of_injective S (fun (b₁ b₂ : ℕ) heq => by omega)]
      _ = U.card * S.card := by rw [Finset.sum_const, smul_eq_mul]
  obtain ⟨t, htT, hmax⟩ := Finset.exists_max_image T (fun t => (cov t).card) hTne
  refine ⟨t, ?_⟩
  have havg : U.card * S.card ≤ 2 * N * (cov t).card := by
    calc
      U.card * S.card = ∑ s ∈ T, (cov s).card := hsum.symm
      _ ≤ ∑ _s ∈ T, (cov t).card := Finset.sum_le_sum fun s hs => hmax s hs
      _ = T.card * (cov t).card := by rw [Finset.sum_const, smul_eq_mul]
      _ = 2 * N * (cov t).card := by rw [hTcard]
  have hcompl : (U.filter (fun (u : ℕ) => ¬ ∃ b ∈ S, (u : ℤ) = (b : ℤ) + t)).card + (cov t).card =
      U.card := by
    dsimp [cov]
    rw [add_comm]
    exact U.card_filter_add_card_filter_not (fun (u : ℕ) => ∃ b ∈ S, (u : ℤ) = (b : ℤ) + t)
  have hNreal : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  have havgR : (U.card : ℝ) * (S.card : ℝ) ≤ (2 * (N : ℝ)) * ((cov t).card : ℝ) := by
    exact_mod_cast havg
  have hcovR : (U.card : ℝ) * ((S.card : ℝ) / (2 * (N : ℝ))) ≤ ((cov t).card : ℝ) := by
    rw [show (U.card : ℝ) * ((S.card : ℝ) / (2 * (N : ℝ))) =
      ((U.card : ℝ) * (S.card : ℝ)) / (2 * (N : ℝ)) by ring, div_le_iff₀ hNreal]
    linarith
  have hcomplR : ((U.filter (fun (u : ℕ) => ¬ ∃ b ∈ S, (u : ℤ) = (b : ℤ) + t)).card : ℝ) +
      ((cov t).card : ℝ) = (U.card : ℝ) := by
    exact_mod_cast hcompl
  linarith

private lemma greedy_Icc_iter {N : ℕ} (hN : 0 < N) {S : Finset ℕ}
    (hS : S ⊆ Finset.Icc 1 N) (hScard : S.card ≤ N) (s : ℕ) :
    ∃ ts : Fin s → ℤ,
      (((Finset.Icc 1 N).filter (fun (u : ℕ) => ∀ i : Fin s, ¬ ∃ b ∈ S, (u : ℤ) = (b : ℤ) + ts i)).card : ℝ) ≤
        (N : ℝ) * (1 - (S.card : ℝ) / (2 * (N : ℝ))) ^ s := by
  induction s with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    have hcard : (Finset.Icc 1 N).card = N := by rw [Nat.card_Icc]; omega
    simp [hcard]
  | succ s ih =>
    obtain ⟨ts, hts⟩ := ih
    set U : Finset ℕ :=
      (Finset.Icc 1 N).filter (fun (u : ℕ) => ∀ i : Fin s, ¬ ∃ b ∈ S, (u : ℤ) = (b : ℤ) + ts i)
    obtain ⟨tnew, htnew⟩ := greedy_Icc_step hN hS
      (Finset.filter_subset
        (fun (u : ℕ) => ∀ i : Fin s, ¬ ∃ b ∈ S, (u : ℤ) = (b : ℤ) + ts i)
        (Finset.Icc 1 N))
    let ts' : Fin (s + 1) → ℤ := Fin.snoc ts tnew
    refine ⟨ts', ?_⟩
    have hfilt_eq :
        (Finset.Icc 1 N).filter (fun (u : ℕ) => ∀ i : Fin (s + 1), ¬ ∃ b ∈ S, (u : ℤ) = (b : ℤ) + ts' i) =
          U.filter (fun (u : ℕ) => ¬ ∃ b ∈ S, (u : ℤ) = (b : ℤ) + tnew) := by
      ext u
      simp only [U, Finset.mem_filter, and_assoc]
      constructor
      · rintro ⟨hu, hall⟩
        refine ⟨hu, fun i => ?_, ?_⟩
        · simpa [ts', Fin.snoc_castSucc] using hall i.castSucc
        · simpa [ts', Fin.snoc_last] using hall (Fin.last s)
      · rintro ⟨hu, hprev, hlast⟩
        refine ⟨hu, fun i => ?_⟩
        refine Fin.lastCases ?_ ?_ i
        · simpa [ts', Fin.snoc_last] using hlast
        · intro j
          simpa [ts', Fin.snoc_castSucc] using hprev j
    have hfac_nonneg : 0 ≤ 1 - (S.card : ℝ) / (2 * (N : ℝ)) := by
      have hNpos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
      have hle : (S.card : ℝ) ≤ 2 * (N : ℝ) := by
        have : (S.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hScard
        linarith
      rw [sub_nonneg, div_le_one hNpos]
      exact hle
    rw [hfilt_eq, pow_succ]
    calc
      ((U.filter (fun (u : ℕ) => ¬ ∃ b ∈ S, (u : ℤ) = (b : ℤ) + tnew)).card : ℝ)
          ≤ (U.card : ℝ) * (1 - (S.card : ℝ) / (2 * (N : ℝ))) := htnew
      _ ≤ ((N : ℝ) * (1 - (S.card : ℝ) / (2 * (N : ℝ))) ^ s) *
            (1 - (S.card : ℝ) / (2 * (N : ℝ))) :=
          mul_le_mul_of_nonneg_right hts hfac_nonneg
      _ = (N : ℝ) * ((1 - (S.card : ℝ) / (2 * (N : ℝ))) ^ s *
            (1 - (S.card : ℝ) / (2 * (N : ℝ)))) := by ring

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R41_H2_R2_H2_R1_H1_R1.H2 := by
  filter_upwards [eventually_ge_atTop (3 : ℕ)] with N hN3
  have hN_pos : 0 < N := by omega
  have hN_real : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hlog_gt_one : (1 : ℝ) < Real.log (N : ℝ) := by
    have he : Real.exp 1 < (N : ℝ) := by
      have h3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
      linarith [Real.exp_one_lt_d9]
    calc
      (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log (N : ℝ) := Real.log_lt_log (Real.exp_pos 1) he
  intro k S hSne hSsub hSfree
  have hS_le_N : S.card ≤ N := by
    have hle := Finset.card_le_card hSsub
    rw [Nat.card_Icc] at hle
    omega
  have hS_pos : 0 < S.card := Finset.card_pos.mpr hSne
  have hS_real : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS_pos
  by_cases hk : 2 ≤ k
  · let r : ℕ := Nat.floor (2 * (N : ℝ) * Real.log (N : ℝ) / (S.card : ℝ)) + 1
    have hr_pos : 0 < r := Nat.succ_pos _
    obtain ⟨ts, hts⟩ := greedy_Icc_iter hN_pos hSsub hS_le_N r
    let rem : Finset ℕ :=
      (Finset.Icc 1 N).filter (fun (u : ℕ) => ∀ i : Fin r, ¬ ∃ b ∈ S, (u : ℤ) = (b : ℤ) + ts i)
    have huncov_zero : rem.card = 0 := by
      set p : ℝ := (S.card : ℝ) / (2 * (N : ℝ))
      have h1mp_nonneg : 0 ≤ 1 - p := by
        have : (S.card : ℝ) ≤ 2 * (N : ℝ) := by
          have : (S.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hS_le_N
          linarith
        dsimp [p]
        rw [sub_nonneg, div_le_one (by positivity)]
        exact this
      have h1mp_exp : 1 - p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
      have hr_gt : 2 * (N : ℝ) * Real.log (N : ℝ) / (S.card : ℝ) < (r : ℝ) := by
        dsimp [r]
        push_cast
        exact Nat.lt_floor_add_one _
      have hrp_gt : Real.log (N : ℝ) < (r : ℝ) * p := by
        have h1 := (div_lt_iff₀ hS_real).mp hr_gt
        have h2 : (r : ℝ) * p = ((r : ℝ) * (S.card : ℝ)) / (2 * (N : ℝ)) := by dsimp [p]; ring
        rw [h2, lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (N : ℝ))]
        linarith
      have hlt1 : (rem.card : ℝ) < 1 := by
        calc
          (rem.card : ℝ) ≤ (N : ℝ) * (1 - p) ^ r := hts
          _ ≤ (N : ℝ) * (Real.exp (-p)) ^ r :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1mp_nonneg h1mp_exp r) hN_real.le
          _ = (N : ℝ) * Real.exp (-((r : ℝ) * p)) := by
              rw [← Real.exp_nat_mul]
              congr 2
              ring
          _ < (N : ℝ) * Real.exp (-Real.log (N : ℝ)) :=
              mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) hN_real
          _ = (N : ℝ) * (N : ℝ)⁻¹ := by rw [Real.exp_neg, Real.exp_log hN_real]
          _ = 1 := mul_inv_cancel₀ hN_real.ne'
      have hlt1_nat : rem.card < 1 := by
        exact_mod_cast hlt1
      omega
    have hcover : ∀ u ∈ Finset.Icc 1 N, ∃ i : Fin r, ∃ b ∈ S, (u : ℤ) = (b : ℤ) + ts i := by
      intro u hu
      by_contra hnone
      have hnone' : ∀ i : Fin r, ¬ ∃ b ∈ S, (u : ℤ) = (b : ℤ) + ts i := fun i hi => hnone ⟨i, hi⟩
      have hmem : u ∈ rem := Finset.mem_filter.mpr ⟨hu, hnone'⟩
      have hpos : 0 < rem.card := Finset.card_pos.mpr ⟨u, hmem⟩
      omega
    let c : ℕ → Fin r := fun u =>
      if h : ∃ i : Fin r, ∃ b ∈ S, (u : ℤ) = (b : ℤ) + ts i then Classical.choose h else ⟨0, hr_pos⟩
    refine ⟨r, c, ?_, ?_⟩
    · have hr_le : (r : ℝ) ≤ 2 * (N : ℝ) * Real.log (N : ℝ) / (S.card : ℝ) + 1 := by
        dsimp [r]
        push_cast
        have hnn : 0 ≤ 2 * (N : ℝ) * Real.log (N : ℝ) / (S.card : ℝ) := by positivity
        linarith [Nat.floor_le hnn]
      have hS_le_NR : (S.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hS_le_N
      calc
        (r : ℝ) * (S.card : ℝ)
            ≤ (2 * (N : ℝ) * Real.log (N : ℝ) / (S.card : ℝ) + 1) * (S.card : ℝ) :=
              mul_le_mul_of_nonneg_right hr_le hS_real.le
        _ = 2 * (N : ℝ) * Real.log (N : ℝ) + (S.card : ℝ) := by
              rw [add_mul, one_mul, div_mul_cancel₀ _ hS_real.ne']
        _ ≤ 2 * (N : ℝ) * Real.log (N : ℝ) + (N : ℝ) := by linarith
        _ ≤ 4 * (N : ℝ) * Real.log (N : ℝ) := by nlinarith
    · intro i
      refine isAPOfLengthFree_of_translate hk hSfree (t := ts i) fun u hu => ?_
      obtain ⟨huI, hcu⟩ := Finset.mem_filter.mp hu
      have hex := hcover u huI
      have hspec : ∃ b ∈ S, (u : ℤ) = (b : ℤ) + ts (c u) := by
        dsimp only [c]
        rw [dif_pos hex]
        exact Classical.choose_spec hex
      rwa [hcu] at hspec
  · refine ⟨1, fun _ => ⟨0, by decide⟩, ?_, ?_⟩
    · have hS_le_NR : (S.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hS_le_N
      push_cast
      nlinarith
    · intro _ _ _ _
      exact_mod_cast (show k ≤ 1 by omega)
