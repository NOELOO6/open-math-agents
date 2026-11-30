import OMAStatements.S_mo_510477
import Mathlib

/-!
# The prime-gap waiting times in the even-sopfr sequence are unbounded

Credit: @NOELOO6. Original question: https://mathoverflow.net/questions/510477
Statement by @SwetoFill. The formula measures waiting after all smaller primes have appeared.
The inversion-only delay mentioned in the numerical examples is a different statistic.
-/
open OMA.S_mo_510477

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_510477.main) := by
  classical
  rintro ⟨C, hC⟩
  let E (n : ℕ) : Prop := 2 ≤ n ∧ Even n.primeFactorsList.sum
  let pick (i : ℕ) := if Even (3*i+4).primeFactorsList.sum then 3*i+4 else 3*(3*i+4)
  have hpick (i : ℕ) : E (pick i) := by
    dsimp only [pick, E]
    split_ifs with h
    · exact ⟨by omega, h⟩
    · refine ⟨by omega, ?_⟩
      have hsum := (Nat.perm_primeFactorsList_mul (a := 3) (b := 3*i+4) (by decide) (by omega)).sum_eq
      rw [hsum, List.sum_append, Nat.primeFactorsList_prime (by decide : Nat.Prime 3)]
      simp only [List.sum_cons, List.sum_nil, add_zero]
      rw [Nat.even_iff] at h ⊢
      omega
  have pinj : Function.Injective pick := by
    intro i j e
    dsimp only [pick] at e
    split_ifs at e <;> omega
  have infE : (Set.ofPred E).Infinite := Set.infinite_of_injective_forall_mem pinj hpick
  have monoE : StrictMono evenSopfr := Nat.nth_strictMono infE
  have density (n : ℕ) : evenSopfr n ≤ 9*n+12 := by
    have hsub : (Finset.range (n+1)).image pick ⊆ (Finset.range (9*n+13)).filter E := by
      intro x hx
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_range.mpr ?_, hpick j⟩
      have := Finset.mem_range.mp hj
      dsimp only [pick]
      split_ifs <;> omega
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ pinj, Finset.card_range, ← Nat.count_eq_card_filter_range] at hc
    have hh := Nat.nth_lt_of_lt_count (p := E) (k := n) (n := 9*n+13) hc
    change Nat.nth E n ≤ 9*n+12
    omega
  let p := Nat.nth Nat.Prime
  have pm : StrictMono p := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hp (i : ℕ) : (p i).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i
  have hit (i : ℕ) : gap (firstGap (p i)) = p i := Nat.sInf_mem (hC _ (hp i)).1
  have bound (i : ℕ) : firstGap (p i) ≤ (i+1)*C := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      have hsup : ((Finset.range (p i)).filter Nat.Prime).sup firstGap ≤ i*C := by
        apply Finset.sup_le
        intro q hq
        obtain ⟨hlt,hq⟩ := Finset.mem_filter.mp hq
        obtain ⟨j,hj⟩ := Nat.subset_range_nth hq
        change p j = q at hj
        subst q
        have hji : j < i := pm.lt_iff_lt.mp (Finset.mem_range.mp hlt)
        exact (ih j hji).trans (Nat.mul_le_mul_right C hji)
      have hd := (hC _ (hp i)).2
      unfold debt at hd
      rw [Nat.add_mul, one_mul]
      omega
  have telescope (N : ℕ) : (∑ j ∈ Finset.range N, gap j) + evenSopfr 0 = evenSopfr N := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have hm : evenSopfr N ≤ evenSopfr (N+1) := monoE.monotone (Nat.le_succ N)
      change (∑ j ∈ Finset.range N, gap j) + (evenSopfr (N+1) - evenSopfr N) + evenSopfr 0 = evenSopfr (N+1)
      omega
  let K := 40*(C+1)
  let L := 2*K*C+1
  let first (i : ℕ) := firstGap (p (K+i))
  have first_inj : Function.Injective first := by
    intro i j eq
    have e := congrArg gap eq
    change gap (firstGap (p (K+i))) = gap (firstGap (p (K+j))) at e
    rw [hit, hit] at e
    have := pm.injective e
    omega
  have subset : (Finset.range K).image first ⊆ Finset.range L := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    have hi' := Finset.mem_range.mp hi
    have h1 : K+i+1 ≤ 2*K := by omega
    have h2 := (bound (K+i)).trans (Nat.mul_le_mul_right C h1)
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le h2)
  have hlarge : K*K ≤ ∑ j ∈ Finset.range L, gap j := calc
    K*K = ∑ _i ∈ Finset.range K, K := by simp
    _ ≤ ∑ i ∈ Finset.range K, gap (first i) := by
      apply Finset.sum_le_sum
      intro i hi
      change K ≤ gap (firstGap (p (K+i)))
      rw [hit]
      have hle : K+i ≤ p (K+i) := pm.id_le _
      omega
    _ = ∑ j ∈ (Finset.range K).image first, gap j := by
      rw [Finset.sum_image]; exact fun i _ j _ e => first_inj e
    _ ≤ ∑ j ∈ Finset.range L, gap j := Finset.sum_le_sum_of_subset_of_nonneg subset (by intros; omega)
  have htop : K*K ≤ 9*L+12 := (hlarge.trans (by have := telescope L; omega)).trans (density L)
  dsimp [K,L] at htop
  nlinarith [Nat.zero_le (C^2)]
