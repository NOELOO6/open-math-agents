import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R8_H2_R2_H1_R2

/-!
# Proof of `Erdos1052.erdos_1052.R2.H2.R8.H2.R2.H1.R2.H1`

By induction on `k`, any positive terminal first coordinate `v = ((peel^[k]) (n, b)).1`
produces a finite set `P` of primes strictly below `b` outside
`{2, 3, 5, 19, 23, 137, 139, 151, 547, 4831, 9661}` satisfying
`n * ∏ p ∈ P, (p + 1) = v * ∏ p ∈ P, p`.
-/

open scoped BigOperators

private def peelFn (s : ℕ × ℕ) : ℕ × ℕ :=
  let p := (s.1.primeFactors \ {2, 3, 139}).sup id
  if p = 0 then s
  else if p < s.2 ∧ p ∉ ({5, 19, 23, 137, 151, 547, 4831, 9661} : Finset ℕ) then
    (s.1 / p * (p + 1), p)
  else (0, 0)

private lemma peelFn_zero (k : ℕ) : (peelFn^[k]) (0, 0) = (0, 0) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    simp [peelFn]

private lemma peelFn_inv (k : ℕ) :
    ∀ n b v : ℕ, 0 < v → ((peelFn^[k]) (n, b)).1 = v →
      ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p < b ∧
        p ∉ ({2, 3, 5, 19, 23, 137, 139, 151, 547, 4831, 9661} : Finset ℕ)) ∧
        n * (∏ p ∈ P, (p + 1)) = v * ∏ p ∈ P, p := by
  induction k with
  | zero =>
    intro n b v _ hEq
    simp only [Function.iterate_zero, id_eq] at hEq
    exact ⟨∅, by simp, by simp [hEq]⟩
  | succ k ih =>
    intro n b v hv hEq
    rw [Function.iterate_succ_apply] at hEq
    set S : Finset ℕ := n.primeFactors \ {2, 3, 139}
    set p : ℕ := S.sup id
    by_cases hp0 : p = 0
    · have hstep : peelFn (n, b) = (n, b) := by
        dsimp only [peelFn]
        exact if_pos hp0
      rw [hstep] at hEq
      exact ih n b v hv hEq
    · by_cases hcond : p < b ∧ p ∉ ({5, 19, 23, 137, 151, 547, 4831, 9661} : Finset ℕ)
      · have hstep : peelFn (n, b) = (n / p * (p + 1), p) := by
          dsimp only [peelFn]
          rw [if_neg hp0, if_pos hcond]
        rw [hstep] at hEq
        obtain ⟨P', hP'_prop, hP'_eq⟩ := ih (n / p * (p + 1)) p v hv hEq
        have hSne : S.Nonempty := by
          by_contra h
          rw [Finset.not_nonempty_iff_eq_empty] at h
          apply hp0
          simp [p, h]
        have hp_mem : p ∈ S := by
          have hmax : S.sup id = S.max' hSne :=
            le_antisymm
              (Finset.sup_le fun x hx => Finset.le_max' S x hx)
              (Finset.le_sup (f := id) (Finset.max'_mem S hSne))
          simpa [p, hmax] using Finset.max'_mem S hSne
        have hp_pf : p ∈ n.primeFactors := (Finset.mem_sdiff.mp hp_mem).1
        have hp_not1 : p ∉ ({2, 3, 139} : Finset ℕ) := (Finset.mem_sdiff.mp hp_mem).2
        have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
        have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp_pf
        have hp_notP' : p ∉ P' := fun h => lt_irrefl p (hP'_prop p h).2.1
        have hp_avoid : p ∉ ({2, 3, 5, 19, 23, 137, 139, 151, 547, 4831, 9661} : Finset ℕ) := by
          have h2 := hcond.2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp_not1 h2 ⊢
          omega
        refine ⟨insert p P', ?_, ?_⟩
        · intro q hq
          rcases Finset.mem_insert.mp hq with rfl | hq'
          · exact ⟨hp_prime, hcond.1, hp_avoid⟩
          · obtain ⟨hq1, hq2, hq3⟩ := hP'_prop q hq'
            exact ⟨hq1, lt_trans hq2 hcond.1, hq3⟩
        · rw [Finset.prod_insert hp_notP', Finset.prod_insert hp_notP']
          have hdiv : n / p * p = n := Nat.div_mul_cancel hp_dvd
          calc n * ((p + 1) * ∏ q ∈ P', (q + 1))
              = (n / p * p) * ((p + 1) * ∏ q ∈ P', (q + 1)) := by rw [hdiv]
            _ = p * (n / p * (p + 1) * ∏ q ∈ P', (q + 1)) := by ring
            _ = p * (v * ∏ q ∈ P', q) := by rw [hP'_eq]
            _ = v * (p * ∏ q ∈ P', q) := by ring
      · have hstep : peelFn (n, b) = (0, 0) := by
          dsimp only [peelFn]
          rw [if_neg hp0, if_neg hcond]
        rw [hstep, peelFn_zero] at hEq
        simp at hEq
        omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R8_H2_R2_H1_R2.H1 := by
  intro n b k v hv hEq
  exact peelFn_inv k n b v hv hEq
