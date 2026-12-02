import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R9_H2_R1_H2_R2

/-!
# Erdos1052.erdos_1052.R2.H2.R9.H2.R1.H2.R2.H1

Two distinct shifts `1 + p₁`, `1 + p₂` sharing a least odd prime factor `q > max 2 c`
would force `q ^ 2` to divide the squarefree product of `S`.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H2_R1_H2_R2.H1 := by
  intro a c S hc hS hdvd
  dsimp only
  intro p₁ hp₁ p₂ hp₂ hfeq
  by_contra hne
  have hp₁' : p₁ ∈ S ∧ max 2 c < (ordCompl[2] (1 + p₁)).minFac :=
    Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)
  have hp₂' : p₂ ∈ S ∧ max 2 c < (ordCompl[2] (1 + p₂)).minFac :=
    Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)
  set q := (ordCompl[2] (1 + p₁)).minFac with hq_def
  have hq2 : 2 < q := lt_of_le_of_lt (le_max_left 2 c) hp₁'.2
  have hqc : c < q := lt_of_le_of_lt (le_max_right 2 c) hp₁'.2
  have hord1_ne1 : ordCompl[2] (1 + p₁) ≠ 1 := by
    intro h1
    rw [h1, Nat.minFac_one] at hq_def
    omega
  have hq_prime : q.Prime := by
    rw [hq_def]
    exact Nat.minFac_prime hord1_ne1
  have hq_dvd_1 : q ∣ 1 + p₁ :=
    dvd_trans (Nat.minFac_dvd _) (Nat.ordCompl_dvd (1 + p₁) 2)
  have hq_dvd_2 : q ∣ 1 + p₂ := by
    have hq_eq2 : q = (ordCompl[2] (1 + p₂)).minFac := hfeq
    rw [hq_eq2]
    exact dvd_trans (Nat.minFac_dvd _) (Nat.ordCompl_dvd (1 + p₂) 2)
  have hpair_sub : ({p₁, p₂} : Finset ℕ) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hp₁'.1
    · exact hp₂'.1
  have hpair_dvd : (1 + p₁) * (1 + p₂) ∣ ∏ p ∈ S, (1 + p) := by
    have h := Finset.prod_dvd_prod_of_subset ({p₁, p₂} : Finset ℕ) S (fun p => 1 + p) hpair_sub
    rwa [Finset.prod_pair hne] at h
  have hq2_dvd_rhs : q * q ∣ 2 ^ (a + 1) * c * ∏ p ∈ S, p :=
    dvd_trans (mul_dvd_mul hq_dvd_1 hq_dvd_2) (dvd_trans hpair_dvd hdvd)
  have hq_cop_2 : Nat.Coprime q 2 :=
    (hq_prime.coprime_iff_not_dvd).mpr (fun h => by
      have := Nat.le_of_dvd (by decide) h
      omega)
  have hq_cop_c : Nat.Coprime q c :=
    (hq_prime.coprime_iff_not_dvd).mpr (fun h => by
      have := Nat.le_of_dvd hc h
      omega)
  have hq2_cop : Nat.Coprime (q * q) (2 ^ (a + 1) * c) :=
    ((hq_cop_2.pow_right (a + 1)).mul_right hq_cop_c).mul_left
      ((hq_cop_2.pow_right (a + 1)).mul_right hq_cop_c)
  have hq2_dvd_prod : q * q ∣ ∏ p ∈ S, p :=
    hq2_cop.dvd_of_dvd_mul_left hq2_dvd_rhs
  have hq_dvd_prod : q ∣ ∏ p ∈ S, p := dvd_trans (dvd_mul_right q q) hq2_dvd_prod
  have hq_mem : q ∈ S := by
    obtain ⟨r, hrS, hqr⟩ := (hq_prime.prime.dvd_finsetProd_iff _).mp hq_dvd_prod
    have hreq : q = r := (Nat.prime_dvd_prime_iff_eq hq_prime (hS r hrS)).mp hqr
    rwa [hreq]
  rw [← Finset.mul_prod_erase S (fun p => p) hq_mem] at hq2_dvd_prod
  have hq_dvd_erase : q ∣ ∏ p ∈ S.erase q, p :=
    (mul_dvd_mul_iff_left hq_prime.ne_zero).mp hq2_dvd_prod
  obtain ⟨r, hrE, hqr⟩ := (hq_prime.prime.dvd_finsetProd_iff _).mp hq_dvd_erase
  have hr_ne : r ≠ q := (Finset.mem_erase.mp hrE).1
  have hr_mem : r ∈ S := (Finset.mem_erase.mp hrE).2
  have hreq : q = r := (Nat.prime_dvd_prime_iff_eq hq_prime (hS r hr_mem)).mp hqr
  exact hr_ne hreq.symm
