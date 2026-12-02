import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R3_H3_R4

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R3_H3_R4.H2 := by
  intro p n i hp hip hin hdvd
  dsimp only
  set q := (n - i) / p with hq_def
  have hmul : p * q = n - i := Nat.mul_div_cancel' hdvd
  have hn_eq : n = p * q + i := by omega
  refine Finset.card_le_card_of_injOn (fun j => j + 1) ?_ ?_
  · intro j hj
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hj ⊢
    obtain ⟨⟨hj1, hjlog⟩, hcarry⟩ := hj
    have h2q_ne : 2 * q ≠ 0 := by
      intro h0
      rw [h0, Nat.log_zero_right] at hjlog
      omega
    have hpj_le : p ^ j ≤ 2 * q := Nat.pow_le_of_le_log h2q_ne hjlog
    have hpn_le : p ^ (j + 1) ≤ 2 * n := by
      rw [pow_succ']
      calc
        p * p ^ j ≤ p * (2 * q) := Nat.mul_le_mul_left p hpj_le
        _ = 2 * (p * q) := by ring
        _ ≤ 2 * (p * q + i) := by omega
        _ = 2 * n := by rw [hn_eq]
    have hmod_eq : n % p ^ (j + 1) = p * (q % p ^ j) + i := by
      have hdiv : q = p ^ j * (q / p ^ j) + q % p ^ j := (Nat.div_add_mod q (p ^ j)).symm
      have hn_decomp : n = p ^ (j + 1) * (q / p ^ j) + (p * (q % p ^ j) + i) := by
        calc
          n = p * q + i := hn_eq
          _ = p * (p ^ j * (q / p ^ j) + q % p ^ j) + i := by nth_rw 1 [hdiv]
          _ = p ^ (j + 1) * (q / p ^ j) + (p * (q % p ^ j) + i) := by rw [pow_succ']; ring
      have hrem_lt : p * (q % p ^ j) + i < p ^ (j + 1) := by
        have hqmod_lt : q % p ^ j < p ^ j := Nat.mod_lt q (pow_pos hp.pos j)
        rw [pow_succ']
        have hstep : p * (q % p ^ j + 1) ≤ p * p ^ j := Nat.mul_le_mul_left p hqmod_lt
        linarith
      rw [hn_decomp, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
    dsimp only
    refine ⟨⟨by omega, Nat.le_log_of_pow_le hp.one_lt hpn_le⟩, ?_⟩
    rw [hmod_eq, pow_succ']
    calc
      p * p ^ j ≤ p * (2 * (q % p ^ j)) := Nat.mul_le_mul_left p hcarry
      _ = 2 * (p * (q % p ^ j)) := by ring
      _ ≤ 2 * (p * (q % p ^ j) + i) := by omega
  · intro a _ b _ hab
    dsimp only at hab
    omega
