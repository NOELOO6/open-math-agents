import OMAReductions.R_oeis_a018894_R2

namespace OMA.P_oeis_a018894_R2_H1

open ArithmeticFunction
open OMA.S_oeis_a018894

private lemma sigma_prime_mul_bound (p n : ℕ) (hp : p.Prime) (hn : 0 < n) :
    sigma 1 (p*n) ≤ sigma 1 p * sigma 1 n := by
  obtain ⟨e,m,hm,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hp.ne_one
  have hc := hp.coprime_iff_not_dvd.mpr hm
  have hc1 := hc.pow_left e
  have hc2 := hc.pow_left (e+1)
  have form : p * (p^e*m) = p^(e+1)*m := by ring
  rw [form,isMultiplicative_sigma.map_mul_of_coprime hc2,
    isMultiplicative_sigma.map_mul_of_coprime hc1,←mul_assoc]
  apply Nat.mul_le_mul_right
  have sp : sigma 1 p = 1+p := by
    simpa [Finset.sum_range_succ] using (sigma_one_apply_prime_pow (i:=1) hp)
  rw [sp,sigma_one_apply_prime_pow hp,sigma_one_apply_prime_pow hp,
    Finset.sum_range_succ,add_mul,one_mul,pow_succ]
  have term : p^e ≤ ∑ k ∈ Finset.range (e+1), p^k := by
    exact Finset.single_le_sum (fun i _ => Nat.zero_le (p^i)) (Finset.mem_range.mpr (by omega : e<e+1))
  nlinarith [Nat.mul_le_mul_right p term]

private lemma ratio_prime_le (p n : ℕ) (hp : p.Prime) (hn : 0<n) :
    ratio (p*n) ≤ ratio p * ratio n := by
  have numer : (sigma 1 (p*n) : ℚ) ≤ (sigma 1 p:ℚ)*(sigma 1 n:ℚ) := by
    exact_mod_cast sigma_prime_mul_bound p n hp hn
  have denom : (p.totient:ℚ)*(n.totient:ℚ) ≤ ((p*n).totient:ℚ) := by
    exact_mod_cast Nat.totient_super_multiplicative p n
  have d1 : (0:ℚ)<p.totient := by exact_mod_cast Nat.totient_pos.mpr hp.pos
  have d2 : (0:ℚ)<n.totient := by exact_mod_cast Nat.totient_pos.mpr hn
  unfold ratio
  rw [div_mul_div_comm]
  exact div_le_div₀ (by positivity) numer (mul_pos d1 d2) denom

theorem main : OMA.R_oeis_a018894_R2.H1 := ratio_prime_le

end OMA.P_oeis_a018894_R2_H1

theorem OMA.solution : OMA.R_oeis_a018894_R2.H1 := OMA.P_oeis_a018894_R2_H1.main
