import OMAStatements.S_oeis_a185726
namespace OMA.S_oeis_a185726
open Polynomial
open scoped Polynomial PowerSeries
private theorem product_eq {F : PowerSeries ℚ} {D S : ℚ[X]}
    (hD : (D : PowerSeries ℚ)*F=(numerator : PowerSeries ℚ))
    (hS : (annihilator : PowerSeries ℚ)*F=(S : PowerSeries ℚ)) :
    D*S=numerator*annihilator := by
  apply (Polynomial.coe_injective ℚ)
  rw [Polynomial.coe_mul,Polynomial.coe_mul,←hD,←hS];ring

theorem impossible : ¬ RowClaim := by
  rintro ⟨F,D,S,hs,hd,hr⟩
  have eq := product_eq hd hr
  have e0 : (numerator*annihilator).eval 0=1 := by simp [numerator,annihilator]
  have ne : numerator*annihilator≠0 := by intro e;rw [e] at e0;norm_num at e0
  have degree := Polynomial.natDegree_le_of_dvd (show D ∣ numerator*annihilator from ⟨S,eq.symm⟩) ne
  have bound : (numerator*annihilator).natDegree ≤ 8 := by
    unfold numerator annihilator
    compute_degree
  have zero := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : D.natDegree<9)
  have conv (k : ℕ) : (∑ i ∈ Finset.range (k+1), D.coeff i * PowerSeries.coeff (k-i) F)
      = numerator.coeff k := by
    have e := congrArg (PowerSeries.coeff k) hd
    rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
      PowerSeries.coeff i (D : PowerSeries ℚ) * PowerSeries.coeff j F)] at e
    simpa only [Polynomial.coeff_coe] using e
  have f0 : PowerSeries.coeff 0 F = 1 := (hs 0 (by decide)).trans rfl
  have f1 : PowerSeries.coeff 1 F = 3 := (hs 1 (by decide)).trans rfl
  have f2 : PowerSeries.coeff 2 F = 8 := (hs 2 (by decide)).trans rfl
  have f3 : PowerSeries.coeff 3 F = 18 := (hs 3 (by decide)).trans rfl
  have f4 : PowerSeries.coeff 4 F = 35 := (hs 4 (by decide)).trans rfl
  have f5 : PowerSeries.coeff 5 F = 61 := (hs 5 (by decide)).trans rfl
  have f6 : PowerSeries.coeff 6 F = 98 := (hs 6 (by decide)).trans rfl
  have f7 : PowerSeries.coeff 7 F = 148 := (hs 7 (by decide)).trans rfl
  have f8 : PowerSeries.coeff 8 F = 213 := (hs 8 (by decide)).trans rfl
  have f9 : PowerSeries.coeff 9 F = 295 := (hs 9 (by decide)).trans rfl
  have e0 := conv 0
  have e1 := conv 1
  have e2 := conv 2
  have e3 := conv 3
  have e4 := conv 4
  have e5 := conv 5
  have e6 := conv 6
  have e7 := conv 7
  have e8 := conv 8
  have e9 := conv 9
  norm_num [Finset.sum_range_succ,numerator,Polynomial.coeff_X_pow,Polynomial.coeff_one,f0,f1,f2,f3,f4,f5,f6,f7,f8,f9] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9
  linarith

end OMA.S_oeis_a185726

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a185726.main) := OMA.S_oeis_a185726.impossible
