import OMAReductions.R_oeis_a306761_R1
import Mathlib

open OMA.S_oeis_a306761 in
theorem OMA.solution : OMA.R_oeis_a306761_R1.H2 := by
  intro n k hk even
  by_cases zero : k=0
  · simp [zero]
  have residue (p : ℕ) (prime : p.Prime) (div : p ∣ k) : k % 9 = (k/p) % 9 := by
    have mem := (Nat.mem_primeFactors (n:=k)).mpr ⟨prime,div,zero⟩
    have a := Nat.modEq_nine_digits_sum k
    have b := Nat.modEq_nine_digits_sum (k/p)
    have eq := hk.2 p mem
    exact a.trans (eq ▸ b.symm)
  have two := even.two_dvd
  have r₂ := residue 2 Nat.prime_two two
  have e₂ := Nat.mul_div_cancel' two
  have three : 3 ∣ k := by omega
  have r₃ := residue 3 Nat.prime_three three
  have e₃ := Nat.mul_div_cancel' three
  omega
