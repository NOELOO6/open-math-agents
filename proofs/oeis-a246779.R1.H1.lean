import OMAReductions.R_oeis_a246779_R1

/-! Euler’s nonsummability of the reciprocal primes forces infinitely many n with n (pₙ₊₁-pₙ)<3pₙ. At such n the exponential lower bound proves the raw prime-root differences are unbounded. Thus the conjectured record formula always holds as a lower bound. -/

namespace PrimeRecordEuler
open OMA.S_oeis_a246779 Filter

theorem not_summable_reciprocal : ¬Summable (fun n : ℕ => (1:ℝ)/(prime n:ℝ)) := by
  intro h
  have shifted := (summable_nat_add_iff 1).mpr h
  have h0 : Summable (fun n : ℕ => (1:ℝ)/(Nat.nth Nat.Prime n : ℝ)) := by
    simpa [prime] using shifted
  let e := @Nat.Subtype.orderIsoOfNat (Set.ofPred Nat.Prime) Nat.infinite_setOfPred_prime.to_subtype
  apply Nat.Primes.not_summable_one_div
  apply e.toEquiv.summable_iff.mp
  apply h0.congr
  intro n
  rw [Nat.nth_apply_eq_orderIsoOfNat Nat.infinite_setOfPred_prime]
  rfl

theorem nth_lower (n : ℕ) (hn : 0<n) : n≤prime n := by
  have h : ∀ k, k+1 ≤ Nat.nth Nat.Prime k := by
    intro k
    induction k with
    | zero => simp
    | succ i ih =>
      have ht : Nat.nth Nat.Prime i < Nat.nth Nat.Prime (i+1) :=
        Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self i)
      exact (Nat.succ_le_succ ih).trans ht
  unfold prime
  have hb := h (n-1)
  omega

theorem frequently_small_relative_gap (N : ℕ) :
    ∃ n : ℕ, N≤n ∧ 0<n ∧ (n:ℝ)*((prime (n+1):ℝ)-(prime n:ℝ)) < 3*(prime n:ℝ) := by
  by_contra! bad
  let K : ℕ := max 2 N
  have hK : 0<K := by dsimp [K]; omega
  have hKN : N≤K := Nat.le_max_right _ _
  have hKp : 0<prime K := lt_of_lt_of_le hK (nth_lower K hK)
  have reach : ∀ n : ℕ, K≤n → (n:ℝ)^2 * (prime K:ℝ) ≤ (K:ℝ)^2 * (prime n:ℝ) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      have hn0 : 0<n := by omega
      have hn1 : (1:ℝ)≤n := by exact_mod_cast hn0
      have hnpos : (0:ℝ)<n := by exact_mod_cast hn0
      have hp : (0:ℝ)≤prime n := by positivity
      have hstep := bad n (by omega) hn0
      have hz : ((n:ℝ)+1)^2*(prime n:ℝ) ≤ (n:ℝ)^2*(prime (n+1):ℝ) := by
        nlinarith only [mul_le_mul_of_nonneg_left hstep hnpos.le,
          mul_nonneg (sub_nonneg.mpr hn1) hp]
      have hprod := mul_le_mul_of_nonneg_right ih (sq_nonneg ((n:ℝ)+1))
      have hz' := mul_le_mul_of_nonneg_left hz (sq_nonneg (K:ℝ))
      push_cast
      apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hnpos)).mp
      nlinarith only [hprod,hz']
  apply not_summable_reciprocal
  let C := (K:ℝ)^2/(prime K:ℝ)
  have cover : Summable (fun n : ℕ => C*(1/(n:ℝ)^2)) :=
    (Real.summable_one_div_nat_pow.mpr (show 1<2 by decide)).mul_left C
  refine Summable.of_norm_bounded_eventually_nat cover ?_
  filter_upwards [eventually_ge_atTop K] with n hn
  have hn0 : (0:ℝ)<n := by exact_mod_cast (lt_of_lt_of_le hK hn)
  have hp0 : (0:ℝ)<prime n := by exact_mod_cast (lt_of_lt_of_le (lt_of_lt_of_le hK hn) (nth_lower n (by omega)))
  have hk0 : (0:ℝ)<prime K := by exact_mod_cast hKp
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  dsimp only [C]
  rw [div_mul_div_comm, mul_one, div_le_div_iff₀ hp0 (mul_pos hk0 (sq_pos_of_pos hn0))]
  nlinarith only [reach n hn]

theorem unbounded (v N : ℕ) : ∃ n : ℕ, N≤n ∧ (v:ℤ)<b n := by
  obtain ⟨m,hm⟩ := exists_nat_gt (Real.exp ((v:ℝ)+5))
  obtain ⟨n,hn,hn0,g⟩ := frequently_small_relative_gap (max m N)
  have hpN := nth_lower n hn0
  have hpr : (n:ℝ)≤prime n := by exact_mod_cast hpN
  have hnR : (0:ℝ)<n := by exact_mod_cast hn0
  have hpR : (0:ℝ)<prime n := hnR.trans_le hpr
  have hl : (v:ℝ)+5 < Real.log (prime n) := by
    apply (Real.lt_log_iff_exp_lt hpR).mpr
    exact hm.trans_le (by exact_mod_cast (show m≤prime n by omega))
  have e := Real.add_one_le_exp (Real.log (prime n)*(1/(n:ℝ)))
  have np : (prime n:ℝ)*(1+ Real.log (prime n)*(1/(n:ℝ))) ≤
      (prime n:ℝ)^(1+1/(n:ℝ)) := by
    rw [Real.rpow_add hpR,Real.rpow_one,Real.rpow_def_of_pos hpR]
    linarith only [mul_le_mul_of_nonneg_left e hpR.le]
  have hg : ((prime (n+1):ℝ)-(prime n:ℝ)) < 3*(prime n:ℝ)/(n:ℝ) :=
    (lt_div_iff₀ hnR).mpr (by linarith only [g])
  have extra : (v:ℝ)+2 < (prime n:ℝ)*(Real.log (prime n)-3)/(n:ℝ) := by
    apply (lt_div_iff₀ hnR).mpr
    nlinarith only [mul_lt_mul_of_pos_left hl hpR,mul_le_mul_of_nonneg_right hpr (by positivity : (0:ℝ)≤v+2)]
  have ends : (prime (n+1):ℝ)+(v:ℝ)+1 < (prime n:ℝ)^(1+1/(n:ℝ)) := by
    have he : (prime n:ℝ)*(1+Real.log (prime n)*(1/(n:ℝ))) =
        (prime n:ℝ)+(prime n:ℝ)*(Real.log (prime n)-3)/(n:ℝ)+3*(prime n:ℝ)/(n:ℝ) := by ring
    linarith only [hg,extra,np,he]
  refine ⟨n,by omega,?_⟩
  unfold b
  have hf : (prime (n+1):ℤ)+v+1 ≤ ⌊(prime n:ℝ)^(1+1/(n:ℝ))⌋ := by
    apply Int.le_floor.mpr
    push_cast
    exact ends.le
  omega
end PrimeRecordEuler

/-- The unconditional lower inequality in the registered conjecture. -/
theorem PrimeRecordEuler.unconditional_lower_bound : ∀ n : ℕ, 22<n → n+17≤OMA.S_oeis_a246779.a n :=
  PrimeRecordEuler.record_lower_bound PrimeRecordEuler.first_consecutive_record PrimeRecordEuler.unbounded

theorem OMA.solution : OMA.R_oeis_a246779_R1.H1 := PrimeRecordEuler.unbounded
