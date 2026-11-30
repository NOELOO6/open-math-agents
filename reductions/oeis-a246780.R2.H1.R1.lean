import OMAReductions.R_oeis_a246780_R2

/-! The full analytic bound on each prime-root increment is proved here. The only inputs are Dusart’s explicit prime estimates on the tail and the previously certified finite range. -/


namespace PrimeRecordAnalysis
open Real

lemma exp_increment {x y : ℝ} (h : x≤y) (hy : exp y≤2) : exp y-exp x ≤ 2*(y-x) := by
  have t := mul_le_mul_of_nonneg_left (add_one_le_exp (x-y)) (exp_pos y).le
  rw [← exp_add,show y+(x-y)=x by ring] at t
  have t2 := mul_le_mul_of_nonneg_right hy (sub_nonneg.mpr h)
  nlinarith

lemma analytic_step (n p q : ℝ) (hn : 0<n) (hp : 4096≤p) (hord : p≤q)
    (hc : p≤n*log p) (hg : q-p≤p/(25*log p^2)) :
    q^(1+1/(n+1))-q < p^(1+1/n)-p+1 := by
  have hp0 : 0<p := by linarith
  have hq0 : 0<q := hp0.trans_le hord
  have hL : 1≤log p := (le_log_iff_exp_le hp0).mpr (by linarith only [exp_one_lt_three,hp])
  have hgap : (q-p)*(25*log p^2)≤p := (le_div_iff₀ (by positivity)).mp hg
  have hq2 : q≤2*p := by
    have L2 : 1≤25*log p^2 := by nlinarith only [hL,sq_nonneg (log p-1)]
    nlinarith only [hgap,mul_le_mul_of_nonneg_left L2 (sub_nonneg.mpr hord)]
  have lq : log q ≤ 2*log p := by
    have t := log_le_log hq0 hq2
    rw [log_mul (by norm_num) hp0.ne'] at t
    exact t.trans (by linarith only [hL,Real.log_two_lt_d9])
  let z := p^(1/4 : ℝ)
  have hz0 : 0≤z := rpow_nonneg hp0.le _
  have hz4 : z^4=p := by
    dsimp [z]
    rw [← rpow_natCast, ← rpow_mul hp0.le]
    norm_num
  have hz8 : 8≤z := by
    by_contra! h
    have hh := pow_lt_pow_left₀ h hz0 (by decide : (4:ℕ)≠0)
    norm_num at hh
    linarith
  have lz : log p≤4*z := by
    have t := log_le_rpow_div hp0.le (by norm_num : (0:ℝ)<1/4)
    dsimp only [z]; linarith
  have hsq : 4*log p^2 ≤ p := by
    have hh := sq_le_sq' (show -(4*z)≤log p by linarith) lz
    have h64 : 64≤z^2 := by nlinarith only [hz8,sq_nonneg (z-8)]
    nlinarith only [hh,mul_le_mul_of_nonneg_right h64 (sq_nonneg z),hz4]
  have hsmall : log q / n ≤ 1/2 := by
    apply (div_le_iff₀ hn).mpr
    have hpL : (4*log p)*log p ≤ n*log p := by nlinarith only [hsq,hc]
    have := (mul_le_mul_iff_left₀ (show 0<log p by linarith)).mp hpL
    linarith
  have hy2 : exp (log q/n) ≤ 2 := by
    rw [← Real.le_log_iff_exp_le (by norm_num : (0:ℝ)<2)]
    linarith only [hsmall,Real.log_two_gt_d9]
  have hpos : 0≤log q := log_nonneg (by linarith)
  have h1 := exp_increment (show 0≤log q/n by positivity) hy2
  rw [exp_zero] at h1
  have h2 := exp_increment (div_le_div_of_nonneg_right (log_le_log hp0 hord) hn.le) hy2
  have h3 : p*(log q-log p)≤q-p := by
    have t := log_le_sub_one_of_pos (div_pos hq0 hp0)
    rw [log_div hq0.ne' hp0.ne'] at t
    have := (le_div_iff₀ hp0).mp (show log q-log p+1≤q/p by linarith)
    nlinarith
  have h4 : (q-p)*(exp (log q/n)-1)≤(q-p)*(2*log q/n) := by
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hord)
    calc
      _ ≤ 2*(log q/n-0) := h1
      _ = _ := by ring
  have h5 : p*(exp (log q/n)-exp (log p/n))≤2*(q-p)/n := by
    have th := mul_le_mul_of_nonneg_left h2 hp0.le
    calc
      _ ≤ p*(2*(log q/n-log p/n)) := th
      _ = 2*(p*(log q-log p))/n := by ring
      _ ≤ _ := by gcongr
  have hm : q*(exp (log q/n)-1)-p*(exp (log p/n)-1) ≤ (q-p)*(6*log p)/n := by
    calc
      _ ≤ (q-p)*(2*log q/n)+2*(q-p)/n := by nlinarith only [h4,h5]
      _ = (q-p)*(2*log q+2)/n := by ring
      _ ≤ _ := by gcongr <;> linarith
  have hb : (q-p)*(6*log p)/n < 1 := by
    apply (div_lt_iff₀ hn).mpr
    have scaled : ((q-p)*(6*log p))*log p ≤ (6/25*n)*log p := by nlinarith only [hgap,hc]
    have := (mul_le_mul_iff_left₀ (show 0<log p by linarith)).mp scaled
    linarith
  have comp : exp (log q/(n+1))≤exp (log q/n) := by
    apply Real.exp_le_exp.mpr
    exact div_le_div_of_nonneg_left hpos hn (by linarith)
  rw [rpow_add hq0,rpow_one,rpow_def_of_pos hq0,rpow_add hp0,rpow_one,rpow_def_of_pos hp0]
  simp only [← div_eq_mul_one_div]
  nlinarith only [hm,hb,mul_le_mul_of_nonneg_left comp hq0.le]

end PrimeRecordAnalysis

namespace OMA.R_oeis_a246780_R2_H1_R1
open OMA.S_oeis_a246780

def H1 : Prop := ∀ n : ℕ, 31 ≤ n → n < 33609 → b (n+1) ≤ b n+1

def H2 : Prop := ∀ n : ℕ, 33609 ≤ n →
  let p : ℝ := Nat.nth Nat.Prime (n-1)
  let q : ℝ := Nat.nth Nat.Prime n
  4096 ≤ p ∧ p ≤ (n:ℝ)*Real.log p ∧ q-p ≤ p/(25*Real.log p^2)

theorem main : H1 → H2 → OMA.R_oeis_a246780_R2.H1 := by
  intro finite dusart n hn
  by_cases hcut : n<33609
  · exact finite _ hn hcut
  let P := Nat.nth Nat.Prime (n-1)
  let Q := Nat.nth Nat.Prime n
  have h := dusart n (by omega)
  change 4096 ≤ (P:ℝ) ∧ (P:ℝ) ≤ (n:ℝ)*Real.log P ∧ (Q:ℝ)-(P:ℝ) ≤ (P:ℝ)/(25*Real.log P^2) at h
  have ord : P≤Q := Nat.nth_monotone Nat.infinite_setOfPred_prime (Nat.sub_le _ _)
  have step := PrimeRecordAnalysis.analytic_step (n:ℝ) P Q (Nat.cast_pos.mpr (by omega)) h.1 (by exact_mod_cast ord) h.2.1 h.2.2
  let hi := (Q:ℝ)^(1+1/((n:ℝ)+1))
  let lo := (P:ℝ)^(1+1/(n:ℝ))
  change hi-(Q:ℝ)<lo-(P:ℝ)+1 at step
  have hi0 : 0≤hi := Real.rpow_nonneg (Nat.cast_nonneg Q) _
  have bound : (⌊hi⌋₊:ℝ)+(P:ℝ)<(⌊lo⌋₊:ℝ)+(Q:ℝ)+2 := by
    linarith only [step,Nat.floor_le hi0,Nat.lt_floor_add_one lo]
  have bnd : ⌊hi⌋₊+P < ⌊lo⌋₊+Q+2 := by exact_mod_cast bound
  unfold b
  rw [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
  change ⌊hi⌋₊-Q≤⌊lo⌋₊-P+1
  omega

end OMA.R_oeis_a246780_R2_H1_R1
