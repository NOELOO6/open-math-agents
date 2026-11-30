import OMAStatements.S_mo_259331
import Mathlib
namespace BirthDeath
open OMA.S_mo_259331 Finset
theorem barrier : type_of% @OMA.S_mo_259331.main := by
  intro n c hn hc hc1
  let a:=r n c;let D:=delta n c;let V:=potential n c
  have nr : (1:ℝ)≤n := by exact_mod_cast hn
  have np : 0<(n:ℝ) := by positivity
  have ap : 0<a := by dsimp [a,r];positivity
  have a1 : a<1 := by dsimp [a,r];apply (div_lt_one (by positivity)).2;linarith
  have ar : 2*a=c/n := by dsimp [a,r];field_simp <;> ring
  have Dp : 0<D := mul_pos (sub_pos.mpr a1) (pow_pos ap _)
  have D1 : D<1 := by
    have H : a^n≤1 := pow_le_one₀ ap.le a1.le
    change (1-a)*a^n<1
    nlinarith [mul_le_mul_of_nonneg_left H (sub_nonneg.mpr a1.le)]
  have weights (k:ℕ) (hk:k≤n) : 0≤up n c k ∧ 0≤down n c k ∧ 0≤1-up n c k-down n c k ∧ up n c k≤1 := by
    have frac : (k:ℝ)/n≤1 := (div_le_one np).2 (by exact_mod_cast hk)
    have z : 0≤(k:ℝ)/n := by positivity
    have u : 0≤(1-(k:ℝ)/n)*(1-c) := mul_nonneg (by linarith) (by linarith)
    have d : 0≤c*((k:ℝ)/n) := by positivity
    have stay : 0≤(1-c)*((k:ℝ)/n)+c*(1-(k:ℝ)/n) := by
      apply add_nonneg <;> apply mul_nonneg <;> linarith
    unfold up down;rw [mul_div_assoc]
    exact ⟨u,d,by linarith,by linarith⟩
  have drift (k : ℕ) (hk:k≤n) : kernel n c V k ≤ (1-D)*V k := by
    cases k with
    | zero => simp [kernel,V,potential]
    | succ j =>
      let u:=up n c (j+1);let d:=down n c (j+1)
      have W:=weights (j+1) hk
      have db : 2*a≤d := by
        rw [ar];dsimp [d,down];apply div_le_div_of_nonneg_right _ np.le
        push_cast;nlinarith [show 0≤c*(j:ℝ) by positivity]
      have loss : a ≤ d-a*u := by
        have au:=mul_le_mul_of_nonneg_left W.2.2.2 ap.le
        change a*u≤a*1 at au;linarith
      have uncap : V (min (j+1+1) n) ≤ V (j+1+1) := by
        dsimp [V,potential];apply sub_le_sub_left
        exact pow_le_pow_of_le_one ap.le a1.le (min_le_left _ _)
      have jj : j+1≤n := hk
      have powers : a^n ≤ a^(j+1) := pow_le_pow_of_le_one ap.le a1.le jj
      have discount : D ≤ (1-a)*a^j*(d-a*u) := by
        calc
          D ≤ (1-a)*a^(j+1) := mul_le_mul_of_nonneg_left powers (by linarith)
          _ = (1-a)*a^j*a := by rw [pow_succ];ring
          _ ≤ _ := mul_le_mul_of_nonneg_left loss (mul_nonneg (by linarith) (pow_nonneg ap.le _))
      have cap:=mul_le_mul_of_nonneg_left uncap W.1
      change u*V _≤u*V _ at cap
      have reduction : u*V (j+1+1)+d*V j+(1-u-d)*V (j+1) =
          V (j+1)-(1-a)*a^j*(d-a*u) := by dsimp [V,potential,a];rw [pow_succ (r n c) (j+1),pow_succ];ring
      have between : kernel n c V (j+1)≤V (j+1)-D := by
        simp only [kernel,Nat.succ_ne_zero,if_false,Nat.add_one_sub_one]
        change u*V _+d*V j+(1-u-d)*V (j+1) ≤ _
        linarith
      have val : V (j+1)≤1 := by dsimp [V,potential];exact sub_le_self _ (pow_nonneg ap.le _)
      nlinarith [mul_le_mul_of_nonneg_left val Dp.le]
  have tail (t k : ℕ) (hk:k≤n) : (1-a)*survival n c t k ≤ V k*(1-D)^t := by
    induction t generalizing k with
    | zero =>
      by_cases h:k=0
      · subst k;simp [survival,V,potential]
      · simp only [survival,if_neg h,mul_one,pow_zero]
        change 1-a≤1-a^k
        have H : a^k≤a^1 := pow_le_pow_of_le_one ap.le a1.le (by omega)
        simpa using sub_le_sub_left H 1
    | succ t ih =>
      by_cases h:k=0
      · subst k;simp [survival,kernel,V,potential]
      have W:=weights k hk
      have A:=mul_le_mul_of_nonneg_left (ih (min (k+1) n) (min_le_right _ _)) W.1
      have B:=mul_le_mul_of_nonneg_left (ih (k-1) (by omega)) W.2.1
      have C:=mul_le_mul_of_nonneg_left (ih k hk) W.2.2.1
      have E:=mul_le_mul_of_nonneg_right (drift k hk) (pow_nonneg (sub_nonneg.mpr D1.le) t)
      simp only [survival,kernel,if_neg h,pow_succ] at E ⊢
      linarith only [A,B,C,E]
  refine ⟨Dp,D1,drift,tail,?_⟩
  intro T k hk
  have add:=Finset.sum_le_sum (s:=Finset.range T) (fun i _=>tail i k hk)
  rw [←Finset.mul_sum,←Finset.mul_sum] at add
  have geom : D * (∑ t ∈ Finset.range T, (1-D)^t) = 1-(1-D)^T := by
    clear add
    induction T with
    | zero => simp
    | succ T ih => rw [Finset.sum_range_succ,pow_succ,mul_add,ih];ring
  have Vp:0≤V k := sub_nonneg.mpr (pow_le_one₀ ap.le a1.le)
  change D*(1-a)*(∑ t ∈ range T,survival n c t k)≤V k
  have H:=mul_le_mul_of_nonneg_left add Dp.le
  calc
    _ ≤ V k*(D*(∑ t ∈ range T,(1-D)^t)) := by linarith only [H]
    _ ≤ V k := by rw [geom];nlinarith [mul_nonneg Vp (pow_nonneg (sub_nonneg.mpr D1.le) T)]
end BirthDeath
theorem OMA.solution : type_of% @OMA.S_mo_259331.main := BirthDeath.barrier
