import OMAStatements.S_oeis_a399306

/-!
# A399306 · Lucas suffixes force a nonsquare binomial maximum

Geoffrey Caveney conjectured in 2026 that Lucas-odd numbers belong to
A094350. Balancing the upper arguments of the two binomial coefficients
reduces the maximum to one variable. An adjacent quotient determines
the maximizer. Its value cannot be square when a certain integer lies
strictly between consecutive squares. Bounding the conjugate Lucas
sum for each admissible suffix shows that both pass this test.
Source: https://oeis.org/A399306. Registry credit: Sudharsan Rajendiran.
-/

namespace Conjectures.LucasOdd

open Finset OMA.S_oeis_a399306

def middle (n r : ℕ) := ((n+r)/2).choose r*((n+r+1)/2).choose r

theorem smooth (a b r : ℕ) (hr : r ≤ a) (hab : a ≤ b) :
    a.choose r*(b+1).choose r ≤ (a+1).choose r*b.choose r := by
  have ha := Nat.choose_mul_succ_eq a r
  have hb := Nat.choose_mul_succ_eq b r
  have hpos : 0 < (a+1-r)*(b+1-r) := by apply Nat.mul_pos <;> omega
  apply Nat.le_of_mul_le_mul_right (c:=(a+1-r)*(b+1-r))
  · have h0 : (b+1)*(a+1-r) ≤ (a+1)*(b+1-r) := by
      have ta : a+1-r+r=a+1 := by omega
      have tb : b+1-r+r=b+1 := by omega
      nlinarith [congrArg (·*r) ta,congrArg (·*r) tb,congrArg (·*(b+1-r)) ta,
        congrArg (·*(a+1-r)) tb,Nat.mul_le_mul_right r (show a+1-r ≤ b+1-r by omega)]
    calc
      _ = a.choose r*(a+1-r)*((b+1).choose r*(b+1-r)) := by ring
      _ = (a.choose r*b.choose r)*((b+1)*(a+1-r)) := by rw [←hb]; ring
      _ ≤ (a.choose r*b.choose r)*((a+1)*(b+1-r)) := Nat.mul_le_mul_left _ h0
      _ = (a.choose r*(a+1))*(b.choose r*(b+1-r)) := by ring
      _ = _ := by rw [ha]; ring
  · exact hpos

private theorem smooth_total (a b r : ℕ) (hr : r ≤ a) (hab : a ≤ b) :
    a.choose r*b.choose r ≤ ((a+b)/2).choose r*((a+b+1)/2).choose r := by
  induction h : b-a using Nat.strong_induction_on generalizing a b with
  | h k ih =>
    by_cases small : b ≤ a+1
    · have ha : (a+b)/2=a := by omega
      have hb : (a+b+1)/2=b := by omega
      rw [ha,hb]
    · have hm:=smooth a (b-1) r hr (by omega)
      rw [show b-1+1=b by omega] at hm
      have H:=ih ((b-1)-(a+1)) (by omega) (a+1) (b-1) (by omega) (by omega) rfl
      rw [show a+1+(b-1)=a+b by omega] at H
      exact hm.trans H

theorem balanced_bound (n i j : ℕ) (hji : j ≤ i) (hin : i ≤ n) :
    i.choose j*(n-j).choose (n-i) ≤ middle n (i-j) := by
  let r:=i-j
  have h1 : i.choose j=i.choose r := Nat.choose_symm_of_eq_add (by dsimp [r]; omega)
  have h2 : (n-j).choose (n-i)=(n-j).choose r := Nat.choose_symm_of_eq_add (by dsimp [r]; omega)
  rw [h1,h2]
  have first (a b : ℕ) (hr : r ≤ a) (hab : a ≤ b) (hs : a+b=n+r) :
      a.choose r*b.choose r ≤ middle n r := by
    simpa [middle,hs] using smooth_total a b r hr hab
  by_cases h : i ≤ n-j
  · apply first _ _ (by dsimp [r]; omega) h; dsimp [r]; omega
  · rw [Nat.mul_comm]
    apply first _ _ (by dsimp [r]; omega) (by omega); dsimp [r]; omega

theorem middle_le_M (n r : ℕ) (hr : r ≤ n) : middle n r ≤ M n := by
  let i:=(n+r)/2
  let j:=i-r
  have hir : r ≤ i := by dsimp [i]; omega
  have hi : i ≤ n := by dsimp [i]; omega
  have hj : j ≤ i := by dsimp [j]; omega
  have he : n-j=(n+r+1)/2 := by dsimp [i,j]; omega
  have eq1 : i.choose j=i.choose r := Nat.choose_symm hir
  have eq2 : (n-j).choose (n-i)=(n-j).choose r := Nat.choose_symm_of_eq_add (by dsimp [j]; omega)
  have hm : (i,j)∈((range (n+1) ×ˢ range (n+1)).filter fun p : ℕ×ℕ => p.2 ≤ p.1) := by simp [*]; omega
  have hh := Finset.le_sup (f:=fun p : ℕ×ℕ => p.1.choose p.2*(n-p.2).choose (n-p.1)) hm
  change i.choose j*(n-j).choose (n-i) ≤ M n at hh
  rwa [eq1,eq2,he] at hh

private theorem ratio (n r : ℕ) :
    middle n (r+1)*(r+1)^2=middle n r*(((n+r+1)/2-r)*((n+r)/2+1)) := by
  let a:=(n+r)/2
  let b:=(n+r+1)/2
  have h1:=Nat.choose_succ_right_eq b r
  have h2:=(Nat.add_one_mul_choose_eq a r).symm
  unfold middle
  rw [show (n+(r+1))/2=b by dsimp [b]; omega,show (n+(r+1)+1)/2=a+1 by dsimp [a]; omega]
  change b.choose (r+1)*(a+1).choose (r+1)*(r+1)^2=a.choose r*b.choose r*((b-r)*(a+1))
  calc
    _ = (b.choose (r+1)*(r+1))*((a+1).choose (r+1)*(r+1)) := by ring
    _ = _ := by rw [h1,h2]; ring

private theorem ratio_bounds (n r : ℕ) (hr : r ≤ n) :
    (n+1)^2 ≤ 4*(((n+r+1)/2-r)*((n+r)/2+1))+(r+1)^2 ∧
    4*(((n+r+1)/2-r)*((n+r)/2+1))+r^2 ≤ (n+1)^2 := by
  let a:=(n+r)/2
  let b:=(n+r+1)/2
  let c:=b-r
  change (n+1)^2 ≤ 4*(c*(a+1))+(r+1)^2 ∧ 4*(c*(a+1))+r^2 ≤ (n+1)^2
  have hc : c+r=b := by dsimp [c,b]; omega
  have hsum : a+b=n+r := by dsimp [a,b]; omega
  have h : b=a ∨ b=a+1 := by dsimp [a,b]; omega
  rcases h with h|h
  · have hn : n=c+c+r := by omega
    have ha : a=c+r := by omega
    rw [hn,ha]; constructor <;> nlinarith
  · have hn : n+1=c+c+r := by omega
    have ha : a+1=c+r := by omega
    rw [hn,ha]; constructor <;> nlinarith

theorem peak {n d : ℕ} (hd : d ≤ n) (hl : 5*d^2 < (n+1)^2) (hu : (n+1)^2 < 5*d^2+8*d+4) :
    M n=middle n d := by
  have ups (r : ℕ) (hr : r < d) : middle n r ≤ middle n (r+1) := by
    have H:=(ratio_bounds n r (by omega)).1
    have hsq:=Nat.pow_le_pow_left (show r+1 ≤ d by omega) 2
    have rat:=ratio n r
    apply Nat.le_of_mul_le_mul_right (c:=(r+1)^2)
    · rw [rat]; apply Nat.mul_le_mul_left; omega
    · positivity
  have downs (r : ℕ) (hr : d ≤ r) (hrn : r ≤ n) : middle n (r+1) ≤ middle n r := by
    have H:=(ratio_bounds n r hrn).2
    have hsq:=Nat.pow_le_pow_left hr 2
    have hsq' : (d+1)^2 ≤ (r+1)^2 := Nat.pow_le_pow_left (show d+1 ≤ r+1 by omega) 2
    have hex : 5*d^2+8*d+4=d^2+4*(d+1)^2 := by ring
    rw [hex] at hu
    apply Nat.le_of_mul_le_mul_right (c:=(r+1)^2)
    · rw [ratio]; apply Nat.mul_le_mul_left; omega
    · positivity
  apply le_antisymm _ (middle_le_M n d hd)
  apply Finset.sup_le
  rintro ⟨i,j⟩ hp
  simp only [mem_filter,mem_product,mem_range] at hp
  apply (balanced_bound n i j hp.2 (by omega)).trans
  by_cases hle : i-j ≤ d
  · obtain ⟨k,hk⟩:=Nat.exists_eq_add_of_le hle
    have climb (k : ℕ) (hk : i-j+k ≤ d) : middle n (i-j) ≤ middle n (i-j+k) := by
      induction k with
      | zero => simp
      | succ k ih => exact (ih (by omega)).trans (ups _ (by omega))
    rw [hk]; apply climb; omega
  · obtain ⟨k,hk⟩:=Nat.exists_eq_add_of_le (show d ≤ i-j by omega)
    have descend (k : ℕ) (hk : d+k ≤ n) : middle n (d+k) ≤ middle n d := by
      induction k with
      | zero => simp
      | succ k ih => exact (downs (d+k) (Nat.le_add_right _ _) (by omega)).trans (ih (by omega))
    rw [hk]; apply descend; omega

open OMA.S_oeis_a399306

theorem nonsquare_test {n d : ℕ} (hd : d ≤ n) (hpar : (n+1)%2=d%2)
    (hl : 5*d^2 < (n+1)^2) (hu : (n+1)^2 < 5*d^2+8*d+4) : ¬IsSquare (M n) := by
  let a:=(n+d)/2
  let b:=a+1-d
  have ha : a+1+b=n+1 := by dsimp [a,b]; omega
  have hb : b+d=a+1 := by dsimp [a,b]; omega
  have hp : 0 < b := by dsimp [a,b]; omega
  have hbot : d ≤ a := by dsimp [a]; omega
  have hval : (a+1+b)^2=4*((a+1)*b)+d^2 := by
    rw [←hb]; ring
  rw [ha] at hval
  have hlow : d^2 < (a+1)*b := by omega
  have hupp : (a+1)*b < (d+1)^2 := by nlinarith
  rw [peak hd hl hu]
  rintro ⟨k,hk⟩
  have mid : middle n d=a.choose d*(a+1).choose d := by
    unfold middle
    rw [show (n+d+1)/2=a+1 by dsimp [a]; omega]
  rw [mid] at hk
  have hratio := Nat.choose_mul_succ_eq a d
  change a.choose d*(a+1)=(a+1).choose d*b at hratio
  have hc : 0 < (a+1).choose d := Nat.choose_pos (by omega)
  have hab : IsSquare (((a+1)*b:ℕ) : ℚ) := by
    refine ⟨((a+1:ℕ):ℚ)*k/((a+1).choose d:ℚ),?_⟩
    have hr : (a.choose d:ℚ)*((a+1:ℕ):ℚ)=((a+1).choose d:ℚ)*b := by exact_mod_cast hratio
    have he : (a.choose d:ℚ)*((a+1).choose d:ℚ)=(k:ℚ)*k := by exact_mod_cast hk
    have hn : ((a+1).choose d:ℚ)≠0 := by exact_mod_cast hc.ne'
    push_cast at *
    field_simp
    linear_combination ((a:ℚ)+1)*he - ((a+1).choose d:ℚ)*hr
  obtain ⟨j,hj⟩:=Rat.isSquare_natCast_iff.mp hab
  by_cases h : j ≤ d
  · have hsq:=Nat.pow_le_pow_left h 2; simp only [pow_two] at hsq hlow; omega
  · have hsq : (d+1)^2 ≤ j^2 := Nat.pow_le_pow_left (by omega) 2
    simp only [pow_two] at hsq hupp; omega

open Finset OMA.S_oeis_a399306
open scoped goldenRatio

private theorem stable {u : ℝ} (hu : -1 < u ∧ u < φ) : -1 < ψ*u ∧ ψ*u < φ := by
  have hl := mul_lt_mul_of_neg_left hu.2 Real.goldenConj_neg
  have hh := mul_lt_mul_of_neg_left hu.1 Real.goldenConj_neg
  constructor <;> nlinarith [Real.goldenRatio_mul_goldenConj, Real.goldenRatio_add_goldenConj]
private theorem stable_pow (d : ℕ) {u : ℝ} (hu : -1 < u ∧ u < φ) : -1 < ψ^d*u ∧ ψ^d*u < φ := by
  induction d with
  | zero => simpa using hu
  | succ d ih => simpa [pow_succ',mul_assoc] using stable ih

private theorem tail_bound (S : Finset ℕ) (k : ℕ) (hk : ∀ i∈S,k ≤ i) :
    ∃ u : ℝ, (-1 < u ∧ u < φ) ∧ (∑ i ∈ S,ψ^i)=ψ^k*u := by
  induction S using Finset.induction_on_min generalizing k with
  | empty => exact ⟨0,⟨by norm_num,Real.goldenRatio_pos⟩,by simp⟩
  | insert a S ha ih =>
    obtain ⟨v,hv,he⟩:=ih (a+1) (fun i hi => ha i hi)
    have hka := hk a (by simp)
    obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le hka
    have hl:=mul_lt_mul_of_neg_left hv.2 Real.goldenConj_neg
    have hh:=mul_lt_mul_of_neg_left hv.1 Real.goldenConj_neg
    have hb : -1 < 1+ψ*v ∧ 1+ψ*v < φ := by
      constructor <;> nlinarith [Real.goldenRatio_mul_goldenConj,Real.goldenRatio_add_goldenConj]
    refine ⟨ψ^d*(1+ψ*v),stable_pow d hb,?_⟩
    rw [Finset.sum_insert (fun h => (lt_irrefl _ (ha _ h))),he,pow_succ,pow_add]; ring

private theorem lucas_trace (i : ℕ) :
    (lucas i : ℝ)=Real.sqrt 5*Nat.fib i+2*ψ^i := by
  induction i using Nat.twoStepInduction with
  | zero => simp [lucas]
  | one => simp [lucas,Real.goldenConj]; ring
  | more i hi hj =>
    rw [lucas,Nat.fib_add_two,pow_add ψ i 2,Real.goldenConj_sq]
    push_cast; rw [hi,hj,pow_succ]; ring

private theorem lucas_par (i : ℕ) : lucas i%2=Nat.fib i%2 := by
  induction i using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more i h1 h2 =>
    rw [lucas,Nat.fib_add_two,Nat.add_mod,Nat.add_mod (Nat.fib i),h1,h2,Nat.add_comm (Nat.fib (i+1)%2)]

private theorem sum_par (S : Finset ℕ) : (∑ i ∈ S,lucas i)%2=(∑ i ∈ S,Nat.fib i)%2 := by
  induction S using Finset.induction with
  | empty => simp
  | insert x S h ih =>
    rw [sum_insert h,sum_insert h,Nat.add_mod,Nat.add_mod (Nat.fib x),lucas_par,ih]

private theorem numeric : (2.236:ℝ) < Real.sqrt 5 ∧ Real.sqrt 5 < 2.237 := by
  constructor
  · apply Real.lt_sqrt_of_sq_lt; norm_num
  · apply (Real.sqrt_lt (by norm_num) (by norm_num)).2; norm_num

private theorem certify (n d : ℕ) (H : 0 < (n:ℝ)+1-Real.sqrt 5*d ∧ (n:ℝ)+1-Real.sqrt 5*d < 7/4) :
    5*d^2 < (n+1)^2 ∧ (n+1)^2 < 5*d^2+8*d+4 := by
  have hs:=Real.sq_sqrt (by norm_num : 0 ≤ (5:ℝ))
  have hpos : 0 ≤ Real.sqrt 5*(d:ℝ) := by positivity
  have ha : (Real.sqrt 5*(d:ℝ))^2 < ((n:ℝ)+1)^2 := by
    apply sq_lt_sq' <;> linarith
  have hb : ((n:ℝ)+1)^2 < (Real.sqrt 5*(d:ℝ)+7/4)^2 := by
    apply sq_lt_sq' <;> linarith
  have hc:=mul_le_mul_of_nonneg_right (le_of_lt numeric.2) (Nat.cast_nonneg d : 0 ≤ (d:ℝ))
  have hh : (Real.sqrt 5*(d:ℝ))^2=5*(d:ℝ)^2 := by rw [mul_pow,hs]
  constructor
  · exact_mod_cast (hh ▸ ha)
  · have hsq : (Real.sqrt 5*(d:ℝ)+7/4)^2 = 5*(d:ℝ)^2+7/2*(Real.sqrt 5*d)+49/16 := by
      calc
        _ = (Real.sqrt 5*(d:ℝ))^2+7/2*(Real.sqrt 5*d)+49/16 := by ring
        _ = _ := by rw [hh]
    rw [hsq] at hb
    exact_mod_cast (show ((n:ℝ)+1)^2 < 5*(d:ℝ)^2+8*d+4 by linarith [show (0:ℝ) ≤ d from Nat.cast_nonneg d])

theorem suffix_test {n : ℕ} (H : InA399306 n) :
    ∃ d : ℕ, d ≤ n ∧ (n+1)%2=d%2 ∧ 5*d^2 < (n+1)^2 ∧ (n+1)^2 < 5*d^2+8*d+4 := by
  obtain ⟨S,⟨hs,hn,h02⟩,hf⟩:=H
  let t := ∑ i ∈ S,Nat.fib i
  have ht : n%2=t%2 := by simpa [t,hs] using sum_par S
  have htrace : (n:ℝ)=Real.sqrt 5*(t:ℝ)+2*∑ i ∈ S,ψ^i := by
    rw [←hs]; dsimp [t]; push_cast; simp_rw [lucas_trace]
    rw [sum_add_distrib,←mul_sum,←mul_sum]
  have hψ := Real.goldenConj_sq
  have hφ := Real.goldenRatio_add_goldenConj
  have hprod := Real.goldenRatio_mul_goldenConj
  have hroot := Real.goldenRatio_sub_goldenConj
  have ht3 : ψ^3=2*ψ+1 := by calc
    _ = ψ^2*ψ := by ring
    _ = _ := by rw [hψ]; nlinarith [hψ]
  have ht5 : ψ^5=5*ψ+3 := by calc
    _ = ψ^3*ψ^2 := by ring
    _ = _ := by rw [ht3,hψ]; nlinarith [hψ]
  have neg3 : ψ^3 < 0 := by rw [ht3]; linarith [numeric.1]
  have neg5 : ψ^5 < 0 := by rw [ht5]; linarith [numeric.1]
  rcases hf with h0|⟨h3,h2,h1,h0⟩
  · let V:=S.erase 0
    obtain ⟨u,hu,he⟩:=tail_bound V 3 (by
      intro i hi
      obtain ⟨hne,hi⟩:=mem_erase.mp hi
      have h1:=hn 0 h0
      by_contra! h
      have : i=0 ∨ i=1 ∨ i=2 := by omega
      rcases this with rfl|rfl|rfl
      · contradiction
      · exact h1 hi
      · exact h02 ⟨h0,hi⟩)
    have hz := Finset.add_sum_erase S (fun i => ψ^i) h0
    change ψ^0+(∑ i ∈ V, ψ^i)=_ at hz
    rw [←hz,he,pow_zero] at htrace
    have low:=mul_lt_mul_of_neg_left hu.2 neg3
    have high:=mul_lt_mul_of_neg_left hu.1 neg3
    have eh : 0 < (n:ℝ)+1-Real.sqrt 5*((t+1:ℕ):ℝ) ∧ (n:ℝ)+1-Real.sqrt 5*((t+1:ℕ):ℝ) < 7/4 := by
      push_cast
      have pe : ψ^3*φ= -(ψ+1) := by rw [ht3]; nlinarith [hprod,hφ]
      rw [pe] at low
      have high' : ψ^3*u < -(2*ψ+1) := calc
        _ < ψ^3*(-1) := high
        _ = _ := by rw [ht3]; ring
      constructor <;> linarith [numeric.1,numeric.2]
    refine ⟨t+1,?_,by omega,certify _ _ eh⟩
    by_contra! hh
    have hnt : (n:ℝ)+1 ≤ t+1 := by exact_mod_cast (show n+1 ≤ t+1 by omega)
    have hmul:=mul_le_mul_of_nonneg_right (le_of_lt (show (1:ℝ) < Real.sqrt 5 by linarith [numeric.1])) (show (0:ℝ) ≤ t+1 by positivity)
    push_cast at eh; linarith [eh.1]
  · let V:=(S.erase 1).erase 3
    obtain ⟨u,hu,he⟩:=tail_bound V 5 (by
      intro i hi
      obtain ⟨h3',hi⟩:=mem_erase.mp hi
      obtain ⟨h1',hi⟩:=mem_erase.mp hi
      have h4:=hn 3 h3
      by_contra! h
      have : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
      rcases this with rfl|rfl|rfl|rfl|rfl <;> contradiction)
    have h3' : 3∈S.erase 1 := mem_erase.mpr ⟨by decide,h3⟩
    have hz1:=Finset.add_sum_erase S (fun i => ψ^i) h1
    have hz3:=Finset.add_sum_erase (S.erase 1) (fun i => ψ^i) h3'
    change ψ^3+(∑ i ∈ V,ψ^i)=_ at hz3
    rw [←hz1,←hz3,he,pow_one] at htrace
    have low:=mul_lt_mul_of_neg_left hu.2 neg5
    have high:=mul_lt_mul_of_neg_left hu.1 neg5
    have hpos : 1 ≤ t := by
      have hv:=Finset.single_le_sum (f:=Nat.fib) (fun i _ => Nat.zero_le _) h1
      simpa [t] using hv
    have tm : ((t-1:ℕ):ℝ)=(t:ℝ)-1 := by rw [Nat.cast_sub hpos]; norm_num
    have eh : 0 < (n:ℝ)+1-Real.sqrt 5*((t-1:ℕ):ℝ) ∧ (n:ℝ)+1-Real.sqrt 5*((t-1:ℕ):ℝ) < 7/4 := by
      rw [tm]
      have pe : ψ^5*φ= -(3*ψ+2) := by rw [ht5]; nlinarith [hprod,hφ]
      rw [pe] at low
      have high' : ψ^5*u < -(5*ψ+3) := calc
        _ < ψ^5*(-1) := high
        _ = _ := by rw [ht5]; ring
      rw [ht3] at htrace
      constructor <;> linarith [numeric.1,numeric.2]
    refine ⟨t-1,?_,by omega,certify _ _ eh⟩
    by_contra! hh
    have hd : (n:ℝ)+1 ≤ ((t-1:ℕ):ℝ) := by exact_mod_cast (show n+1 ≤ t-1 by omega)
    have hmul:=mul_le_mul_of_nonneg_right (le_of_lt (show (1:ℝ) < Real.sqrt 5 by linarith [numeric.1])) (Nat.cast_nonneg (t-1) : (0:ℝ) ≤ (t-1:ℕ))
    linarith [eh.1]

open OMA.S_oeis_a399306

theorem caveney {n : ℕ} (h : InA399306 n) : ¬IsSquare (M n) := by
  obtain ⟨d,hd,hp,hl,hu⟩:=suffix_test h
  exact nonsquare_test hd hp hl hu

end Conjectures.LucasOdd

theorem OMA.solution : type_of% @OMA.S_oeis_a399306.main := fun _ h => Conjectures.LucasOdd.caveney h
