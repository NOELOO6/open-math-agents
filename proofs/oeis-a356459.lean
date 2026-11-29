import OMAStatements.S_oeis_a356459
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic
import Mathlib.NumberTheory.Divisors
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

/-! # Limits of normalized integer quotients and factorial tails -/

namespace Conjectures.FactorialAverages
open Filter Topology Finset

noncomputable def flRatio (n k : ℕ) : ℝ := ((n/k:ℕ):ℝ)/n

theorem flRatio_le {n k : ℕ} (hk : 0 < k) : flRatio n k ≤ 1/k := by
  rcases eq_or_ne n 0 with rfl|hn
  · simp [flRatio]
  · have nr : (0:ℝ)<n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have kr : (0:ℝ)<k := by exact_mod_cast hk
    rw [flRatio,div_le_div_iff₀ nr kr,one_mul]
    exact_mod_cast Nat.div_mul_le_self n k

theorem flRatio_limit (k : ℕ) (hk : 0 < k) :
    Tendsto (fun n => flRatio n k) atTop (𝓝 (1/k)) := by
  have inv : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g:=fun n : ℕ => 1/(k:ℝ)-(n:ℝ)⁻¹)
      (h:=fun _ => 1/(k:ℝ)) (by simpa using tendsto_const_nhds.sub inv) tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have nr : (0:ℝ)<n := by exact_mod_cast hn
    have kr : (0:ℝ)<k := by exact_mod_cast hk
    have rem := Nat.mod_lt n hk
    have recur := Nat.mod_add_div n k
    have bound : n ≤ (n/k)*k+k := by nlinarith
    have realBound : (n:ℝ) ≤ ((n/k:ℕ):ℝ)*k+k := by exact_mod_cast bound
    unfold flRatio
    field_simp
    nlinarith
  · exact Eventually.of_forall (fun _ => flRatio_le hk)

theorem div_atTop (k : ℕ) (hk : 0 < k) : Tendsto (fun n : ℕ => n/k) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop (b*k)] with n hn
  exact (Nat.le_div_iff_mul_le hk).mpr hn

theorem inv_factorial_sum : Summable (fun j : ℕ => ((j+1).factorial:ℝ)⁻¹) := by
  have all : Summable (fun j : ℕ => (j.factorial:ℝ)⁻¹) := by simpa using Real.summable_pow_div_factorial 1
  exact (summable_nat_add_iff 1).mpr all

theorem tail_factorial {r j : ℕ} (hr : 0 < r) :
    ((r+j).factorial:ℝ)⁻¹ ≤ (r.factorial:ℝ)⁻¹*(1/2:ℝ)^j := by
  have bound : r.factorial*2^j ≤ (r+j).factorial := by
    induction j with
    | zero => simp
    | succ j ih =>
      change r.factorial*2^(j+1) ≤ ((r+j)+1).factorial
      rw [Nat.factorial_succ,pow_succ]
      calc
        _ = 2*(r.factorial*2^j) := by ring
        _ ≤ (r+j+1)*(r+j).factorial := Nat.mul_le_mul (by omega) ih
  have h : (r.factorial:ℝ)*2^j ≤ ((r+j).factorial:ℝ) := by exact_mod_cast bound
  calc
    _ ≤ ((r.factorial:ℝ)*2^j)⁻¹ := inv_anti₀ (by positivity) h
    _ = _ := by simp only [mul_inv_rev,one_div,inv_pow];rw [mul_comm]

end Conjectures.FactorialAverages

/-! # Reindexing the divisors in A356459 -/

namespace Conjectures.FactorialAverages
open Finset Filter Topology

abbrev weightedSum := OMA.S_oeis_a356459.a

theorem hyperbola {R : Type*} [AddCommMonoid R] (n : ℕ) (F : ℕ → ℕ → R) :
    (∑ m∈Icc 1 n,∑ d∈m.divisors,F (m/d) d)=∑ j∈Icc 1 n,∑ d∈Icc 1 (n/j),F j d := by
  rw [sum_sigma' (Icc 1 n) Nat.divisors, sum_sigma' (Icc 1 n) (fun j => Icc 1 (n/j))]
  refine sum_bij' (fun p _ => ⟨p.1/p.2,p.2⟩) (fun p _ => ⟨p.1*p.2,p.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨m,d⟩ h
    simp only [mem_sigma,mem_Icc,Nat.mem_divisors] at h ⊢
    obtain ⟨⟨hm,hmn⟩,dv,_⟩:=h
    have dp:=Nat.pos_of_dvd_of_pos dv hm
    have qpos:=Nat.div_pos (Nat.le_of_dvd hm dv) dp
    exact ⟨⟨qpos,(Nat.div_le_self ..).trans hmn⟩,dp,
      (Nat.le_div_iff_mul_le qpos).mpr (by rw [Nat.mul_div_cancel' dv];exact hmn)⟩
  · rintro ⟨j,d⟩ h
    simp only [mem_sigma,mem_Icc,Nat.mem_divisors] at h ⊢
    obtain ⟨⟨hj,_⟩,hd,hdl⟩:=h
    have hp : 0 < j*d := Nat.mul_pos hj hd
    exact ⟨⟨hp,by rw [mul_comm];exact (Nat.le_div_iff_mul_le hj).mp hdl⟩,dvd_mul_left _ _,hp.ne'⟩
  · rintro ⟨m,d⟩ h
    have dv:=(Nat.mem_divisors.mp (mem_sigma.mp h).2).1
    dsimp only
    rw [Nat.div_mul_cancel dv]
  · rintro ⟨j,d⟩ h
    have dp:=(mem_Icc.mp (mem_sigma.mp h).2).1
    dsimp only
    rw [Nat.mul_div_cancel _ dp]
  · intro p _;rfl

theorem weighted_expand (n : ℕ) : (weightedSum n:ℝ)=(n.factorial:ℝ)*
    ∑ j∈Icc 1 n, ∑ d∈Icc 1 (n/j), (d:ℝ)/(j.factorial:ℝ) := by
  rw [← hyperbola]
  simp only [weightedSum,OMA.S_oeis_a356459.a,Nat.cast_sum,Nat.cast_mul,mul_sum]
  refine sum_congr rfl (fun k hk => sum_congr rfl (fun d hd => ?_))
  have hle : k/d ≤ n := (Nat.div_le_self ..).trans (mem_Icc.mp hk).2
  rw [Nat.cast_div (Nat.factorial_dvd_factorial hle) (by positivity)]
  ring

theorem triangular_Icc (b : ℕ) : (∑ d∈Icc 1 b,(d:ℝ))=(b:ℝ)*(b+1)/2 := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [sum_Icc_succ_top (by omega),ih]
    push_cast
    ring

noncomputable def weightedTerm (n i : ℕ) : ℝ :=
  flRatio n (i+1)*(flRatio n (i+1)+(n:ℝ)⁻¹)/(2*((i+1).factorial:ℝ))

noncomputable def weightedLimit (i : ℕ) : ℝ :=
  1/(2*(i+1:ℝ)^2*((i+1).factorial:ℝ))

theorem weighted_term_limit (i : ℕ) :
    Tendsto (fun n => weightedTerm n i) atTop (𝓝 (weightedLimit i)) := by
  have term:=flRatio_limit (i+1) (by omega)
  have inv : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have res:=(term.mul (term.add inv)).div_const (2*((i+1).factorial:ℝ))
  unfold weightedTerm weightedLimit
  convert res using 2 <;> push_cast <;> field_simp <;> ring

end Conjectures.FactorialAverages

/-! # The precise limiting series for A356459 -/

namespace Conjectures.FactorialAverages
open Finset Filter Topology

theorem sum_one_through {R : Type*} [AddCommMonoid R] (f : ℕ → R) (n : ℕ) :
    ∑ k∈Icc 1 n,f k=∑ j∈range n,f (j+1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_Icc_succ_top (by omega),sum_range_succ,ih]

theorem weighted_tsum (n : ℕ) : (weightedSum n:ℝ)/((n.factorial:ℝ)*(n:ℝ)^2)=∑' i,weightedTerm n i := by
  rw [tsum_eq_sum (s:=range n) (fun i hi => by
    have h : n < i+1 := by simp only [mem_range,not_lt] at hi;omega
    simp [weightedTerm,flRatio,Nat.div_eq_of_lt h])]
  rw [weighted_expand,sum_one_through]
  simp_rw [← sum_div,triangular_Icc]
  rw [mul_div_assoc,← mul_div_assoc,div_mul_eq_div_div]
  rw [mul_div_cancel_left₀ _ (by positivity : (n.factorial:ℝ)≠0),sum_div]
  apply sum_congr rfl
  intro i _
  unfold weightedTerm flRatio
  rcases eq_or_ne n 0 with rfl|nz
  · simp
  · have pos : (n:ℝ)≠0 := by exact_mod_cast nz
    field_simp <;> ring

theorem term_bound (n i : ℕ) (hn : 0 < n) : ‖weightedTerm n i‖ ≤ ((i+1).factorial:ℝ)⁻¹ := by
  have pos : 0 ≤ flRatio n (i+1) := by unfold flRatio;positivity
  have nr : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have top : flRatio n (i+1) ≤ 1 := (flRatio_le (by omega)).trans (by
    rw [div_le_one (by positivity)];exact_mod_cast Nat.succ_pos i)
  have inv : (n:ℝ)⁻¹ ≤ 1 := (inv_le_one₀ (by positivity)).mpr nr
  have num : flRatio n (i+1)*(flRatio n (i+1)+(n:ℝ)⁻¹) ≤ 1*(1+1) :=
    mul_le_mul top (add_le_add top inv) (by positivity) zero_le_one
  unfold weightedTerm
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
  have fac : ((i+1).factorial:ℝ)≠0 := by positivity
  rw [show ((i+1).factorial:ℝ)⁻¹*(2*((i+1).factorial:ℝ))=2 by field_simp]
  linarith

theorem weighted_asymptotic :
    Tendsto (fun n : ℕ => (weightedSum n:ℝ)/((n.factorial:ℝ)*(n:ℝ)^2))
      atTop (𝓝 (∑' i,weightedLimit i)) := by
  simp_rw [weighted_tsum]
  apply tendsto_tsum_of_dominated_convergence inv_factorial_sum weighted_term_limit
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact fun i => term_bound n i hn

theorem weighted_nonneg (i : ℕ) : 0 ≤ weightedLimit i := by unfold weightedLimit;positivity

theorem weight_le_fact (i : ℕ) : weightedLimit i ≤ ((i+1).factorial:ℝ)⁻¹ := by
  unfold weightedLimit
  rw [one_div]
  apply inv_anti₀ (by positivity)
  have a : (1:ℝ) ≤ 2*(i+1:ℝ)^2 := by nlinarith [sq_nonneg (i:ℝ),Nat.cast_nonneg (α:=ℝ) i]
  simpa using mul_le_mul_of_nonneg_right a (by positivity : 0 ≤ ((i+1).factorial:ℝ))

theorem weighted_summable : Summable weightedLimit :=
  Summable.of_nonneg_of_le weighted_nonneg weight_le_fact inv_factorial_sum

theorem tail_geometric (f : ℕ → ℝ) (hpos : ∀ i,0 ≤ f i)
    (hle : ∀ i,f i ≤ ((i+1).factorial:ℝ)⁻¹) (r : ℕ) :
    ∑' j,f (j+r) ≤ 2*((r+1).factorial:ℝ)⁻¹ := by
  have geom : Summable (fun j : ℕ => ((r+1).factorial:ℝ)⁻¹*(1/2:ℝ)^j) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have dom (j : ℕ) : f (j+r) ≤ ((r+1).factorial:ℝ)⁻¹*(1/2:ℝ)^j := by
    apply (hle _).trans
    rw [show j+r+1=r+1+j by omega]
    exact tail_factorial (by omega)
  have sf:=Summable.of_nonneg_of_le (fun j => hpos (j+r)) dom geom
  apply (sf.tsum_le_tsum dom geom).trans_eq
  rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  ring

end Conjectures.FactorialAverages

/-! # A356459. The factorial divisor-sum constant -/

namespace Conjectures.FactorialAverages
open Filter Topology Finset

theorem weighted_interval : (0.5732:ℝ) ≤ ∑' i,weightedLimit i ∧
    (∑' i,weightedLimit i) < (0.5733:ℝ) := by
  have lo := weighted_summable.sum_le_tsum (range 8) (fun i _ => weighted_nonneg i)
  have rest := tail_geometric weightedLimit weighted_nonneg weight_le_fact 8
  have eq := weighted_summable.sum_add_tsum_nat_add 8
  have a : (0.5732:ℝ) ≤ ∑ i∈range 8,weightedLimit i := by
    norm_num [sum_range_succ,weightedLimit,Nat.factorial]
  have b : (∑ i∈range 8,weightedLimit i)+2*((8+1).factorial:ℝ)⁻¹ < (0.5733:ℝ) := by
    norm_num [sum_range_succ,weightedLimit,Nat.factorial]
  exact ⟨a.trans lo,by linarith⟩

theorem weighted_prediction : ∃ c : ℝ, 0.5732 ≤ c ∧ c < 0.5733 ∧
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (weightedSum n : ℝ))
      (fun n : ℕ => c * (n.factorial : ℝ) * (n : ℝ) ^ 2) := by
  let c:=∑' i,weightedLimit i
  obtain ⟨a,b⟩:=weighted_interval
  refine ⟨c,a,b,Asymptotics.isEquivalent_of_tendsto_one ?_⟩
  have pos : c≠0 := by dsimp [c];linarith
  have lim := weighted_asymptotic.div_const c
  have eq : (fun n : ℕ => (weightedSum n:ℝ)) / (fun n : ℕ => c*(n.factorial:ℝ)*(n:ℝ)^2) =
      fun n : ℕ => (weightedSum n:ℝ)/((n.factorial:ℝ)*(n:ℝ)^2)/c := by
    funext n
    simp only [Pi.div_apply,div_div]
    ring_nf
  rw [eq]
  simpa only [show (∑' i,weightedLimit i)=c by rfl,div_self pos] using lim

end Conjectures.FactorialAverages

theorem OMA.solution : type_of% @OMA.S_oeis_a356459.main := Conjectures.FactorialAverages.weighted_prediction
