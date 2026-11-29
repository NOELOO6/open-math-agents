import OMAStatements.S_oeis_a011965
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic
import Mathlib.Combinatorics.Enumerative.Bell
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.RingTheory.PowerSeries.Derivative

/-! # Kurkov's binary recurrence

Write a positive integer as 2ᵃ(2k+1). The original A025480 at the
preceding integer is k. Removing or moving the least binary one leads
to the two prefVal identities used in the enumeration.
-/

namespace Conjectures.Kurkov
open Finset

def low (n : ℕ) := 2^(padicValNat 2 n)
def tail (n : ℕ) := n/(2*low n)
def ruler (n : ℕ) := tail (n+1)

def b (m : ℕ) : ℕ :=
  if m≤1 then 1 else
    let n := m/2
    if m%2=1 then b n+b (tail n)
    else b (n-low n)+b (m-low n)+b (tail n)
termination_by m
decreasing_by
  all_goals have hlo : 0<low (m/2) := by unfold low; positivity
  all_goals have ht : tail (m/2)≤m/2 := Nat.div_le_self _ _
  all_goals omega

def node (a k : ℕ) := 2^a*(2*k+1)
theorem node_pos (a k : ℕ) : 0<node a k := by unfold node; positivity
theorem low_node (a k : ℕ) : low (node a k)=2^a := by
  unfold low node
  rw [padicValNat.mul (by positivity) (by positivity),padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd (show ¬2∣2*k+1 by omega),add_zero]
theorem tail_node (a k : ℕ) : tail (node a k)=k := by
  rw [tail,low_node,node,mul_comm 2 (2^a),Nat.mul_div_mul_left _ _ (by positivity : 0<2^a)]
  omega
theorem ruler_even (n : ℕ) : ruler (2*n)=n := by
  simpa [ruler,node] using tail_node 0 n
theorem ruler_odd (n : ℕ) : ruler (2*n+1)=ruler n := by
  have h : low (2*(n+1))=2*low (n+1) := by
    simp only [low,padicValNat.mul (by decide : (2:ℕ)≠0) (by omega : n+1≠0),padicValNat_self,
      pow_add,pow_one]
  rw [ruler,ruler,show 2*n+1+1=2*(n+1) by omega,tail,tail,h,Nat.mul_div_mul_left _ _ (by decide : 0<2)]

theorem b_zero : b 0=1 := by rw [b,if_pos (by decide)]
theorem b_one : b 1=1 := by rw [b,if_pos (by decide)]
theorem b_odd {n : ℕ} (hn : 0<n) : b (2*n+1)=b n+b (tail n) := by
  rw [b,if_neg (by omega)]
  simp [show (2*n+1)/2=n by omega,show (2*n+1)%2=1 by omega]
theorem b_even {n : ℕ} (hn : 0<n) : b (2*n)=b (n-low n)+b (2*n-low n)+b (tail n) := by
  rw [b,if_neg (by omega)]
  simp [show 2*n/2=n by omega,show 2*n%2=0 by omega]

def val (n : ℕ) : ℤ := b n
def prefVal (a k : ℕ) := val (node a k)

theorem prefix_inc (a k : ℕ) :
    prefVal (a+1) k=val (2^(a+1)*k)+prefVal a (2*k)+val k := by
  have he : node (a+1) k=2*node a k := by simp [node,pow_succ]; ring
  have h₁ : node a k-low (node a k)=2^(a+1)*k := by
    rw [low_node,node,pow_succ,mul_add,mul_one,Nat.add_sub_cancel,mul_assoc]
  have h₂ : 2*node a k-low (node a k)=node a (2*k) := by
    rw [low_node,node,node,show 2*(2^a*(2*k+1))=2^a*(2*(2*k)+1)+2^a by ring,Nat.add_sub_cancel]
  unfold prefVal val
  rw [he,b_even (node_pos a k),h₁,h₂,tail_node]
  push_cast; rfl

theorem prefix_zero_node (b k : ℕ) : prefVal 0 (node b k)=prefVal b k+val k := by
  have h : node 0 (node b k)=2*node b k+1 := by simp [node]
  unfold prefVal val
  rw [h,b_odd (node_pos b k),tail_node]
  push_cast; rfl

theorem prefix_pair (a b k : ℕ) :
    prefVal a (node b k)=val k+(a+1:ℤ)*prefVal (a+b) k+
      ∑ j∈range a,prefVal (b+j) k := by
  induction a generalizing b with
  | zero => rw [prefix_zero_node]; simp; ring
  | succ a ih =>
    rw [prefix_inc]
    have h₁ : 2^(a+1)*node b k=node (a+b+1) k := by unfold node; rw [←mul_assoc,←pow_add]; congr 2; omega
    have h₂ : 2*node b k=node (b+1) k := by unfold node; rw [pow_succ]; ring
    rw [h₁,h₂,ih,sum_range_succ']
    change prefVal (a+b+1) k+_+prefVal b k=_
    simp only [Nat.cast_succ]
    rw [show a+(b+1)=a+b+1 by omega,show a+1+b=a+b+1 by omega]
    have shifted : (∑ j∈range a,prefVal (b+(j+1)) k)=∑ j∈range a,prefVal (b+1+j) k :=
      sum_congr rfl fun j _ => congrArg (fun t => prefVal t k) (by omega)
    rw [shifted,Nat.add_zero]
    ring

end Conjectures.Kurkov

/-! # Two sums over complete binary intervals -/

namespace Conjectures.Kurkov
open Finset

def shifted (n a : ℕ) : ℤ := ∑ k∈range (2^n),val (2^a*k)
def headed (n a : ℕ) : ℤ := ∑ k∈range (2^n),prefVal a k

private theorem split_bits (f : ℕ → ℤ) (m : ℕ) :
    (∑ i∈range (2*m),f i)=(∑ i∈range m,f (2*i)) + ∑ i∈range m,f (2*i+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2*(m+1)=2*m+1+1 by omega,sum_range_succ,sum_range_succ,ih,sum_range_succ,sum_range_succ]
    ring

theorem shift_next (n a : ℕ) : shifted (n+1) a=shifted n (a+1)+headed n a := by
  unfold shifted headed
  rw [pow_succ',split_bits]
  simp [prefVal,node,pow_succ,mul_assoc]

theorem head_next (n a : ℕ) : headed (n+1) a=headed n (a+1)-shifted n (a+1)+
    (a+1:ℤ)*headed n a+∑ j∈range a,headed n j := by
  unfold shifted headed
  rw [pow_succ',split_bits]
  have odd (k : ℕ) : prefVal a (2*k+1)=val k+(a+1:ℤ)*prefVal a k+∑ j∈range a,prefVal j k := by
    simpa only [node,pow_zero,one_mul,Nat.add_zero,Nat.zero_add] using prefix_pair a 0 k
  have even (k : ℕ) : prefVal a (2*k)=prefVal (a+1) k-val (2^(a+1)*k)-val k := by
    rw [prefix_inc]; ring
  simp_rw [odd,even]
  rw [mul_sum,sum_comm (s:=range a) (t:=range (2^n))]
  simp only [sum_add_distrib,sum_sub_distrib]
  ring

theorem shift_initial (a : ℕ) : shifted 0 a=1 := by simp [shifted,val,b_zero]
theorem head_initial (a : ℕ) : headed 0 a=2*a+1 := by
  simp only [headed,pow_zero,sum_range_one]
  induction a with
  | zero => simp [prefVal,node,val,b_one]
  | succ a ih => simp [prefix_inc,val,b_zero] at *; linarith

end Conjectures.Kurkov

/-! # Bell polynomial differences solve the two binary-sum recurrences -/

namespace Conjectures.Kurkov
open Finset

def T : ℕ → ℕ → ℤ
  | 0,_ => 1
  | n+1,a => a*T n a+T n (a+1)

theorem shift_binomial (n a : ℕ) :
    T n (a+1)=∑ i∈range (n+1),(n.choose i:ℤ)*T (n-i) a := by
  induction n generalizing a with
  | zero => simp [T]
  | succ n ih =>
    rw [Finset.sum_choose_succ_mul (f:=fun _ j => T j a),T,ih a,ih (a+1),mul_sum,←sum_add_distrib,←sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have h := mem_range.mp hi
    rw [show n+1-i=(n-i)+1 by omega,T]
    push_cast
    ring

theorem T_bell (n : ℕ) : T n 0=(n.bell:ℤ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [T]
    | succ n =>
      rw [T,shift_binomial,Nat.bell_succ,←Nat.range_succ_eq_Iic]
      push_cast
      simp only [Nat.cast_zero,zero_mul,zero_add]
      apply sum_congr rfl
      intro i _
      rw [ih (n-i) (by omega)]

def U (n a : ℕ) := T (n+1) a-T n a
theorem U_next (n a : ℕ) : U (n+1) a=a*U n a+U n (a+1) := by
  unfold U
  change (a*T (n+1) a+T (n+1) (a+1))-(a*T n a+T n (a+1))=_
  ring

theorem binary_sums (n : ℕ) :
    (∀ a,shifted n a=U n (a+1)-U n a) ∧
    (∀ a,headed n a=(a+1:ℤ)*U n (a+1)-a*U n a) := by
  induction n with
  | zero =>
    constructor <;> intro a <;> simp [shift_initial,head_initial,U,T] <;> ring
  | succ n ih =>
    have telescope (a : ℕ) : (∑ j∈range a,headed n j)=a*U n a := by
      induction a with
      | zero => simp
      | succ a ha => rw [sum_range_succ,ha,ih.2]; push_cast; ring
    constructor
    · intro a
      rw [shift_next,ih.1,ih.2,U_next,U_next]
      push_cast
      ring
    · intro a
      rw [head_next,ih.2,ih.1,ih.2,telescope,U_next,U_next]
      push_cast
      ring

theorem bell_difference (n : ℕ) :
    (∑ k∈range (2^n),val k)=((n+2).bell:ℤ)-2*(n+1).bell+n.bell := by
  have h := (binary_sums n).1 0
  simp only [shifted,pow_zero,one_mul,U] at h
  have z (j : ℕ) : T j 1=T (j+1) 0 := by simp [T]
  rw [z,z,T_bell,T_bell,T_bell] at h
  linarith

end Conjectures.Kurkov

/-! # Binary words with alternating bits and their factorial convolution -/

namespace Conjectures.Kurkov
open Finset

def twos : ℕ → ℕ
  | 0 => 0
  | n+1 => node 1 (twos n)
def g (n : ℕ) := val (twos n)
def v : ℕ → ℕ → ℤ
  | 0,a => a
  | n+1,a => (a+1:ℤ)*v n (a+1)+g n-v n 1

theorem pref_zero (a : ℕ) : prefVal a 0=2*a+1 := by
  induction a with
  | zero => simp [prefVal,node,val,b_one]
  | succ a ih => simp [prefix_inc,val,b_zero] at *; linarith

theorem pref_twos (n a : ℕ) :
    prefVal a (twos n)=(a+1:ℤ)*v n (a+1)-a*v n a := by
  induction n generalizing a with
  | zero => simp [twos,pref_zero,v]; ring
  | succ n ih =>
    have telesc (a : ℕ) :
        (∑ j∈range a,prefVal (1+j) (twos n))=(a+1:ℤ)*v n (a+1)-v n 1 := by
      induction a with
      | zero => simp
      | succ a ha =>
        rw [sum_range_succ,ha,ih,show 1+a=a+1 by omega]
        push_cast; ring
    rw [twos,prefix_pair,telesc,ih]
    change g n+_+_=_
    simp only [v,Nat.cast_succ]
    ring

theorem v_one (n : ℕ) : v (n+1) 1=g (n+1)+g n := by
  have h := pref_twos n 1
  change g (n+1)=_ at h
  rw [h,v]
  push_cast; ring

def lag : ℕ → ℤ | 0 => 0 | n+1 => g n
theorem v_recur (n a : ℕ) : v (n+1) a=(a+1:ℤ)*v n (a+1)-lag n := by
  rw [v]
  cases n with
  | zero => simp [g,twos,val,b_zero,v,lag]
  | succ n => rw [v_one,lag]; ring

theorem alt_code (n : ℕ) : (4^(n+1)-1)/3=2*twos n+1 := by
  have h : 3*(2*twos n+1)+1=4^(n+1) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ,←ih,twos,node]; ring
  omega

theorem alt_val (n : ℕ) : val ((4^(n+1)-1)/3)=v n 1 := by
  rw [alt_code]
  cases n with
  | zero => simp [twos,val,b_one,v]
  | succ n =>
    rw [v_one]
    simpa only [prefVal,node,pow_zero,one_mul,g,twos] using prefix_zero_node 1 (twos n)

def rise : ℕ → ℕ → ℤ
  | _,0 => 1
  | a,n+1 => (a+1:ℤ)*rise (a+1) n

theorem rise_fact (a n : ℕ) : (a.factorial:ℤ)*rise a n=(a+n).factorial := by
  induction n generalizing a with
  | zero => simp [rise]
  | succ n ih =>
    rw [rise,←mul_assoc,show a+(n+1)=a+1+n by omega,←ih (a+1),Nat.factorial_succ]
    push_cast; ring

theorem iterate_v (a n : ℕ) :
    v n a+(∑ j∈range n,rise a j*lag (n-(j+1)))=rise a n*(a+n:ℕ) := by
  induction n generalizing a with
  | zero => simp [v,rise]
  | succ n ih =>
    rw [v_recur,sum_range_succ',show rise a (n+1)=(a+1:ℤ)*rise (a+1) n from rfl]
    simp only [rise,Nat.add_zero,mul_assoc,←mul_sum,Nat.succ_sub_succ_eq_sub,one_mul]
    have h := ih (a+1)
    push_cast at *
    linear_combination (a+1:ℤ)*h

def D (n : ℕ) := v n 1
def K (n : ℕ) : ℤ := (n+1).factorial*(n+1:ℤ)
theorem D_conv (n : ℕ) :
    D n+∑ j∈range n,((j+1).factorial:ℤ)*lag (n-(j+1))=K n := by
  have fac (j : ℕ) : rise 1 j=(j+1).factorial := by
    simpa [Nat.add_comm] using rise_fact 1 j
  simpa only [D,K,fac,Nat.cast_succ,Nat.cast_one,Nat.add_comm 1 n,add_comm (1:ℤ)] using iterate_v 1 n

end Conjectures.Kurkov

/-! # The logarithmic generating function on alternating binary masks

F = 1 + x + x² + 2!x³ + ⋯. The factorial convolution gives F G = K
and D = (1+x)G. Direct coefficient comparison gives
F' = F + x(1+x)K, so F times the alternating-mask series is F'.
-/

namespace Conjectures.Kurkov
open Finset PowerSeries
open scoped PowerSeries
noncomputable section
abbrev S := ℚ⟦X⟧

def F : S := mk fun n => match n with | 0 => 1 | j+1 => (j.factorial:ℚ)
def G : S := mk fun n => (g n:ℚ)
def DS : S := mk fun n => (D n:ℚ)
def LS : S := mk fun n => (lag n:ℚ)
def KS : S := mk fun n => (K n:ℚ)
def J : S := derivative ℚ F

private theorem coeff_J (n : ℕ) : coeff n J=(n+1).factorial := by
  rw [J,coeff_derivative,F,coeff_mk,Nat.factorial_succ]
  push_cast
  ring

private theorem lag_series : LS=X*G := by
  ext n
  cases n with
  | zero => simp [LS,lag,coeff_zero_eq_constantCoeff_apply]
  | succ n => simp [LS,lag,G,coeff_succ_X_mul]

private theorem D_series : DS=(1+X)*G := by
  rw [add_mul,one_mul,←lag_series]
  ext n
  cases n with
  | zero => simp [DS,G,LS,D,v,g,twos,val,b_zero,lag]
  | succ n => simp [DS,G,LS,D,v_one,lag]

private theorem factorial_shape : F=1+X+X*(X*J) := by
  ext n
  cases n with
  | zero => simp [F,coeff_zero_eq_constantCoeff_apply]
  | succ n =>
    cases n with
    | zero => simp [F,coeff_succ_X_mul,coeff_zero_eq_constantCoeff_apply]
    | succ n => simp [F,coeff_succ_X_mul,coeff_J,coeff_X]

private theorem kernel : KS=DS+X*(J*LS) := by
  ext n
  cases n with
  | zero => simp [KS,DS,K,D,v,coeff_zero_eq_constantCoeff_apply]
  | succ n =>
    rw [map_add,coeff_succ_X_mul,coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [coeff_J,KS,DS,LS,coeff_mk]
    have h := D_conv (n+1)
    have eq : (n+1-(0+1))=n := by omega
    simp only [Nat.succ_sub_succ_eq_sub] at h
    exact_mod_cast h.symm

private theorem multiply : F*G=KS := by
  rw [kernel,D_series,lag_series]
  nth_rw 1 [factorial_shape]
  ring

private theorem J_expand : J=F+X*(KS+X*KS) := by
  ext n
  rw [coeff_J]
  cases n with
  | zero => simp [F,coeff_zero_eq_constantCoeff_apply]
  | succ n =>
    cases n with
    | zero => norm_num [F,KS,K,coeff_succ_X_mul,coeff_zero_eq_constantCoeff_apply]
    | succ n =>
      simp only [map_add,coeff_succ_X_mul,F,KS,coeff_mk,K]
      push_cast
      rw [Nat.factorial_succ (n+1+1),Nat.factorial_succ (n+1),Nat.factorial_succ n]
      push_cast
      ring

theorem log_equation : F*(1+X*DS)=J := by
  rw [J_expand,←multiply,D_series]
  ring

private theorem log_inverse : (1+X)*(derivative ℚ (PowerSeries.log ℚ))=(1:S) := by
  rw [PowerSeries.deriv_log,add_mul,one_mul]
  ext n
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff_apply]
  | succ n => simp [coeff_succ_X_mul,pow_succ]

theorem log_derivative : derivative ℚ (logOf F)=1+X*DS := by
  have fc : constantCoeff F=1 := by simp [F,constantCoeff_mk]
  have hs : HasSubst (F-1) := HasSubst.of_constantCoeff_zero' (by simp [fc])
  have u := congrArg (fun P : S => P.subst (F-1)) log_inverse
  have os : (1:S).subst (F-1)=1 := by rw [←coe_substAlgHom hs,map_one]
  simp only [subst_mul hs,subst_add hs,os,subst_X hs] at u
  have v₀ : 1+(F-1)=F := by ring
  rw [v₀] at u
  have fn : F≠0 := by intro eq; rw [eq,map_zero] at fc; norm_num at fc
  apply mul_left_cancel₀ fn
  rw [log_equation,logOf_eq,derivative_subst hs]
  rw [map_sub,derivative_one,sub_zero,←mul_assoc,u,one_mul]
  rfl

theorem logarithmic_coefficient (n : ℕ) :
    (n+1:ℚ)*coeff (n+1) (logOf F)=(val ((4^n-1)/3):ℚ) := by
  have h := congrArg (coeff n) log_derivative
  rw [coeff_derivative] at h
  cases n with
  | zero => simpa [val,b_zero,coeff_zero_eq_constantCoeff_apply] using h
  | succ n => simpa [coeff_succ_X_mul,DS,D,alt_val,mul_comm] using h

end
end Conjectures.Kurkov

open Conjectures.Kurkov
private theorem same_low (n : ℕ) : OMA.S_oeis_a011965.low n=Conjectures.Kurkov.low n := rfl
private theorem same_tail (n : ℕ) : OMA.S_oeis_a011965.tail n=Conjectures.Kurkov.tail n := rfl
private theorem same_ruler (n : ℕ) : OMA.S_oeis_a011965.ruler n=Conjectures.Kurkov.ruler n := rfl
private theorem same_b (m : ℕ) : OMA.S_oeis_a011965.b m=Conjectures.Kurkov.b m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rw [OMA.S_oeis_a011965.b,Conjectures.Kurkov.b]
    by_cases z : m≤1
    · simp [z]
    · simp only [if_neg z,same_low,same_tail]
      have ht : Conjectures.Kurkov.tail (m/2)≤m/2 := Nat.div_le_self _ _
      have l : 0<Conjectures.Kurkov.low (m/2) := by unfold Conjectures.Kurkov.low; positivity
      simp only [ih (m/2) (by omega),ih (Conjectures.Kurkov.tail (m/2)) (by omega),
        ih (m/2-Conjectures.Kurkov.low (m/2)) (by omega),ih (m-Conjectures.Kurkov.low (m/2)) (by omega)]
private theorem same_F : OMA.S_oeis_a011965.F=Conjectures.Kurkov.F := rfl

theorem OMA.solution : type_of% @OMA.S_oeis_a011965.main := by
  simp only [same_low,same_b,same_ruler,same_F]
  refine ⟨fun n => ⟨ruler_even n,ruler_odd n⟩,b_zero,b_one,?_,bell_difference,?_⟩
  · intro n hn
    rw [Conjectures.Kurkov.ruler,show n-1+1=n by omega]
    exact ⟨b_odd hn,b_even hn⟩
  · intro n
    simpa only [Conjectures.Kurkov.val,Int.cast_natCast] using logarithmic_coefficient n
