import OMAReductions.R_arxiv_2410_19186_R1
import Mathlib

/-!
Constructive direction of Cooper, Huber and Opoku, Theorem 5.2 of arXiv:2410.19186.
The eight exceptional primitives come from their Table 4. The four unbounded
families follow by explicit rational substitutions and polynomial integration.
-/
namespace Fine
open Polynomial
abbrev K := RatFunc ℂ
abbrev P := Polynomial ℂ
noncomputable abbrev M : P →+* K := algebraMap P K
noncomputable abbrev C : ℂ →+* K := RatFunc.C
def HD (x u : K) : Prop := ∃ p q : P, q ≠ 0 ∧ x=M p/M q ∧
  u = (M p.derivative * M q - M p * M q.derivative) / (M q)^2
theorem const (a : ℂ) : HD (C a) 0 := by
  refine ⟨Polynomial.C a,1,one_ne_zero,?_,?_⟩
  · simp [M,C]
  · simp
theorem base : HD RatFunc.X 1 := by
  refine ⟨Polynomial.X,1,one_ne_zero,?_,?_⟩
  · simp [M]
  · simp
theorem HD.add {x u y v : K} (f : HD x u) (g : HD y v) : HD (x+y) (u+v) := by
  rcases f with ⟨a,b,hb,rfl,rfl⟩
  rcases g with ⟨c,d,hd,rfl,rfl⟩
  have hb' := RatFunc.algebraMap_ne_zero (K:=ℂ) hb
  have hd' := RatFunc.algebraMap_ne_zero (K:=ℂ) hd
  refine ⟨a*d+c*b,b*d,mul_ne_zero hb hd,?_,?_⟩ <;>
    simp only [Polynomial.derivative_add,Polynomial.derivative_mul,map_mul,map_add] <;>
    field_simp [M,hb',hd'] <;> ring
theorem HD.mul {x u y v : K} (f : HD x u) (g : HD y v) : HD (x*y) (u*y+x*v) := by
  rcases f with ⟨a,b,hb,rfl,rfl⟩
  rcases g with ⟨c,d,hd,rfl,rfl⟩
  have hb' := RatFunc.algebraMap_ne_zero (K:=ℂ) hb
  have hd' := RatFunc.algebraMap_ne_zero (K:=ℂ) hd
  refine ⟨a*c,b*d,mul_ne_zero hb hd,?_,?_⟩ <;>
    simp only [Polynomial.derivative_mul,map_mul,map_add] <;>
    field_simp [M,hb',hd'] <;> ring
theorem HD.pow {x u : K} (f : HD x u) (n : ℕ) :
    HD (x^n) ((n:K)*x^(n-1)*u) := by
  induction n with
  | zero => simpa using const (1:ℂ)
  | succ n ih =>
    have h := ih.mul f
    rw [pow_succ]
    convert h using 1
    cases n <;> simp [pow_succ] <;> ring
theorem poly_primitive {t u : K} (f : HD t u) (p : P) :
    ∃ g, HD g (p.eval₂ C t * u) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨G,hG⟩ := hp
    obtain ⟨H,hH⟩ := hq
    exact ⟨_, by simpa [add_mul] using hG.add hH⟩
  | monomial n a =>
    let b : ℂ := a/(n+1)
    have h := (const b).mul (f.pow (n+1))
    refine ⟨C b * t^(n+1),?_⟩
    convert h using 1
    simp [b, C, map_div₀]
    field_simp

end Fine

namespace Fine
noncomputable abbrev k : K := RatFunc.X
noncomputable abbrev a0 : K := 1-k^2
noncomputable abbrev b0 : K := 1+k-k^2
noncomputable abbrev c0 : K := 1-4*k-k^2
theorem basic_ne : k ≠ 0 ∧ a0 ≠ 0 ∧ b0 ≠ 0 ∧ c0 ≠ 0 := by
  refine ⟨RatFunc.X_ne_zero,?_,?_,?_⟩
  · have nz : (1-Polynomial.X^2 : P) ≠ 0 := by
      intro h; have e := congrArg (Polynomial.eval (2:ℂ)) h; norm_num at e
    simpa [M,a0,b0,c0,k,map_ofNat] using RatFunc.algebraMap_ne_zero nz
  · have nz : (1+Polynomial.X-Polynomial.X^2 : P) ≠ 0 := by
      intro h; have e := congrArg (Polynomial.eval (2:ℂ)) h; norm_num at e
    simpa [M,a0,b0,c0,k,map_ofNat] using RatFunc.algebraMap_ne_zero nz
  · have nz : (1-4*Polynomial.X-Polynomial.X^2 : P) ≠ 0 := by
      intro h; have e := congrArg (Polynomial.eval (2:ℂ)) h; norm_num at e
    simpa [M,a0,b0,c0,k,map_ofNat] using RatFunc.algebraMap_ne_zero nz
noncomputable def kernel (a b c : ℤ) : K :=
  a0^a*b0^b*c0^c/k^(a+b+c+1)
noncomputable abbrev x : K := a0/k
noncomputable abbrev y : K := b0/k
noncomputable abbrev z : K := c0/k
theorem normalized (a b c : ℤ) : kernel a b c=x^a*y^b*z^c/k := by
  obtain ⟨hk,_,_,_⟩ := basic_ne
  simp [kernel,x,y,z,div_zpow,zpow_add₀ hk]
  ring
theorem power_pair (v w : K) (hv : v≠0) (m : ℕ) :
    v^(-2*(m:ℤ)-2)*w^(2*(m:ℤ)+1)=w/v^2*(w^2/v^2)^m := by
  rw [show -2*(m:ℤ)-2 = -((2*m+2:ℕ):ℤ) by omega,
    show 2*(m:ℤ)+1 = ((2*m+1:ℕ):ℤ) by omega]
  simp only [zpow_neg,zpow_natCast,pow_add,pow_one,pow_mul,div_pow]
  field_simp

end Fine

namespace Fine
def primitive (f : K) : Prop := ∃ G, HD G f

set_option maxHeartbeats 1000000 in
theorem positive (m : ℕ) : primitive (kernel (2*(m:ℤ)+1) (0) (0)) := by
  obtain ⟨hk,hA,hB,hD⟩ := basic_ne
  have hx : x≠0 := div_ne_zero hA hk
  have hy : y≠0 := div_ne_zero hB hk
  have hz : z≠0 := div_ne_zero hD hk
  let t : K := (-(1+k^2))/(k)
  have ht : HD t (x/k) := by
    refine ⟨-(1+Polynomial.X^2),Polynomial.X,?_,?_,?_⟩
    · intro h; have e := congrArg (Polynomial.eval (2:ℂ)) h; norm_num at e
    · simp [t,M,k,a0,b0,c0,map_ofNat]
    · simp [M,k,x,y,z,a0,b0,c0,Polynomial.derivative_pow,map_ofNat]
      simp only [k,a0,b0,c0] at hk hA hB hD
      field_simp [hk,hA,hB,hD,div_pow,mul_pow] <;> ring
  let q : P := Polynomial.X^2-4
  have hs : q.eval₂ C t = x^2 := by
    simp [q,t,x,y,z,k,a0,b0,c0,C,map_ofNat,div_pow, mul_pow]
    simp only [k,a0,b0,c0] at hk hA hB hD
    field_simp [hk,hA,hB,hD,div_pow,mul_pow] <;> ring
  obtain ⟨G,hG⟩ := poly_primitive ht (q^m)
  refine ⟨G,?_⟩
  rw [Polynomial.eval₂_pow,hs] at hG
  rw [normalized]
  rw [show 2*(m:ℤ)+1=((2*m+1:ℕ):ℤ) by omega]
  simp only [zpow_neg,zpow_natCast,zpow_zero,mul_one,pow_add,pow_mul,pow_one]
  convert hG using 1 <;> simp [div_eq_mul_inv,mul_inv_rev,mul_assoc,mul_comm,mul_left_comm]

set_option maxHeartbeats 1000000 in
theorem negative (m : ℕ) : primitive (kernel (-2*(m:ℤ)-2) (0) (0)) := by
  obtain ⟨hk,hA,hB,hD⟩ := basic_ne
  have hx : x≠0 := div_ne_zero hA hk
  have hy : y≠0 := div_ne_zero hB hk
  have hz : z≠0 := div_ne_zero hD hk
  let t : K := (1+k^2)/(4*a0)
  have ht : HD t (1/(x^2*k)) := by
    refine ⟨1+Polynomial.X^2,4*(1-Polynomial.X^2),?_,?_,?_⟩
    · intro h; have e := congrArg (Polynomial.eval (2:ℂ)) h; norm_num at e
    · simp [t,M,k,a0,b0,c0,map_ofNat]
    · simp [M,k,x,y,z,a0,b0,c0,Polynomial.derivative_pow,map_ofNat]
      simp only [k,a0,b0,c0] at hk hA hB hD
      field_simp [hk,hA,hB,hD,div_pow,mul_pow] <;> ring
  let q : P := 4*Polynomial.X^2-Polynomial.C (1/4:ℂ)
  have hs : q.eval₂ C t = 1/x^2 := by
    simp [q,t,x,y,z,k,a0,b0,c0,C,map_ofNat,div_pow, mul_pow]
    simp only [k,a0,b0,c0] at hk hA hB hD
    field_simp [hk,hA,hB,hD,div_pow,mul_pow] <;> ring
  obtain ⟨G,hG⟩ := poly_primitive ht (q^m)
  refine ⟨G,?_⟩
  rw [Polynomial.eval₂_pow,hs] at hG
  rw [normalized]
  rw [show -2*(m:ℤ)-2=-((2*m+2:ℕ):ℤ) by omega]
  simp only [zpow_neg,zpow_natCast,zpow_zero,mul_one,pow_add,pow_mul,pow_one]
  convert hG using 1 <;> simp [div_eq_mul_inv,mul_inv_rev,mul_assoc,mul_comm,mul_left_comm]

set_option maxHeartbeats 1000000 in
theorem left (m : ℕ) : primitive (kernel (0) (-2*(m:ℤ)-2) (2*(m:ℤ)+1)) := by
  obtain ⟨hk,hA,hB,hD⟩ := basic_ne
  have hx : x≠0 := div_ne_zero hA hk
  have hy : y≠0 := div_ne_zero hB hk
  have hz : z≠0 := div_ne_zero hD hk
  let t : K := (-(1+k^2))/(b0)
  have ht : HD t (z/(y^2*k)) := by
    refine ⟨-(1+Polynomial.X^2),(1+Polynomial.X-Polynomial.X^2),?_,?_,?_⟩
    · intro h; have e := congrArg (Polynomial.eval (2:ℂ)) h; norm_num at e
    · simp [t,M,k,a0,b0,c0,map_ofNat]
    · simp [M,k,x,y,z,a0,b0,c0,Polynomial.derivative_pow,map_ofNat]
      simp only [k,a0,b0,c0] at hk hA hB hD
      field_simp [hk,hA,hB,hD,div_pow,mul_pow] <;> ring
  let q : P := 5*Polynomial.X^2-4
  have hs : q.eval₂ C t = z^2/y^2 := by
    simp [q,t,x,y,z,k,a0,b0,c0,C,map_ofNat,div_pow, mul_pow]
    simp only [k,a0,b0,c0] at hk hA hB hD
    field_simp [hk,hA,hB,hD,div_pow,mul_pow] <;> ring
  obtain ⟨G,hG⟩ := poly_primitive ht (q^m)
  refine ⟨G,?_⟩
  rw [Polynomial.eval₂_pow,hs] at hG
  rw [normalized]
  simp only [zpow_zero,one_mul]
  rw [power_pair y z hy]
  convert hG using 1 <;> simp [div_eq_mul_inv,mul_inv_rev,mul_assoc,mul_comm,mul_left_comm]

set_option maxHeartbeats 1000000 in
theorem right (m : ℕ) : primitive (kernel (0) (2*(m:ℤ)+1) (-2*(m:ℤ)-2)) := by
  obtain ⟨hk,hA,hB,hD⟩ := basic_ne
  have hx : x≠0 := div_ne_zero hA hk
  have hy : y≠0 := div_ne_zero hB hk
  have hz : z≠0 := div_ne_zero hD hk
  let t : K := (1+k^2)/(4*c0)
  have ht : HD t (y/(z^2*k)) := by
    refine ⟨1+Polynomial.X^2,4*(1-4*Polynomial.X-Polynomial.X^2),?_,?_,?_⟩
    · intro h; have e := congrArg (Polynomial.eval (2:ℂ)) h; norm_num at e
    · simp [t,M,k,a0,b0,c0,map_ofNat]
    · simp [M,k,x,y,z,a0,b0,c0,Polynomial.derivative_pow,map_ofNat]
      simp only [k,a0,b0,c0] at hk hA hB hD
      field_simp [hk,hA,hB,hD,div_pow,mul_pow] <;> ring
  let q : P := 20*Polynomial.X^2-Polynomial.C (1/4:ℂ)
  have hs : q.eval₂ C t = y^2/z^2 := by
    have hr : y^2/z^2 = b0^2/c0^2 := by
      simp only [y,z,div_pow]
      field_simp [hk,hD]
    rw [hr]
    have clear (u v w : K) (hn : w≠0) (ident : 5*u^2-w^2=4*v^2) :
        20*(u/(4*w))^2-1/4 = v^2/w^2 := by
      field_simp
      linear_combination 4*ident
    have iden : 5*(1+k^2)^2-c0^2=4*b0^2 := by unfold c0 b0; ring
    convert clear (1+k^2) b0 c0 hD iden using 1
    simp [q,t,C,map_ofNat]
  obtain ⟨G,hG⟩ := poly_primitive ht (q^m)
  refine ⟨G,?_⟩
  rw [Polynomial.eval₂_pow,hs] at hG
  rw [normalized]
  simp only [zpow_zero,one_mul]
  rw [mul_comm (y^_) (z^_)]
  rw [power_pair z y hz]
  convert hG using 1 <;> simp [div_eq_mul_inv,mul_inv_rev,mul_assoc,mul_comm,mul_left_comm]

end Fine

namespace Fine
open Polynomial
noncomputable abbrev A : P := 1-X^2
noncomputable abbrev B : P := 1+X-X^2
noncomputable abbrev D : P := 1-4*X-X^2
set_option maxHeartbeats 1000000 in
theorem from_witness (p q n d : P) (hq : q≠0) (hd : d≠0)
    (e : (p.derivative*q-p*q.derivative)*d=n*q^2) :
    ∃ G, HD G (M n/M d) := by
  have hh := congrArg M e
  simp only [map_mul,map_sub,map_pow] at hh
  refine ⟨_,p,q,hq,rfl,?_⟩
  field_simp [M,RatFunc.algebraMap_ne_zero hd,RatFunc.algebraMap_ne_zero hq]
  linear_combination -hh

set_option maxHeartbeats 1000000 in
theorem table5 : ∃ G, HD G (kernel (1) (-4) (0)) := by
  let p : P := 2+6*X-5*X^3
  let q : P := 15*B^3
  let n : P := A^1*X^2
  let d : P := B^4
  have hq : q≠0 := by intro h; have e := congrArg (eval (2:ℂ)) h; norm_num [q,A,B,D] at e
  have hd : d≠0 := by intro h; have e := congrArg (eval (2:ℂ)) h; norm_num [d,A,B,D] at e
  have iden : (p.derivative*q-p*q.derivative)*d=n*q^2 := by
    norm_num [p,q,n,d,A,B,D,Polynomial.derivative_pow,map_ofNat] <;> ring
  obtain ⟨G,h⟩ := from_witness p q n d hq hd iden
  use G
  convert h using 1
  obtain ⟨hk,ha,hb,hc⟩ := basic_ne
  norm_num [kernel,n,d,M,A,B,D,a0,b0,c0,k,map_ofNat,zpow_neg]
  all_goals simp only [k,a0,b0,c0] at hk ha hb hc
  all_goals field_simp [hk,ha,hb,hc] <;> ring

set_option maxHeartbeats 1000000 in
theorem table6 : ∃ G, HD G (kernel (0) (2) (1)) := by
  let p : P := -(1+X^2)*(1-3*X-31*X^2+3*X^3+X^4)
  let q : P := 3*X^3
  let n : P := B^2*D^1
  let d : P := X^4
  have hq : q≠0 := by intro h; have e := congrArg (eval (2:ℂ)) h; norm_num [q,A,B,D] at e
  have hd : d≠0 := by intro h; have e := congrArg (eval (2:ℂ)) h; norm_num [d,A,B,D] at e
  have iden : (p.derivative*q-p*q.derivative)*d=n*q^2 := by
    norm_num [p,q,n,d,A,B,D,Polynomial.derivative_pow,map_ofNat] <;> ring
  obtain ⟨G,h⟩ := from_witness p q n d hq hd iden
  use G
  convert h using 1
  obtain ⟨hk,ha,hb,hc⟩ := basic_ne
  norm_num [kernel,n,d,M,A,B,D,a0,b0,c0,k,map_ofNat,zpow_neg]
  all_goals simp only [k,a0,b0,c0] at hk ha hb hc
  all_goals field_simp [hk,ha,hb,hc] <;> ring

set_option maxHeartbeats 1000000 in
theorem table7 : ∃ G, HD G (kernel (-4) (1) (2)) := by
  let p : P := -29+6*X+66*X^2-21*X^4-6*X^5
  let q : P := 6*A^3
  let n : P := B^1*D^2
  let d : P := A^4
  have hq : q≠0 := by intro h; have e := congrArg (eval (2:ℂ)) h; norm_num [q,A,B,D] at e
  have hd : d≠0 := by intro h; have e := congrArg (eval (2:ℂ)) h; norm_num [d,A,B,D] at e
  have iden : (p.derivative*q-p*q.derivative)*d=n*q^2 := by
    norm_num [p,q,n,d,A,B,D,Polynomial.derivative_pow,map_ofNat] <;> ring
  obtain ⟨G,h⟩ := from_witness p q n d hq hd iden
  use G
  convert h using 1
  obtain ⟨hk,ha,hb,hc⟩ := basic_ne
  norm_num [kernel,n,d,M,A,B,D,a0,b0,c0,k,map_ofNat,zpow_neg]
  all_goals simp only [k,a0,b0,c0] at hk ha hb hc
  all_goals field_simp [hk,ha,hb,hc] <;> ring

set_option maxHeartbeats 1000000 in
theorem table8 : ∃ G, HD G (kernel (2) (0) (-4)) := by
  let p : P := -1+12*X-30*X^2+20*X^3+15*X^4
  let q : P := 30*D^3
  let n : P := A^2*X^1
  let d : P := D^4
  have hq : q≠0 := by intro h; have e := congrArg (eval (2:ℂ)) h; norm_num [q,A,B,D] at e
  have hd : d≠0 := by intro h; have e := congrArg (eval (2:ℂ)) h; norm_num [d,A,B,D] at e
  have iden : (p.derivative*q-p*q.derivative)*d=n*q^2 := by
    norm_num [p,q,n,d,A,B,D,Polynomial.derivative_pow,map_ofNat] <;> ring
  obtain ⟨G,h⟩ := from_witness p q n d hq hd iden
  use G
  convert h using 1
  obtain ⟨hk,ha,hb,hc⟩ := basic_ne
  norm_num [kernel,n,d,M,A,B,D,a0,b0,c0,k,map_ofNat,zpow_neg]
  all_goals simp only [k,a0,b0,c0] at hk ha hb hc
  all_goals field_simp [hk,ha,hb,hc] <;> ring

set_option maxHeartbeats 1000000 in
theorem table9 : ∃ G, HD G (kernel (0) (-5) (1)) := by
  let p : P := 2+8*X+4*X^2-16*X^3-5*X^4
  let q : P := 20*B^4
  let n : P := D^1*X^3
  let d : P := B^5
  have hq : q≠0 := by intro h; have e := congrArg (eval (2:ℂ)) h; norm_num [q,A,B,D] at e
  have hd : d≠0 := by intro h; have e := congrArg (eval (2:ℂ)) h; norm_num [d,A,B,D] at e
  have iden : (p.derivative*q-p*q.derivative)*d=n*q^2 := by
    norm_num [p,q,n,d,A,B,D,Polynomial.derivative_pow,map_ofNat] <;> ring
  obtain ⟨G,h⟩ := from_witness p q n d hq hd iden
  use G
  convert h using 1
  obtain ⟨hk,ha,hb,hc⟩ := basic_ne
  norm_num [kernel,n,d,M,A,B,D,a0,b0,c0,k,map_ofNat,zpow_neg]
  all_goals simp only [k,a0,b0,c0] at hk ha hb hc
  all_goals field_simp [hk,ha,hb,hc] <;> ring

set_option maxHeartbeats 1000000 in
theorem table10 : ∃ G, HD G (kernel (1) (3) (0)) := by
  let p : P := -(1+X^2)*(1+4*X-3*X^2-36*X^3+3*X^4+4*X^5-X^6)
  let q : P := 4*X^4
  let n : P := A^1*B^3
  let d : P := X^5
  have hq : q≠0 := by intro h; have e := congrArg (eval (2:ℂ)) h; norm_num [q,A,B,D] at e
  have hd : d≠0 := by intro h; have e := congrArg (eval (2:ℂ)) h; norm_num [d,A,B,D] at e
  have iden : (p.derivative*q-p*q.derivative)*d=n*q^2 := by
    norm_num [p,q,n,d,A,B,D,Polynomial.derivative_pow,map_ofNat] <;> ring
  obtain ⟨G,h⟩ := from_witness p q n d hq hd iden
  use G
  convert h using 1
  obtain ⟨hk,ha,hb,hc⟩ := basic_ne
  norm_num [kernel,n,d,M,A,B,D,a0,b0,c0,k,map_ofNat,zpow_neg]
  all_goals simp only [k,a0,b0,c0] at hk ha hb hc
  all_goals field_simp [hk,ha,hb,hc] <;> ring

set_option maxHeartbeats 1000000 in
theorem table11 : ∃ G, HD G (kernel (-5) (0) (3)) := by
  let p : P := -7+29*X^2-8*X^3-21*X^4-8*X^5-X^6
  let q : P := 2*A^4
  let n : P := D^3*X^1
  let d : P := A^5
  have hq : q≠0 := by intro h; have e := congrArg (eval (2:ℂ)) h; norm_num [q,A,B,D] at e
  have hd : d≠0 := by intro h; have e := congrArg (eval (2:ℂ)) h; norm_num [d,A,B,D] at e
  have iden : (p.derivative*q-p*q.derivative)*d=n*q^2 := by
    norm_num [p,q,n,d,A,B,D,Polynomial.derivative_pow,map_ofNat] <;> ring
  obtain ⟨G,h⟩ := from_witness p q n d hq hd iden
  use G
  convert h using 1
  obtain ⟨hk,ha,hb,hc⟩ := basic_ne
  norm_num [kernel,n,d,M,A,B,D,a0,b0,c0,k,map_ofNat,zpow_neg]
  all_goals simp only [k,a0,b0,c0] at hk ha hb hc
  all_goals field_simp [hk,ha,hb,hc] <;> ring

set_option maxHeartbeats 1000000 in
theorem table12 : ∃ G, HD G (kernel (3) (1) (-5)) := by
  let p : P := 1-6*X+37*X^2-98*X^3+35*X^4+110*X^5+55*X^6+10*X^7
  let q : P := 10*D^4
  let n : P := A^3*B^1
  let d : P := D^5
  have hq : q≠0 := by intro h; have e := congrArg (eval (2:ℂ)) h; norm_num [q,A,B,D] at e
  have hd : d≠0 := by intro h; have e := congrArg (eval (2:ℂ)) h; norm_num [d,A,B,D] at e
  have iden : (p.derivative*q-p*q.derivative)*d=n*q^2 := by
    norm_num [p,q,n,d,A,B,D,Polynomial.derivative_pow,map_ofNat] <;> ring
  obtain ⟨G,h⟩ := from_witness p q n d hq hd iden
  use G
  convert h using 1
  obtain ⟨hk,ha,hb,hc⟩ := basic_ne
  norm_num [kernel,n,d,M,A,B,D,a0,b0,c0,k,map_ofNat,zpow_neg]
  all_goals simp only [k,a0,b0,c0] at hk ha hb hc
  all_goals field_simp [hk,ha,hb,hc] <;> ring

end Fine
theorem OMA.solution : OMA.R_arxiv_2410_19186_R1.H1 := by
  intro a b c
  dsimp only
  intro listed
  suffices h : ∃ G, Fine.HD G (Fine.kernel a b c) by
    rcases h with ⟨G,p,q,hq,_,hd⟩
    refine ⟨p,q,hq,?_⟩
    have e := (eq_div_iff (pow_ne_zero 2 (RatFunc.algebraMap_ne_zero hq))).mp hd
    simpa [Fine.M,Fine.kernel,Fine.k,Fine.a0,Fine.b0,Fine.c0] using e.symm
  rcases listed with among | ⟨m, family⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at among
    rcases among with h|h|h|h|h|h|h|h|h|h|h|h <;> rcases Prod.mk.inj h with ⟨h₁,h₂⟩ <;> rcases Prod.mk.inj h₂ with ⟨h₂,h₃⟩ <;> subst_vars
    · exact Fine.left 0
    · exact Fine.positive 0
    · exact Fine.negative 0
    · exact Fine.right 0
    · exact Fine.table5
    · exact Fine.table6
    · exact Fine.table7
    · exact Fine.table8
    · exact Fine.table9
    · exact Fine.table10
    · exact Fine.table11
    · exact Fine.table12
  · rcases family with h|h|h|h <;> rcases Prod.mk.inj h with ⟨h₁,h₂⟩ <;> rcases Prod.mk.inj h₂ with ⟨h₂,h₃⟩ <;> subst_vars
    · exact Fine.left m
    · exact Fine.positive m
    · exact Fine.negative m
    · exact Fine.right m
