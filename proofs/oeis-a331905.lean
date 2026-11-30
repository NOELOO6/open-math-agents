import OMAStatements.S_oeis_a331905
import Mathlib

namespace Original331905
open Finset PowerSeries

abbrev Series := PowerSeries ℤ
noncomputable def den : Series := X^8-4*X^6-X^4-4*X^2+1
noncomputable def num : Series := X*(1-X^2)*(X^4+X^3-X^2+X+1)

variable {V : Type*}
open Function in
def Reaches (r : V) (p : V → V) (i : V) : Prop := ∃ n : ℕ,p^[n] i=r

section
variable {N : ℕ} [NeZero N]
def allowed (i : ZMod N) : Finset (Fin 6) := if i=0 then {0} else univ

def offset (d : Fin 6) : ZMod N := ![1,-1,2,-2,3,-3] d
def parent (d : ZMod N → Fin 6) (i : ZMod N) := i+offset (d i)

open Classical in
noncomputable def trees (N : ℕ) [NeZero N] : ℕ :=
  ((Fintype.piFinset (allowed (N:=N))).filter fun d => ∀ i,Reaches 0 (parent d) i).card
end
end Original331905


namespace Original331905
open Finset


noncomputable def luc (w : ℂ) : ℕ → ℂ
  | 0 => 2
  | 1 => w
  | n+2 => w*luc w (n+1)-luc w n


noncomputable def u (w : ℂ) : ℕ → ℂ
  | 0 => 0
  | 1 => 1
  | n+2 => w*u w (n+1)-u w n

lemma cassini (w : ℂ) (n : ℕ) :
    u w (n+1)^2-w*u w (n+1)*u w n+u w n^2 = 1 := by
  induction n with
  | zero => simp [u]
  | succ n ih => rw [u];linear_combination ih

lemma luc_double (w : ℂ) (n : ℕ) :
    luc w (2*n) = (w^2-4)*u w n^2+2 ∧
    luc w (2*n+1) = (w-2)*(u w (n+1)+u w n)^2+2 := by
  induction n with
  | zero => norm_num [luc,u]
  | succ n ih =>
    have even : luc w (2*(n+1))=(w^2-4)*u w (n+1)^2+2 := by
      rw [show 2*(n+1)=2*n+2 by omega,luc,ih.1,ih.2]
      linear_combination (4-2*w)*cassini w n
    refine ⟨even,?_⟩
    rw [show 2*(n+1)+1=(2*n+1)+2 by omega,luc,show 2*n+1+1=2*(n+1) by omega,even,ih.2,u]
    linear_combination (4-2*w)*cassini w n

private lemma multiplicative_luc (r : ℂ) (hr : r≠0) (n : ℕ) :
    luc (r+r⁻¹) n = r^n+(r⁻¹)^n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [luc]
  | one => simp [luc]
  | more n h0 h1 =>
    rw [luc,h0,h1];simp only [pow_succ];field_simp;ring


noncomputable def alpha : ℂ := (-3+(Real.sqrt 7:ℂ)*Complex.I)/2
noncomputable def beta : ℂ := -3-alpha

lemma alpha_root : alpha^2+3*alpha+4=0 := by
  have h : ((Real.sqrt 7:ℂ))^2=7 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ)≤7)
  unfold alpha
  linear_combination (norm := ring_nf) -(1/4:ℂ)*h + ((Real.sqrt 7:ℂ)^2/4)*(Complex.I_sq)

lemma root_sum : alpha+beta = -3 := by unfold beta;ring
lemma root_prod : alpha*beta = 4 := by unfold beta;linear_combination -alpha_root

private lemma odd_scale : (alpha-2)*(beta-2)=14 := by
  linear_combination root_prod-2*root_sum
private lemma even_scale : (alpha^2-4)*(beta^2-4)=28 := by
  have h : (alpha+2)*(beta+2)=2 := by linear_combination root_prod+2*root_sum
  calc _ = ((alpha-2)*(beta-2))*((alpha+2)*(beta+2)) := by ring
       _ = _ := by rw [odd_scale,h];norm_num

noncomputable def evenTerm (r : ℕ) := u alpha r*u beta r
noncomputable def oddTerm (r : ℕ) := (u alpha (r+1)+u alpha r)*(u beta (r+1)+u beta r)


noncomputable def chebCount (n : ℕ) : ℂ := n*(luc alpha n-2)*(luc beta n-2)/14

theorem cheb_even (r : ℕ) : chebCount (2*r) = 2*(2*r:ℂ)*(evenTerm r)^2 := by
  rw [chebCount,(luc_double alpha r).1,(luc_double beta r).1]
  unfold evenTerm;push_cast
  linear_combination (norm := ring_nf) (r/7*u alpha r^2*u beta r^2)*even_scale

theorem cheb_odd (r : ℕ) : chebCount (2*r+1) = (2*r+1:ℂ)*(oddTerm r)^2 := by
  rw [chebCount,(luc_double alpha r).2,(luc_double beta r).2]
  unfold oddTerm;push_cast
  linear_combination (norm := ring_nf)
    ((2*r+1)/14*(u alpha (r+1)+u alpha r)^2*(u beta (r+1)+u beta r)^2)*odd_scale

private lemma tensor_rec (f g : ℕ → ℂ)
    (hf : ∀ r,f (r+2)=alpha*f (r+1)-f r) (hg : ∀ r,g (r+2)=beta*g (r+1)-g r) (r : ℕ) :
    f (r+4)*g (r+4)=4*(f (r+3)*g (r+3))+f (r+2)*g (r+2)+4*(f (r+1)*g (r+1))-f r*g r := by
  rw [hf (r+2),hg (r+2),hf (r+1),hg (r+1),hf r,hg r]
  unfold beta
  linear_combination (norm := ring_nf) (((-2)*alpha^0+(3)*alpha^1+(1)*alpha^2)*f r*g r +
    ((-6)*alpha^0+(6)*alpha^1+(6)*alpha^2+(1)*alpha^3)*f r*g (r+1) +
    ((3)*alpha^0+(3)*alpha^1+(-3)*alpha^2+(-1)*alpha^3)*f (r+1)*g r +
    ((7)*alpha^0+(12)*alpha^1+(-5)*alpha^2+(-6)*alpha^3+(-1)*alpha^4)*f (r+1)*g (r+1))*alpha_root

private lemma even_rec (r : ℕ) :
    evenTerm (r+4)=4*evenTerm (r+3)+evenTerm (r+2)+4*evenTerm (r+1)-evenTerm r :=
  tensor_rec (u alpha) (u beta) (fun _ => rfl) (fun _ => rfl) r

private lemma u_pair_rec (w : ℂ) (r : ℕ) :
    u w (r+2+1)+u w (r+2)=w*(u w (r+1+1)+u w (r+1))-(u w (r+1)+u w r) := by
  change (w*u w (r+2)-u w (r+1)) + u w (r+2) = _
  have e : u w (r+2)=w*u w (r+1)-u w r := rfl
  rw [e];ring

private lemma odd_rec (r : ℕ) :
    oddTerm (r+4)=4*oddTerm (r+3)+oddTerm (r+2)+4*oddTerm (r+1)-oddTerm r :=
  tensor_rec (fun r => u alpha (r+1)+u alpha r) (fun r => u beta (r+1)+u beta r)
    (u_pair_rec alpha) (u_pair_rec beta) r


def initial : ℕ → ℤ
  | 1 => 1
  | 2 => 1
  | 3 => 2
  | 4 => 4
  | 5 => 11
  | 6 => 16
  | 7 => 49
  | _ => 0

def b (n : ℕ) : ℤ := if hn : n<8 then initial n else
  4*b (n-2)+b (n-4)+4*b (n-6)-b (n-8)
termination_by n
decreasing_by all_goals omega

private lemma b_rec (n : ℕ) : b (n+8)=4*b (n+6)+b (n+4)+4*b (n+2)-b n := by
  rw [b,dif_neg (by omega)]
  simp only [show n+8-2=n+6 by omega,show n+8-4=n+4 by omega,show n+8-6=n+2 by omega,
    Nat.add_sub_cancel]

private lemma b_small {n : ℕ} (h : n<8) : b n=initial n := by rw [b,dif_pos h]

private lemma base0 : b 0=0 := (b_small (by decide)).trans rfl
private lemma base1 : b 1=1 := (b_small (by decide)).trans rfl
private lemma base2 : b 2=1 := (b_small (by decide)).trans rfl
private lemma base3 : b 3=2 := (b_small (by decide)).trans rfl
private lemma base4 : b 4=4 := (b_small (by decide)).trans rfl
private lemma base5 : b 5=11 := (b_small (by decide)).trans rfl
private lemma base6 : b 6=16 := (b_small (by decide)).trans rfl
private lemma base7 : b 7=49 := (b_small (by decide)).trans rfl

private lemma even0 : evenTerm 0=0 := by
  norm_num [evenTerm,u,beta] <;> linear_combination (norm := ring_nf) (0)*alpha_root

private lemma even1 : evenTerm 1=1 := by
  norm_num [evenTerm,u,beta] <;> linear_combination (norm := ring_nf) (0)*alpha_root

private lemma even2 : evenTerm 2=4 := by
  norm_num [evenTerm,u,beta] <;> linear_combination (norm := ring_nf) ((-1)*alpha^0)*alpha_root

private lemma even3 : evenTerm 3=16 := by
  norm_num [evenTerm,u,beta] <;> linear_combination (norm := ring_nf) ((-6)*alpha^0+(3)*alpha^1+(1)*alpha^2)*alpha_root

private lemma odd0 : oddTerm 0=1 := by
  norm_num [oddTerm,u,beta] <;> linear_combination (norm := ring_nf) (0)*alpha_root

private lemma odd1 : oddTerm 1=2 := by
  norm_num [oddTerm,u,beta] <;> linear_combination (norm := ring_nf) ((-1)*alpha^0)*alpha_root

private lemma odd2 : oddTerm 2=11 := by
  norm_num [oddTerm,u,beta] <;> linear_combination (norm := ring_nf) ((-4)*alpha^0+(3)*alpha^1+(1)*alpha^2)*alpha_root

private lemma odd3 : oddTerm 3=49 := by
  norm_num [oddTerm,u,beta] <;> linear_combination (norm := ring_nf) ((-9)*alpha^0+(18)*alpha^1+(-3)*alpha^2+(-6)*alpha^3+(-1)*alpha^4)*alpha_root

private lemma factor_pair (r : ℕ) :
    evenTerm r=(b (2*r):ℂ) ∧ oddTerm r=(b (2*r+1):ℂ) := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    by_cases hr : r<4
    · interval_cases r <;> norm_num [even0,even1,even2,even3,odd0,odd1,odd2,odd3,base0,base1,base2,base3,base4,base5,base6,base7]
    · obtain ⟨s,rfl⟩ : ∃ s,r=s+4 := ⟨r-4,by omega⟩
      have er := even_rec s;have od := odd_rec s
      have e := b_rec (2*s);have o := b_rec (2*s+1)
      constructor
      · rw [show 2*(s+4)=2*s+8 by omega,e]
        push_cast
        rw [←(ih s (by omega)).1]
        rw [show 2*s+2=2*(s+1) by omega]
        rw [←(ih (s+1) (by omega)).1]
        rw [show 2*s+4=2*(s+2) by omega]
        rw [←(ih (s+2) (by omega)).1]
        rw [show 2*s+6=2*(s+3) by omega]
        rw [←(ih (s+3) (by omega)).1]
        exact er
      · rw [show 2*(s+4)+1=2*s+1+8 by omega,o]
        push_cast
        rw [←(ih s (by omega)).2]
        rw [show 2*s+1+2=2*(s+1)+1 by omega]
        rw [←(ih (s+1) (by omega)).2]
        rw [show 2*s+1+4=2*(s+2)+1 by omega]
        rw [←(ih (s+2) (by omega)).2]
        rw [show 2*s+1+6=2*(s+3)+1 by omega]
        rw [←(ih (s+3) (by omega)).2]
        exact od

open PowerSeries

noncomputable def gen : Series := PowerSeries.mk b


private def lag (n j : ℕ) : ℤ := if j≤n then b (n-j) else 0

theorem factor_gf : gen*den=num := by
  have d : gen*den = gen*X^8-(gen*X^6+gen*X^6+gen*X^6+gen*X^6)-gen*X^4-
      (gen*X^2+gen*X^2+gen*X^2+gen*X^2)+gen := by unfold den;ring
  have p : num = X+X^2-(X^3+X^3)+X^5+X^5-X^6-X^7 := by unfold num;ring
  rw [d,p];ext n
  simp only [map_add,map_sub,coeff_mul_X_pow',gen,coeff_mk,coeff_X_pow,coeff_X]
  by_cases hn : n<8
  · interval_cases n <;> norm_num [base0,base1,base2,base3,base4,base5,base6,base7]
  · have he := b_rec (n-8)
    rw [show n-8+8=n by omega,show n-8+6=n-2 by omega,show n-8+4=n-4 by omega,
      show n-8+2=n-6 by omega] at he
    simp [show 8≤n by omega,show 6≤n by omega,show 4≤n by omega,show 2≤n by omega,
      show n≠1 by omega,show n≠2 by omega,show n≠3 by omega,show n≠5 by omega,show n≠6 by omega,
      show n≠7 by omega,show 2≠n by omega,show 3≠n by omega,show 5≠n by omega,
      show 6≠n by omega,show 7≠n by omega];linarith

theorem cheb_square (n : ℕ) :
    chebCount n = (n.gcd 2 : ℂ)*n*(b n:ℂ)^2 := by
  rcases Nat.even_or_odd n with ⟨r,hr⟩|⟨r,hr⟩
  · obtain rfl : n=2*r := by omega
    rw [cheb_even,(factor_pair r).1, Nat.gcd_eq_right (by exact dvd_mul_right 2 r)]
    push_cast;ring
  · obtain rfl : n=2*r+1 := by omega
    have gg : (2*r+1).gcd 2=1 := by rw [Nat.gcd_rec];simp [Nat.add_mod,Nat.mul_mod]
    rw [cheb_odd,(factor_pair r).2,gg];push_cast;ring

section Spectrum
open AddChar
variable {N : ℕ} [NeZero N]

noncomputable abbrev z (k : ZMod N) : ℂ := ZMod.stdAddChar k

private lemma z_pow (k : ZMod N) : z k^N=1 := by
  rw [z,←map_nsmul_eq_pow,nsmul_eq_mul,ZMod.natCast_self,zero_mul,map_zero_eq_one]

private lemma z_inv_mult (k : ZMod N) : z k*z (-k)=1 := by
  rw [z,z,←map_add_eq_mul,add_neg_cancel,map_zero_eq_one]

private lemma z_ne (k : ZMod N) : z k ≠ 0 := left_ne_zero_of_mul_eq_one (z_inv_mult k)

private lemma z_neg (k : ZMod N) : z (-k)=(z k)⁻¹ := by
  field_simp [z_ne];linear_combination z_inv_mult k

open Polynomial in
private lemma roots_product_poly :
    ∏ k : ZMod N,(Polynomial.X-Polynomial.C (z k))=Polynomial.X^N-1 := by
  classical
  have prim := Complex.isPrimitiveRoot_exp N (NeZero.ne _)
  have e : univ.image (z (N:=N)) = nthRootsFinset N (1:ℂ) := by
    apply eq_of_subset_of_card_le
    · rintro _ hy;obtain ⟨k,_,rfl⟩ := mem_image.mp hy
      exact (mem_nthRootsFinset (NeZero.pos _) _).mpr (z_pow k)
    · rw [prim.card_nthRootsFinset,card_image_of_injective _ ZMod.injective_stdAddChar,card_univ,ZMod.card]
  rw [X_pow_sub_one_eq_prod (NeZero.pos _) prim,←e,prod_image ZMod.injective_stdAddChar.injOn]

open Polynomial in
private lemma roots_product (t : ℂ) : ∏ k : ZMod N,(t-z k)=t^N-1 := by
  have h := congrArg (eval t) (roots_product_poly (N:=N))
  simpa only [eval_prod,eval_sub,eval_X,eval_C,eval_pow,eval_one] using h

open Polynomial in
private lemma except_one : (∏ k ∈ (univ : Finset (ZMod N)).erase 0,(1-z k))=(N:ℂ) := by
  have eq := (prod_erase_mul (univ : Finset (ZMod N)) (fun k => (Polynomial.X-Polynomial.C (z k):Polynomial ℂ))
    (mem_univ 0)).trans roots_product_poly
  have h := congrArg (fun p : Polynomial ℂ => eval 1 (derivative p)) eq
  simpa [map_sub,derivative_mul,derivative_X_pow,eval_prod,z] using h

private lemma neg_prod (f : ZMod N → ℂ) : (∏ k,f (-k))=∏ k,f k := by
  exact Equiv.prod_comp (Equiv.neg (ZMod N)) f

private lemma neg_prod_erase (f : ZMod N → ℂ) :
    (∏ k ∈ (univ : Finset (ZMod N)).erase 0,f (-k))=∏ k ∈ univ.erase 0,f k := by
  apply prod_nbij' (fun k => -k) (fun k => -k) <;> simp

noncomputable def y (k : ZMod N) : ℂ := z k+z (-k)

private lemma parameter (w : ℂ) : ∃ t : ℂ,t≠0 ∧ t+t⁻¹=w := by
  obtain ⟨d,hd⟩ := IsAlgClosed.exists_pow_nat_eq (w^2-4) (n:=2) (by decide)
  let t : ℂ := (w+d)/2
  have he : t^2-w*t+1=0 := by dsimp [t];linear_combination (1/4:ℂ)*hd
  have ht : t≠0 := by intro h;rw [h] at he;norm_num at he
  refine ⟨t,ht,?_⟩
  field_simp;linear_combination he

private lemma trace_prod (w : ℂ) : ∏ k : ZMod N,(w-y k) = luc w N-2 := by
  obtain ⟨t,ht,rfl⟩ := parameter w
  have cell (k : ZMod N) : t+t⁻¹-y k = ((t-z k)*(t-z (-k)))/t := by
    unfold y;field_simp;linear_combination -(z_inv_mult k)
  simp_rw [cell]
  rw [prod_div_distrib,prod_mul_distrib,neg_prod (fun k : ZMod N => t-z k),roots_product,
    prod_const,card_univ,ZMod.card,multiplicative_luc t ht,inv_pow]
  field_simp;ring

private lemma cycle_prod :
    (∏ k ∈ (univ : Finset (ZMod N)).erase 0,(2-y k))=(N:ℂ)^2 := by
  have cell (k : ZMod N) : 2-y k=(1-z k)*(1-z (-k)) := by
    unfold y;linear_combination -(z_inv_mult k)
  simp_rw [cell]
  rw [prod_mul_distrib,neg_prod_erase (fun k : ZMod N => 1-z k),except_one];ring


noncomputable def eigen (k : ZMod N) : ℂ :=
  6-(z k+z (-k))-(z k^2+z (-k)^2)-(z k^3+z (-k)^3)

private lemma eigen_factor (k : ZMod N) : eigen k=(2-y k)*((alpha-y k)*(beta-y k)) := by
  have q : (alpha-y k)*(beta-y k)=(y k)^2+3*y k+4 := by
    linear_combination root_prod-y k*root_sum
  rw [q];unfold eigen y
  linear_combination (norm := ring_nf) (3*z k+3*z (-k)+2)*(z_inv_mult k)

private lemma qprod :
    (∏ k ∈ (univ : Finset (ZMod N)).erase 0,((alpha-y k)*(beta-y k)))*14 =
      (luc alpha N-2)*(luc beta N-2) := by
  have h := prod_erase_mul (univ : Finset (ZMod N)) (fun k => (alpha-y k)*(beta-y k)) (mem_univ 0)
  have z0 : y (0 : ZMod N)=2 := by simp [y,z];norm_num
  rw [z0,odd_scale] at h
  calc _ = _ := h
       _ = _ := by rw [prod_mul_distrib,trace_prod,trace_prod]

theorem spectral_count :
    (∏ k ∈ (univ : Finset (ZMod N)).erase 0,eigen k)/(N:ℂ) = chebCount N := by
  simp_rw [eigen_factor];rw [prod_mul_distrib,cycle_prod,chebCount]
  have h := qprod (N:=N)
  have ne : (N:ℂ)≠0 := by exact_mod_cast NeZero.ne N
  rw [show (N:ℂ)*(luc alpha N-2)*(luc beta N-2) = N*((luc alpha N-2)*(luc beta N-2)) by ring,←h]
  field_simp

end Spectrum

section Kirchhoff
open Matrix AddChar
variable {N : ℕ} [NeZero N]
abbrev M (n : ℕ) := Matrix (ZMod n) (ZMod n) ℂ


noncomputable def shift (a : ZMod N) : M N := fun i j => if j=i+a then 1 else 0


noncomputable def lap (N : ℕ) [NeZero N] : M N :=
  (6:ℂ) • (1:M N)-(shift 1+shift (-1))-(shift 2+shift (-2))-(shift 3+shift (-3))

noncomputable def fourier (N : ℕ) [NeZero N] : M N := fun i k => z (i*k)
noncomputable def backwards (N : ℕ) [NeZero N] : M N := fun k j => z (-(k*j))/(N:ℂ)

private lemma zadd (a b : ZMod N) : z (a+b)=z a*z b := map_add_eq_mul .. 
private lemma zzero : z (0:ZMod N)=1 := map_zero_eq_one _
private lemma char_sum (t : ZMod N) : ∑ i,z (t*i)=if t=0 then (N:ℂ) else 0 := by
  split_ifs with h
  · simp [h,zzero,ZMod.card]
  · exact sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N h)

private lemma product_identity (i j : ZMod N) :
    ∑ t : ZMod N,z ((i-j)*t)/(N:ℂ) = (1:M N) i j := by
  rw [←sum_div,char_sum,Matrix.one_apply]
  by_cases h : i=j
  · subst j;simp [NeZero.ne (N:ℂ)]
  · simp [h,sub_ne_zero.mpr h]

private lemma orthogonal :
    fourier N*backwards N=1 ∧ backwards N*fourier N=1 := by
  constructor
  · ext i j;rw [Matrix.mul_apply,←product_identity i j]
    apply sum_congr rfl;intro t _
    change z (i*t)*(z (-(t*j))/N)=z ((i-j)*t)/N
    rw [←mul_div_assoc,←zadd];congr 2;ring
  · ext i j;rw [Matrix.mul_apply]
    have symm1 : (1:M N) i j=(1:M N) j i := by by_cases h : i=j <;> simp [Matrix.one_apply,h,Ne.symm,eq_comm]
    rw [symm1,←product_identity j i]
    apply sum_congr rfl;intro t _
    change (z (-(i*t))/N)*z (t*j)=z ((j-i)*t)/N
    rw [div_mul_eq_mul_div,←zadd];congr 2;ring

private lemma shifted_fourier (a i k : ZMod N) :
    (shift a*fourier N) i k = fourier N i k*z (a*k) := by
  simp [Matrix.mul_apply,shift,fourier,add_mul,zadd]

private lemma diagonalize : lap N*fourier N=fourier N*diagonal eigen := by
  ext i k
  rw [lap,sub_mul,sub_mul,sub_mul,smul_mul_assoc,one_mul,add_mul,add_mul,add_mul]
  simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,shifted_fourier,
    Matrix.mul_diagonal,one_mul,neg_one_mul,eigen]
  have zz2 (j : ZMod N) : z (2*j)=z j^2 := by rw [two_mul,zadd];ring
  have zz3 (j : ZMod N) : z (3*j)=z j^3 := by rw [show 3*j=2*j+j by ring,zadd,zz2];ring
  rw [show (-2:ZMod N)*k=2*(-k) by ring, show (-3:ZMod N)*k=3*(-k) by ring,
    zz2,zz2,zz3,zz3];ring

private lemma adj_of_inverse (A B : M N) (hab : A*B=1) : adjugate A=A.det • B := by
  calc adjugate A = adjugate A*(A*B) := by rw [hab,mul_one]
       _ = A.det • B := by rw [←mul_assoc,adjugate_mul,smul_mul_assoc,one_mul]

private lemma adj_diagonalized :
    adjugate (lap N) = fourier N * (adjugate (diagonal eigen)) * backwards N := by
  let F := fourier N;let J := backwards N;let D : M N := diagonal eigen
  have fj : F*J=1 := orthogonal.1
  have jf : J*F=1 := orthogonal.2
  have dets : J.det*F.det=1 := by rw [←det_mul,jf,det_one]
  have eq : lap N = (F*D)*J := by
    change lap N = (fourier N*diagonal eigen)*backwards N
    rw [←diagonalize,mul_assoc,orthogonal.1,mul_one]
  change adjugate (lap N)=F*adjugate D*J
  rw [eq,adjugate_mul_distrib,adjugate_mul_distrib,adj_of_inverse J F jf,adj_of_inverse F J fj,
    smul_mul_assoc,mul_smul_comm,mul_smul_comm,smul_smul,dets,one_smul,mul_assoc]


noncomputable def treeCofactor (N : ℕ) [NeZero N] : ℂ := (adjugate (lap N)) 0 0

theorem cofactor_spectrum :
    treeCofactor N=(∏ k ∈ (univ : Finset (ZMod N)).erase 0,eigen k)/(N:ℂ) := by
  have e0 : eigen (0:ZMod N)=0 := by norm_num [eigen,zzero]
  have zero (k : ZMod N) (hk : k≠0) : (∏ j ∈ (univ : Finset (ZMod N)).erase k,eigen j)=0 :=
    prod_eq_zero (mem_erase.mpr ⟨Ne.symm hk,mem_univ _⟩) e0
  unfold treeCofactor
  rw [adj_diagonalized,adjugate_diagonal,Matrix.mul_apply,Fintype.sum_eq_single 0]
  · rw [mul_diagonal];simp [fourier,backwards,zzero];ring
  · intro k hk;rw [mul_diagonal,zero k hk];ring

theorem tree_square (N : ℕ) [NeZero N] :
    treeCofactor N=(N.gcd 2:ℂ)*N*(b N:ℂ)^2 := by
  rw [cofactor_spectrum,spectral_count,cheb_square]

end Kirchhoff

section FunctionalTrees
open Matrix Function
variable {V : Type*} [DecidableEq V] [Fintype V]




noncomputable def forestRow (r : V) (p : V → V) : Matrix V V ℂ := fun i =>
  if i=r then Pi.single i 1 else Pi.single i 1-Pi.single (p i) 1

private lemma reaches_step {r i : V} (p : V → V) (hi : i≠r) :
    Reaches r p i ↔ Reaches r p (p i) := by
  constructor
  · rintro ⟨n,h⟩;cases n with
    | zero => exact (hi h).elim
    | succ n => exact ⟨n,h⟩
  · rintro ⟨n,h⟩;exact ⟨n+1,h⟩

private lemma forest_singular (r : V) (p : V → V) (bad : ¬∀ i,Reaches r p i) :
    (forestRow r p).det=0 := by
  classical
  let f : V → ℂ := fun i => if Reaches r p i then 0 else 1
  have hr : Reaches r p r := ⟨0,rfl⟩
  have ker : (forestRow r p).mulVec f=0 := by
    ext i;by_cases hi : i=r
    · subst i
      change ∑ j,forestRow r p r j*f j=0
      rw [Fintype.sum_eq_single r]
      · simp [forestRow,f,hr]
      · intro j hj;simp [forestRow,Pi.single_apply,hj]
    · have eq : f i=f (p i) := by simp only [f,reaches_step p hi]
      change ∑ j,forestRow r p i j*f j=0
      simp [forestRow,hi,Pi.single_apply,sub_mul,sum_sub_distrib,eq]
  by_contra h
  have invert := Matrix.mulVec_injective_iff_isUnit.mpr
    ((forestRow r p).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr h))
  have zf : f=0 := invert (ker.trans (Matrix.mulVec_zero _).symm)
  push_neg at bad;obtain ⟨i,hi⟩ := bad
  have := congrFun zf i;simp [f,hi] at this

private lemma forest_regular (r : V) (p : V → V) (good : ∀ i,Reaches r p i) :
    (forestRow r p).det=1 := by
  classical
  let depth (i : V) := Nat.find (good i)
  have down (i : V) (hi : i≠r) : depth (p i)<depth i := by
    have he : p^[depth i] i=r := Nat.find_spec (good i)
    obtain ⟨n,hn⟩ : ∃ n,depth i=n+1 := by
      cases h : depth i with
      | zero => rw [h] at he;exact (hi he).elim
      | succ n => exact ⟨n,rfl⟩
    rw [hn,iterate_succ_apply] at he
    have small : depth (p i)≤n := Nat.find_min' (good (p i)) he
    omega
  have diag (i : V) : forestRow r p i i=1 := by
    by_cases hi : i=r
    · simp [forestRow,hi]
    · have diff : p i≠i := by intro h;have := down i hi;rw [h] at this;omega
      simp [forestRow,hi,Pi.single_apply,diff,Ne.symm diff]
  have descend {i j : V} (he : forestRow r p i j≠0) (ne : i≠j) : depth j<depth i := by
    by_cases hr : i=r
    · subst i;exact (he (by simp [forestRow,Pi.single_apply,ne,Ne.symm ne])).elim
    · have hp : p i=j := by
        by_contra hd;exact he (by simp [forestRow,hr,Pi.single_apply,ne,Ne.symm ne,hd,Ne.symm hd])
      exact hp ▸ down i hr
  rw [det_apply, Fintype.sum_eq_single (1:Equiv.Perm V)]
  · simp [diag]
  · intro σ hs
    suffices h : (∏ i,forestRow r p (σ i) i)=0 by rw [h,smul_zero]
    by_contra h
    have each (i : V) : forestRow r p (σ i) i≠0 := fun e => h (prod_eq_zero (mem_univ i) e)
    have weak (i : V) : depth i≤depth (σ i) := by
      by_cases e : σ i=i
      · rw [e]
      · exact (descend (each i) e).le
    obtain ⟨i,hi⟩ : ∃ i,σ i≠i := by
      by_contra! he;exact hs (Equiv.ext fun x => he x)
    have strict := Finset.sum_lt_sum (fun j (_ : j∈(univ:Finset V)) => weak j)
      ⟨i,mem_univ _,descend (each i) hi⟩
    rw [Equiv.sum_comp σ depth] at strict;exact lt_irrefl _ strict

open Classical in
theorem forest_determinant (r : V) (p : V → V) :
    (forestRow r p).det=if ∀ i,Reaches r p i then (1:ℂ) else 0 := by
  classical
  split_ifs with h
  · exact forest_regular r p h
  · exact forest_singular r p h
end FunctionalTrees

section Trees
open Matrix
variable {N : ℕ} [NeZero N]




noncomputable def choiceRow (i : ZMod N) (d : Fin 6) : ZMod N → ℂ :=
  if i=0 then Pi.single i 1 else Pi.single i 1-Pi.single (i+offset d) 1

private lemma sum_rows (i : ZMod N) : (∑ d ∈ allowed i,choiceRow i d)=
    (lap N).updateRow 0 (Pi.single 0 1) i := by
  classical
  by_cases hi : i=0
  · subst i;simp [allowed,choiceRow]
  · ext j
    rw [Matrix.updateRow_ne hi,allowed,if_neg hi,Finset.sum_apply]
    have six (f : Fin 6 → ℂ) : (∑ d,f d)=f 0+f 1+f 2+f 3+f 4+f 5 := by
      simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
      change f 0+(f 1+(f 2+(f 3+(f 4+f 5))))=_
      ring
    rw [six]
    simp only [choiceRow,if_neg hi,Pi.sub_apply,Pi.single_apply,lap,Matrix.sub_apply,
      Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,shift]
    change _ = 6*(if i=j then 1 else 0)-_-_-_
    rw [show (if i=j then (1:ℂ) else 0)=(if j=i then 1 else 0) by by_cases h : i=j <;> simp [h,Ne.symm,eq_comm]]
    change ((if j=i then (1:ℂ) else 0)-(if j=i+1 then 1 else 0))+
      ((if j=i then 1 else 0)-(if j=i+(-1) then 1 else 0))+
      ((if j=i then 1 else 0)-(if j=i+2 then 1 else 0))+
      ((if j=i then 1 else 0)-(if j=i+(-2) then 1 else 0))+
      ((if j=i then 1 else 0)-(if j=i+3 then 1 else 0))+
      ((if j=i then 1 else 0)-(if j=i+(-3) then 1 else 0))=_
    ring


theorem matrix_tree : treeCofactor N=(trees N:ℂ) := by
  classical
  let A := (detRowAlternating (n:=ZMod N) (R:=ℂ)).toMultilinearMap
  have multi := A.map_sum_finset (choiceRow (N:=N)) (allowed (N:=N))
  have rows (d : ZMod N → Fin 6) : (fun i => choiceRow i (d i))=forestRow 0 (parent d) := rfl
  change treeCofactor N=_
  rw [treeCofactor,adjugate_apply]
  change A ((lap N).updateRow 0 (Pi.single 0 1))=_
  have sumrows : (fun i => ∑ d ∈ allowed i,choiceRow i d)=(lap N).updateRow 0 (Pi.single 0 1) :=
    funext sum_rows
  rw [←sumrows,multi];simp_rw [rows]
  change ∑ d ∈ Fintype.piFinset allowed,(forestRow 0 (parent d)).det=_
  simp_rw [forest_determinant]
  rw [trees,card_filter];push_cast;simp

theorem spanning_trees_square (N : ℕ) [NeZero N] :
    (trees N:ℂ)=(N.gcd 2:ℂ)*N*(b N:ℂ)^2 := by rw [←matrix_tree,tree_square]

end Trees


theorem factor_unique (c : ℕ → ℤ) (hc : (PowerSeries.mk c)*den=num) : c=b := by
  have nz : den≠0 := by
    intro h;have z := congrArg (PowerSeries.constantCoeff (R:=ℤ)) h
    norm_num [den] at z
  have eq := mul_right_cancel₀ nz (hc.trans factor_gf.symm)
  funext n;have h := congrArg (PowerSeries.coeff n) eq
  simpa [gen] using h

theorem tree_formula (c : ℕ → ℤ) (hc : (PowerSeries.mk c)*den=num)
    (N : ℕ) [NeZero N] : (trees N:ℤ)=(N.gcd 2:ℤ)*N*(c N)^2 := by
  rw [factor_unique c hc]
  exact_mod_cast spanning_trees_square N


end Original331905

namespace CycleSubsets

open Original331905 OMA.S_oeis_a331905 Finset Function

abbrev V (n : ℕ) := Fin (n+1)
abbrev E (n : ℕ) := V n × Fin 3
abbrev D (n : ℕ) := V n → Fin 6
abbrev step {n : ℕ} (v : V n) (d : Fin 6) : V n := v+(ZMod.finEquiv (n+1)).symm (Original331905.offset (N:=n+1) d)
def sizeOfStep (d : Fin 6) : Fin 3 := ⟨d.val/2,by have := d.isLt;omega⟩
def label {n : ℕ} (v : V n) (d : Fin 6) : E n :=
  (if d.val%2=0 then v else step v d,sizeOfStep d)
def takeEdges {n : ℕ} (d : D n) : Finset (E n) :=
  (univ.erase 0).image fun v => label v (d v)
def legal {n : ℕ} (d : D n) : Prop :=
  d 0=0 ∧ ∀ v,Reaches (0:V n) (fun v => step v (d v)) v

private def distanceStep {n : ℕ} (k : Fin 3) : V n := ![1,2,3] k

private lemma endpoints {n : ℕ} (e : E n) :
    edgeEndpoints (n+1) e=(e.1,e.1+distanceStep e.2) := by
  obtain ⟨v,k⟩:=e
  refine Prod.ext rfl ?_
  apply Fin.ext
  fin_cases k <;> simp [edgeEndpoints,distanceStep,Fin.val_add,Fin.val_ofNat,Fin.val_one,
    Nat.add_mod_mod,Nat.add_assoc]

@[simp] private lemma toFin_two (n : ℕ) : (ZMod.finEquiv (n+1)).symm 2=(2:V n) := by
  apply Fin.ext
  change (2:ZMod (n+1)).val=(2:Fin (n+1)).val
  rw [ZMod.val_ofNat]
  rfl

@[simp] private lemma toFin_three (n : ℕ) : (ZMod.finEquiv (n+1)).symm 3=(3:V n) := by
  apply Fin.ext
  change (3:ZMod (n+1)).val=(3:Fin (n+1)).val
  rw [ZMod.val_ofNat]
  rfl

private lemma pair_label {n : ℕ} (v : V n) (d : Fin 6) :
    edgePair (n+1) (label v d)=s(v,step v d) := by
  rw [edgePair,endpoints,Sym2.eq_iff]
  fin_cases d
  · left;constructor <;> simp [label,sizeOfStep,step,offset,distanceStep]
  · right;constructor <;> simp [label,sizeOfStep,step,offset,distanceStep]
  · left;constructor <;> simp [label,sizeOfStep,step,offset,distanceStep]
  · right;constructor <;> simp [label,sizeOfStep,step,offset,distanceStep]
  · left;constructor <;> simp [label,sizeOfStep,step,offset,distanceStep]
  · right;constructor <;> simp [label,sizeOfStep,step,offset,distanceStep]

private lemma label_injective {n : ℕ} (v : V n) {c d : Fin 6}
    (hc : step v c≠v) (h : label v c=label v d) : c=d := by
  have k := congrArg (fun e : E n => e.2.val) h
  change c.val/2=d.val/2 at k
  have u := congrArg (fun e : E n => e.1) h
  have e:=congrArg (edgePair (n+1)) h
  simp only [pair_label] at e
  have dest : step v c=step v d := by
    rcases Sym2.eq_iff.mp e with a | a
    · exact a.2
    · exact a.2.trans a.1
  have parity : c.val%2=d.val%2 := by
    by_contra ne
    by_cases h0:c.val%2=0
    · have h1:d.val%2≠0 := by omega
      simp only [label,if_pos h0,if_neg h1] at u
      exact hc (dest.trans u.symm)
    · have h1:d.val%2=0 := by omega
      simp only [label,if_neg h0,if_pos h1] at u
      exact hc u
  exact Fin.ext (by omega)

private lemma realize {n : ℕ} {v w : V n} {e : E n}
    (h : edgePair (n+1) e=s(v,w)) : ∃ d, label v d=e ∧ step v d=w := by
  obtain ⟨u,t⟩ := e
  rw [edgePair,endpoints,Sym2.eq_iff] at h
  rcases h with ⟨a,b⟩ | ⟨a,b⟩
  · subst v;subst w
    fin_cases t
    · exact ⟨0,by rfl,by simp [distanceStep,step,offset]⟩
    · exact ⟨2,by rfl,by simp [distanceStep,step,offset]⟩
    · exact ⟨4,by rfl,by simp [distanceStep,step,offset]⟩
  · subst w;subst v
    fin_cases t
    · refine ⟨1,?_,?_⟩ <;> simp [label,sizeOfStep,step,offset,distanceStep] <;> abel
    · refine ⟨3,?_,?_⟩ <;> simp [label,sizeOfStep,step,offset,distanceStep] <;> abel
    · refine ⟨5,?_,?_⟩ <;> simp [label,sizeOfStep,step,offset,distanceStep] <;> abel

private noncomputable def depth {n : ℕ} (d : D n) (good : legal d) (v : V n) : ℕ := by
  classical
  exact Nat.find (good.2 v)

private lemma down {n : ℕ} {d : D n} (good : legal d) (v : V n) (hv : v≠0) :
    depth d good (step v (d v))<depth d good v := by
  classical
  let p (i : V n) := step i (d i)
  have he : p^[depth d good v] v=0 := Nat.find_spec (good.2 v)
  obtain ⟨k,hk⟩ : ∃ k,depth d good v=k+1 := by
    cases e : depth d good v with
    | zero => rw [e] at he;exact (hv he).elim
    | succ k => exact ⟨k,rfl⟩
  rw [hk,iterate_succ_apply] at he
  have small : depth d good (p v)≤k := Nat.find_min' (good.2 (p v)) he
  change depth d good (p v)<depth d good v
  omega

private theorem different {n : ℕ} {d : D n} (good : legal d) {v : V n} (hv : v≠0) :
    step v (d v)≠v := by
  intro h
  have strict := down good v hv
  rw [h] at strict;omega

private theorem child_injective {n : ℕ} {d : D n} (good : legal d) {u v : V n}
    (hu : u≠0) (hv : v≠0) (h : s(u,step u (d u))=s(v,step v (d v))) : u=v := by
  rcases Sym2.eq_iff.mp h with h | ⟨h₁,h₂⟩
  · exact h.1
  · have hs:=down good u hu
    have ht:=down good v hv
    rw [h₂] at hs;rw [←h₁] at ht;omega

private lemma nonroot_card (n : ℕ) : (univ.erase (0:V n)).card=n := by simp

private theorem edge_card {n : ℕ} {d : D n} (good : legal d) : (takeEdges d).card=n := by
  rw [takeEdges,card_image_of_injOn,nonroot_card]
  intro u hu v hv e
  apply child_injective good (mem_erase.mp hu).1 (mem_erase.mp hv).1
  simpa only [pair_label] using congrArg (edgePair (n+1)) e

private theorem valid_tree {n : ℕ} {d : D n} (good : legal d) :
    IsSpanningTree (n+1) (takeEdges d) := by
  classical
  let G := inducedGraph (n+1) (takeEdges d)
  have chosen {e : E n} (he : e ∈ takeEdges d) :
      ∃ v : V n,v≠0 ∧ label v (d v)=e := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp he
    exact ⟨v,(mem_erase.mp hv).1,rfl⟩
  have edge_mem (v : V n) (hv : v≠0) : label v (d v) ∈ takeEdges d :=
    mem_image.mpr ⟨v,mem_erase.mpr ⟨hv,mem_univ _⟩,rfl⟩
  have not_loop {e : E n} (he : e∈takeEdges d) : ¬(edgePair (n+1) e).IsDiag := by
    obtain ⟨v,hv,rfl⟩:=chosen he
    rw [pair_label,Sym2.mk_isDiag_iff]
    exact (different good hv).symm
  have pairs : Set.InjOn (edgePair (n+1)) (takeEdges d:Set (E n)) := by
    intro e he f hf eq
    obtain ⟨u,hu,rfl⟩:=chosen he
    obtain ⟨v,hv,rfl⟩:=chosen hf
    simp only [pair_label] at eq
    obtain rfl:=child_injective good hu hv eq
    rfl
  refine ⟨fun e he => not_loop he,pairs,?_⟩
  have adjacent (v : V n) (hv : v≠0) : G.Adj v (step v (d v)) := by
    apply (SimpleGraph.fromEdgeSet_adj _).mpr
    exact ⟨⟨_,edge_mem v hv,pair_label v (d v)⟩,(different good hv).symm⟩
  have reachRoot (v : V n) : G.Reachable v 0 := by
    induction k : depth d good v using Nat.strong_induction_on generalizing v with
    | h k ih =>
      by_cases zero : v=0
      · subst v;exact SimpleGraph.Reachable.refl _
      exact (adjacent v zero).reachable.trans (ih _ (k ▸ down good v zero) _ rfl)
  have connected : G.Connected := ⟨fun u v => (reachRoot u).trans (reachRoot v).symm⟩
  change G.IsTree
  refine SimpleGraph.isTree_iff_connected_and_card.mpr ⟨connected,?_⟩
  have edges : G.edgeSet=(takeEdges d).image (edgePair (n+1)) := by
    ext e
    simp only [G,inducedGraph,SimpleGraph.edgeSet_fromEdgeSet,Set.mem_diff,Set.mem_setOf_eq,
      Finset.coe_image,Set.mem_image]
    constructor
    · exact And.left
    · rintro ⟨f,hf,rfl⟩;exact ⟨⟨f,hf,rfl⟩,not_loop hf⟩
  rw [edges]
  change Nat.card ↥((takeEdges d).image (edgePair (n+1)))+1=Nat.card (V n)
  rw [Nat.card_eq_finsetCard,card_image_of_injOn pairs,edge_card good]
  simp


private lemma label_injOn {n : ℕ} {d : D n} (good : legal d) :
    Set.InjOn (fun v => label v (d v)) (↑(univ.erase (0:V n)) : Set (V n)) := by
  intro v hv w hw eq
  apply child_injective good (mem_erase.mp hv).1 (mem_erase.mp hw).1
  simpa only [pair_label] using congrArg (edgePair (n+1)) eq

private def height {n : ℕ} (f : V n → ℕ) (e : E n) :=
    max (f (edgeEndpoints (n+1) e).1) (f (edgeEndpoints (n+1) e).2)

private lemma height_label {n : ℕ} (f : V n → ℕ) (v : V n) (c : Fin 6) :
    height f (label v c)=max (f v) (f (step v c)) := by
  obtain h | h := Sym2.eq_iff.mp (pair_label v c)
  · simp only [height,h.1,h.2]
  · simp only [height,h.1,h.2,max_comm]

private theorem unique_orientation {n : ℕ} {d e : D n} (hd : legal d) (he : legal e)
    (same : takeEdges d=takeEdges e) : d=e := by
  classical
  let f := depth d hd
  let t := univ.erase (0:V n)
  have key (a : D n) (ha : legal a) : ∑ edge∈takeEdges a,height f edge =
      ∑ v∈t,max (f v) (f (step v (a v))) := by
    rw [takeEdges,sum_image (label_injOn ha)]
    exact sum_congr rfl (fun i _ => height_label f i (a i))
  have old : (∑ v∈t,max (f v) (f (step v (d v))))=∑ v∈t,f v := by
    apply sum_congr rfl
    intro v hv;exact max_eq_left (down hd v (mem_erase.mp hv).1).le
  have obs : (∑ v∈t,f v) = ∑ v∈t,max (f v) (f (step v (e v))) := by
    rw [←old,←key d hd,←key e he,same]
  have weak (v : V n) (hv : v≠0) : f (step v (e v))≤f v := by
    by_contra! hg
    have strict := sum_lt_sum (s:=t) (fun i _ => le_max_left (f i) (f (step i (e i))))
      ⟨v,mem_erase.mpr ⟨hv,mem_univ _⟩,lt_of_lt_of_le hg (le_max_right _ _)⟩
    omega
  funext v
  by_cases hz : v=0
  · subst v;exact hd.1.trans he.1.symm
  have el : label v (e v)∈takeEdges d := by
    rw [same];exact mem_image.mpr ⟨v,mem_erase.mpr ⟨hz,mem_univ _⟩,rfl⟩
  obtain ⟨u,hu,h⟩:=mem_image.mp el
  have hu0 := (mem_erase.mp hu).1
  have equiv := congrArg (edgePair (n+1)) h
  simp only [pair_label] at equiv
  rcases Sym2.eq_iff.mp equiv with ⟨rfl,_⟩ | ⟨u_eq,v_eq⟩
  · exact label_injective _ (different hd hu0) h
  · have loss := down hd u hu0
    have gain := weak v hz
    change f (step u (d u))<f u at loss
    rw [v_eq,u_eq] at loss
    omega

private theorem realize_tree {n : ℕ} (S : Finset (E n)) (ht : IsSpanningTree (n+1) S) :
    ∃ d : D n,legal d ∧ takeEdges d=S := by
  classical
  let G:=inducedGraph (n+1) S
  have tree : G.IsTree := ht.2.2
  have choice (v : V n) : ∃ c : Fin 6,(v=0 → c=0) ∧ (v≠0 →
      label v c∈S ∧ G.dist (step v c) 0<G.dist v 0) := by
    by_cases zero : v=0
    · exact ⟨0,fun _ => rfl,fun h => (h zero).elim⟩
    obtain ⟨p,plen⟩ := tree.isConnected.exists_walk_length_eq_dist v 0
    have adj : ∃ w : V n,G.Adj v w ∧ G.dist w 0<G.dist v 0 := by
      cases p with
      | nil => contradiction
      | cons h tail =>
        refine ⟨_,h,?_⟩
        have small:=SimpleGraph.dist_le tail
        rw [←plen,SimpleGraph.Walk.length_cons];omega
    obtain ⟨w,edge,low⟩:=adj
    obtain ⟨⟨e,he,hpair⟩,_⟩:=(SimpleGraph.fromEdgeSet_adj _).mp edge
    obtain ⟨c,chosen,aim⟩:=realize hpair
    exact ⟨c,fun h => (zero h).elim,fun _ => ⟨chosen ▸ he,aim ▸ low⟩⟩
  choose d hd using choice
  have good : legal d := by
    refine ⟨(hd 0).1 rfl,?_⟩
    intro v
    induction k : G.dist v 0 using Nat.strong_induction_on generalizing v with
    | h k ih =>
      by_cases z : v=0
      · subst v;exact ⟨0,rfl⟩
      have hlt := ((hd v).2 z).2
      obtain ⟨i,hi⟩ := ih (G.dist (step v (d v)) 0) (by omega) (step v (d v)) rfl
      exact ⟨i+1,by rw [iterate_succ_apply];exact hi⟩
  refine ⟨d,good,eq_of_subset_of_card_le ?_ ?_⟩
  · intro e he
    obtain ⟨v,hv,rfl⟩:=mem_image.mp he;exact ((hd v).2 (mem_erase.mp hv).1).1
  · have edges : G.edgeSet=S.image (edgePair (n+1)) := by
      ext e
      simp only [G,inducedGraph,SimpleGraph.edgeSet_fromEdgeSet,Set.mem_diff,Set.mem_setOf_eq,
        Finset.coe_image,Set.mem_image]
      constructor
      · exact And.left
      · rintro ⟨e,he,rfl⟩;exact ⟨⟨e,he,rfl⟩,ht.1 e he⟩
    have hc:=(SimpleGraph.isTree_iff_connected_and_card.mp tree).2
    rw [edges] at hc
    change Nat.card ↥(S.image (edgePair (n+1)))+1=Nat.card (V n) at hc
    rw [Nat.card_eq_finsetCard,card_image_of_injOn ht.2.1] at hc
    rw [edge_card good]
    simpa using (show S.card+1≤Fintype.card (V n) by simpa using hc.le)

private theorem counts (n : ℕ) : OMA.S_oeis_a331905.a (n+1)=Original331905.trees (n+1) := by
  classical
  change (univ.filter (fun S : Finset (E n) => IsSpanningTree _ S)).card=_
  let dirs:= (Fintype.piFinset (Original331905.allowed (N:=n+1))).filter (fun d =>
    ∀ i,Reaches 0 (Original331905.parent d) i)
  change _=dirs.card
  have zero_ident : (show ZMod (n+1) from (0:V n))=(0:ZMod (n+1)) := (ZMod.finEquiv (n+1)).map_zero
  have membership (d : ZMod (n+1) → Fin 6) : d ∈ dirs ↔ legal (n:=n) d := by
    simp only [dirs,mem_filter,Fintype.mem_piFinset,legal,Original331905.parent,step]
    constructor
    · rintro ⟨ha,hr⟩;refine ⟨?_,hr⟩;exact (congrArg d zero_ident).trans (by simpa [Original331905.allowed] using ha (0:ZMod (n+1)))
    · rintro ⟨hz,hr⟩;refine ⟨?_,hr⟩;intro i
      by_cases hi : i=0
      · subst i;simpa [Original331905.allowed] using (congrArg d zero_ident).symm.trans hz
      · simp [Original331905.allowed,hi]
  symm
  apply card_bij (fun d _ => takeEdges d)
  · intro d hd;exact mem_filter.mpr ⟨mem_univ _,valid_tree ((membership _).mp hd)⟩
  · intro d hd e he h;exact unique_orientation ((membership _).mp hd) ((membership _).mp he) h
  · intro S hS
    obtain ⟨d,hd,eq⟩:=realize_tree S (mem_filter.mp hS).2
    exact ⟨d,(membership _).mpr hd,eq⟩

private theorem seq_eq (n : ℕ) : A005822 n=Original331905.b n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n<8
    · interval_cases n <;> rw [Original331905.b,dif_pos (by decide)] <;> rfl
    obtain ⟨k,rfl⟩ : ∃ k,n=k+8 := ⟨n-8,by omega⟩
    rw [A005822,Original331905.b_rec,ih (k+6) (by omega),ih (k+4) (by omega),
      ih (k+2) (by omega),ih k (by omega)]

theorem formula (N : ℕ) (hn : 1≤N) :
    (OMA.S_oeis_a331905.a N:ℤ)=(if N%2=0 then 2 else 1)*(N:ℤ)*A005822 N^2 := by
  obtain _|n := N
  · omega
  rw [counts,seq_eq]
  have hg : (n+1).gcd 2=if (n+1)%2=0 then 2 else 1 := by
    by_cases h:(n+1)%2=0
    · rw [if_pos h];exact Nat.gcd_eq_right (Nat.dvd_of_mod_eq_zero h)
    · rw [if_neg h,Nat.gcd_comm,Nat.gcd_rec,show (n+1)%2=1 by omega];simp
  have fromC:=Original331905.spanning_trees_square (n+1)
  rw [hg] at fromC
  split_ifs at fromC ⊢ <;> exact_mod_cast fromC

end CycleSubsets

theorem OMA.solution : type_of% @OMA.S_oeis_a331905.main := by
  intro n hn
  exact CycleSubsets.formula n hn
