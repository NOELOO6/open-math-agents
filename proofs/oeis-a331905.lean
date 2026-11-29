import OMAStatements.S_oeis_a331905

namespace OMA.S_oeis_a331905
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


end OMA.S_oeis_a331905

open OMA.S_oeis_a331905 in
theorem OMA.solution : type_of% @OMA.S_oeis_a331905.main :=
  ⟨⟨b,factor_gf⟩,fun c hc N _ => tree_formula c hc N⟩
