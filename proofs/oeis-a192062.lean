import OMAStatements.S_oeis_a192062

namespace OMA.S_oeis_a192062.Full
open Polynomial

/-- Consecutive even/odd entries of the two arrays, updated directly by their
original recurrences. Column zero is included. -/
def tPair (j : ℕ) : ℕ → ℤ × ℤ
  | 0 => (0,1)
  | k+1 => let (u,v) := tPair j k; (u+v,v+j*(u+v))

def aPair (j : ℕ) : ℕ → ℤ × ℤ
  | 0 => (2,1)
  | k+1 => let (u,v) := aPair j k; (u+j*v,v+(u+j*v))

def T (n j : ℕ) : ℤ := if n%2=0 then (tPair j (n/2)).1 else (tPair j (n/2)).2
def A (n j : ℕ) : ℤ := if n%2=0 then (aPair j (n/2)).1 else (aPair j (n/2)).2

private theorem evenT (k j : ℕ) : T (2*k) j=(tPair j k).1 := by simp [T]
private theorem oddT (k j : ℕ) : T (2*k+1) j=(tPair j k).2 := by simp [T,show (2*k+1)/2=k by omega]
private theorem evenA (k j : ℕ) : A (2*k) j=(aPair j k).1 := by simp [A]
private theorem oddA (k j : ℕ) : A (2*k+1) j=(aPair j k).2 := by simp [A,show (2*k+1)/2=k by omega]

private lemma a_pos (j k : ℕ) : 0<(aPair j k).1 ∧ 0<(aPair j k).2 := by
  induction k with
  | zero => norm_num [aPair]
  | succ k ih => obtain ⟨hu,hv⟩ := ih;dsimp [aPair];constructor <;> positivity

theorem posA (j n : ℕ) : 0<A n j := by
  unfold A;split <;> first | exact (a_pos ..).1 | exact (a_pos ..).2

private theorem t_zero (k : ℕ) : tPair 0 k=((k:ℤ),1) := by
  induction k with | zero => rfl | succ k ih => simp [tPair,ih]
private theorem a_zero (k : ℕ) : aPair 0 k=(2,(2*k+1:ℤ)) := by
  induction k with | zero => rfl | succ k ih => simp [aPair,ih];ring

private lemma cassini (j k : ℕ) :
    (tPair j k).2^2-(tPair j k).1*(j*(tPair j k).1)-
       j*(tPair j k).1*(tPair j k).2=1 := by
  induction k with
  | zero => simp [tPair]
  | succ k ih =>
    change ((tPair j k).2+j*((tPair j k).1+(tPair j k).2))^2-
        ((tPair j k).1+(tPair j k).2)*(j*((tPair j k).1+(tPair j k).2))-
        j*((tPair j k).1+(tPair j k).2)*((tPair j k).2+j*((tPair j k).1+(tPair j k).2))=1
    linear_combination ih

/-- Both quantities appearing in Ramsey's triangular-number observations.
Multiplication by two avoids a truncated integer quotient. -/
theorem triangular (i j : ℕ) :
    T (2*i+1) j*T (2*i+2) j^2*T (2*i+3) j*j =
      (j*T (2*i+2) j^2)*(j*T (2*i+2) j^2+1) ∧
    T (2*i) j*T (2*i+1) j^2*T (2*i+2) j*j =
      (j*T (2*i) j*T (2*i+2) j)*(j*T (2*i) j*T (2*i+2) j+1) := by
  rw [show 2*i+2=2*(i+1) by omega,show 2*i+3=2*(i+1)+1 by omega,oddT,evenT,oddT,evenT]
  simp only [tPair]
  have h := cassini j i
  constructor
  · linear_combination (norm := ring_nf) (j*((tPair j i).1+(tPair j i).2)^2)*h
  · linear_combination (norm := ring_nf) (j*(tPair j i).1*((tPair j i).1+(tPair j i).2))*h

private def parityScale (x : ℝ) (n : ℕ) : ℝ := if n%2=0 then 1 else x

private lemma power_steps (z x : ℝ) (hz : z^2=x*z+1) (k : ℕ) :
    z^(2*(k+1))=z^(2*k)+x*z^(2*k+1) ∧
    z^(2*(k+1)+1)=z^(2*k+1)+x*z^(2*(k+1)) := by
  constructor
  · rw [show 2*(k+1)=2*k+2 by omega,pow_add,hz,pow_succ];ring
  · rw [show 2*(k+1)+1=(2*k+1)+2 by omega,pow_add,hz,
      show 2*(k+1)=(2*k+1)+1 by omega,pow_succ z (2*k+1)];ring

private theorem binet (j : ℕ) (x a b : ℝ) (hx : x^2=j) (hs : a+b=x) (hp : a*b= -1) (k : ℕ) :
    (a^(2*k)+b^(2*k)=(aPair j k).1) ∧ (a^(2*k+1)+b^(2*k+1)=x*(aPair j k).2) ∧
    (a^(2*k)-b^(2*k)=(a-b)*x*(tPair j k).1) ∧
    (a^(2*k+1)-b^(2*k+1)=(a-b)*(tPair j k).2) := by
  have ha : a^2=x*a+1 := by nlinarith [congrArg (fun v => v*a) hs]
  have hb : b^2=x*b+1 := by nlinarith [congrArg (fun v => v*b) hs]
  induction k with
  | zero => norm_num [aPair,tPair,hs]
  | succ k ih =>
    obtain ⟨ae,ao,te,tod⟩ := ih
    obtain ⟨a1,a2⟩ := power_steps a x ha k
    obtain ⟨b1,b2⟩ := power_steps b x hb k
    have c : a^(2*(k+1))+b^(2*(k+1))=((aPair j k).1:ℝ)+j*(aPair j k).2 := by
      linear_combination (norm := ring_nf) a1+b1+ae+x*ao+(aPair j k).2*hx
    have d : a^(2*(k+1))-b^(2*(k+1))=(a-b)*x*((tPair j k).1+(tPair j k).2) := by
      linear_combination (norm := ring_nf) a1-b1+te+x*tod
    simp only [aPair,tPair,Int.cast_add,Int.cast_mul,Int.cast_natCast]
    refine ⟨c,?_,d,?_⟩
    · linear_combination (norm := ring_nf) a2+b2+ao+x*c
    · linear_combination (norm := ring_nf) a2-b2+tod+x*d+(a-b)*((tPair j k).1+(tPair j k).2)*hx

private lemma odd_scale (x : ℝ) (n p : ℕ) (hp : Odd p) : parityScale x (p*n)=parityScale x n := by
  obtain ⟨k,hk⟩ := hp;unfold parityScale
  rw [Nat.mul_mod,show p%2=1 by omega,one_mul,Nat.mod_mod]

private lemma trace_binet (j : ℕ) (x a b : ℝ) (hx : x^2=j) (hs : a+b=x) (hp : a*b= -1) (n : ℕ) :
    a^n+b^n=parityScale x n*A n j ∧
    a^n-b^n=(a-b)*(if n%2=0 then x else 1)*T n j := by
  obtain ⟨u,v,y,z⟩ := binet j x a b hx hs hp (n/2)
  by_cases he : n%2=0
  · simpa only [show 2*(n/2)=n by omega,parityScale,A,T,if_pos he,one_mul] using And.intro u y
  · simpa only [show 2*(n/2)+1=n by omega,parityScale,A,T,if_neg he,mul_one] using And.intro v z

private lemma roots (j : ℕ) : ∃ x a b : ℝ,x^2=j ∧ a+b=x ∧ a*b= -1 ∧ a≠b ∧
    IsIntegral ℤ a ∧ IsIntegral ℤ b := by
  let x := Real.sqrt j
  let d := Real.sqrt ((j:ℝ)+4)
  let a := (x+d)/2
  let b := (x-d)/2
  have hx : x^2=j := Real.sq_sqrt (by positivity)
  have hd : d^2=(j:ℝ)+4 := Real.sq_sqrt (by positivity)
  have hs : a+b=x := by dsimp [a,b];ring
  have hp : a*b= -1 := by dsimp [a,b];nlinarith
  have hdiff : a≠b := by dsimp [a,b];have hdpos : 0<d := Real.sqrt_pos.mpr (by positivity);linarith
  have integral (v : ℝ) (hv : v^2=x*v+1) : IsIntegral ℤ v := by
    let f : ℤ[X] := X^4-C ((j:ℤ)+2)*X^2+1
    refine ⟨f,?_,?_⟩
    · dsimp [f];monicity!
    · simp [f];push_cast
      linear_combination (norm := ring_nf) (v^2-1+x*v)*hv+v^2*hx
  refine ⟨x,a,b,hx,hs,hp,hdiff,integral a ?_,integral b ?_⟩
  · nlinarith [congrArg (fun v => v*a) hs]
  · nlinarith [congrArg (fun v => v*b) hs]

theorem double (n j : ℕ) : T (2*n) j=T n j*A n j := by
  by_cases hj : j=0
  · subst j;rw [evenT,t_zero];simp only [T,A,t_zero,a_zero];split
    · rename_i he;push_cast;omega
    · rename_i he;push_cast;omega
  obtain ⟨x,a,b,hx,hs,hp,hn,_,_⟩ := roots j
  have hxn : x≠0 := by intro h;rw [h,zero_pow (by decide)] at hx;exact hj (by exact_mod_cast hx.symm)
  have h := trace_binet j x a b hx hs hp n
  have h2 := (binet j x a b hx hs hp n).2.2.1
  have e : (a-b)*x*(T (2*n) j:ℝ)=(a^n-b^n)*(a^n+b^n) := by
    rw [evenT,←h2,show 2*n=n+n by omega,pow_add,pow_add];ring
  rw [h.1,h.2] at e
  have scale : (if n%2=0 then x else 1)*parityScale x n=x := by
    unfold parityScale;split <;> ring
  have eq : (a-b)*x*((T (2*n) j:ℝ)-(T n j:ℝ)*A n j)=0 := by
    linear_combination (norm := ring_nf) e+(a-b)*(T n j:ℝ)*A n j*scale
  have := (mul_eq_zero.mp eq).resolve_left (mul_ne_zero (sub_ne_zero.mpr hn) hxn)
  exact_mod_cast (sub_eq_zero.mp this)

/-- At each listed prime p, the quotient becomes the input to the next step. -/
def Chain (f : ℕ → ℤ) : List ℕ → Prop
  | [] => True
  | p::ps => ∃ g : ℕ → ℤ,(∀ n,f (p*n)=f n*g n) ∧ Chain g ps

private noncomputable def homogeneous (a b : ℝ) (m n : ℕ) : ℝ :=
  b^(n*m.totient)*aeval ((a/b)^n) (cyclotomic m ℤ)

private theorem hom_two (a b : ℝ) (hb : b≠0) (n : ℕ) : homogeneous a b 2 n=a^n+b^n := by
  simp [homogeneous,cyclotomic_two,div_pow,field]

private theorem hom_mul (a b : ℝ) (m n p : ℕ) (hp : p.Prime) (hm : ¬p∣m) :
    homogeneous a b m (p*n)=homogeneous a b m n*homogeneous a b (m*p) n := by
  have h := congrArg (aeval ((a/b)^n)) (cyclotomic_expand_eq_cyclotomic_mul hp hm ℤ)
  simp only [expand_aeval,map_mul] at h
  have tot : (m*p).totient=m.totient*(p-1) :=
    (Nat.totient_mul (hp.coprime_iff_not_dvd.mpr hm).symm).trans (by rw [Nat.totient_prime hp])
  have index : p*n*m.totient=n*m.totient+n*(m*p).totient := by
    rw [tot];have hh : p=(p-1)+1 := by have := hp.pos;omega
    conv_lhs => lhs;lhs;rw [hh]
    ring
  unfold homogeneous
  rw [index,pow_add,show (a/b)^(p*n)=((a/b)^n)^p by rw [←pow_mul,Nat.mul_comm n p],h];ring

private theorem hom_integral (a b : ℝ) (h : a*b= -1) (ha : IsIntegral ℤ a) (hb : IsIntegral ℤ b)
    (m n : ℕ) : IsIntegral ℤ (homogeneous a b m n) := by
  have bn : b≠0 := by intro hh;rw [hh,mul_zero] at h;norm_num at h
  have quot : a/b= -(a*a) := (div_eq_iff bn).mpr (by linear_combination (norm := ring_nf) a*h)
  apply (hb.pow _).mul
  rw [quot]
  exact adjoin_le_integralClosure (((ha.mul ha).neg).pow n) ((cyclotomic m ℤ).aeval_mem_adjoin_singleton ℤ _)

private lemma int_ratio (z : ℝ) (hz : IsIntegral ℤ z) (v u : ℤ) (hu : u≠0) (h : (v:ℝ)=u*z) :
    ∃ q : ℤ,(q:ℝ)=z := by
  let q : ℚ := (v:ℚ)/u
  have ru : (u:ℝ)≠0 := by exact_mod_cast hu
  have qr : (q:ℝ)=z := by dsimp [q];push_cast;apply (div_eq_iff ru).mpr;simpa [mul_comm] using h
  have hr : IsIntegral ℤ (algebraMap ℚ ℝ q) := by change IsIntegral ℤ (q:ℝ);rwa [qr]
  have hq : IsIntegral ℤ q := (isIntegral_algebraMap_iff (algebraMap ℚ ℝ).injective).mp hr
  obtain ⟨w,hw⟩ := UniqueFactorizationMonoid.integer_of_integral hq
  use w;rw [←qr];exact_mod_cast hw

private theorem one_chain (ps : List ℕ) : Chain (fun _ => 1) ps := by
  induction ps with | nil => trivial | cons p ps ih => exact ⟨_,(fun _ => by norm_num),ih⟩

private theorem grow (a b : ℝ) (hab : a*b= -1) (ha : IsIntegral ℤ a) (hb : IsIntegral ℤ b)
    (ps : List ℕ) (nodup : ps.Nodup) (m : ℕ) (ok : ∀ p∈ps,p.Prime ∧ ¬p∣m)
    (f : ℕ → ℤ) (hf : ∀ n,f n≠0) (s : ℕ → ℝ) (hs : ∀ n,s n≠0)
    (inv : ∀ p∈ps,∀ n,s (p*n)=s n) (rep : ∀ n,homogeneous a b m n=(f n:ℝ)*s n) :
    Chain f ps := by
  induction ps generalizing m f s with
  | nil => trivial
  | cons p ps ih =>
    have ⟨hp,hm⟩ := ok p List.mem_cons_self
    have ratio (n : ℕ) : (f (p*n):ℝ)=f n*homogeneous a b (m*p) n := by
      apply mul_right_cancel₀ (hs n)
      rw [←inv p List.mem_cons_self n,←rep,hom_mul a b m n p hp hm,rep,inv p List.mem_cons_self n]
      ring
    choose g hg using fun n => int_ratio _ (hom_integral a b hab ha hb _ _) _ _ (hf n) (ratio n)
    have times (n : ℕ) : f (p*n)=f n*g n := by
      have hn := ratio n;rw [←hg n] at hn;exact_mod_cast hn
    have gn (n : ℕ) : g n≠0 := by intro hz;have h := times n;rw [hz,mul_zero] at h;exact hf _ h
    refine ⟨g,times,ih (List.nodup_cons.mp nodup).2 (m*p) ?_ g gn (fun _ => 1)
      (by simp) (by simp) (fun n => by simpa using (hg n).symm)⟩
    intro q hq
    have ⟨hqprime,hqm⟩ := ok q (List.mem_cons_of_mem _ hq)
    refine ⟨hqprime,fun h => (hqprime.dvd_mul.mp h).elim hqm ?_⟩
    intro eq;have same : q=p := (Nat.prime_dvd_prime_iff_eq hqprime hp).mp eq
    exact (List.nodup_cons.mp nodup).1 (same ▸ hq)

private theorem zero_chain (ps : List ℕ) (odds : ∀ p∈ps,Odd p) : Chain (fun n => A n 0) ps := by
  cases ps with
  | nil => trivial
  | cons p ps =>
    let f (n : ℕ) : ℤ := if n%2=0 then 1 else p
    have same (q n : ℕ) (hq : Odd q) : (q*n)%2=n%2 := by
      obtain ⟨v,hv⟩ := hq;rw [Nat.mul_mod,show q%2=1 by omega,one_mul,Nat.mod_mod]
    have times (n : ℕ) : A (p*n) 0=A n 0*f n := by
      simp only [A,a_zero,f,same p n (odds _ List.mem_cons_self)]
      by_cases h : n%2=0
      · simp [h]
      · rw [if_neg h,if_neg h,if_neg h]
        have hn : 2*(n/2)+1=n := by omega
        have hh : 2*((p*n)/2)+1=p*n := by have := same p n (odds _ List.mem_cons_self);omega
        exact_mod_cast hh.trans (by rw [hn,Nat.mul_comm])
    refine ⟨f,times,?_⟩
    cases ps with
    | nil => trivial
    | cons q qs =>
      exact ⟨fun _ => 1,(fun n => by simp [f,same q n (odds _ (by simp))]),one_chain qs⟩

/-- Every finite list of distinct odd primes extends the quotient chain.
In particular the successive primes 3,5,7,11,13,17 can be continued for
as many stages as desired. -/
theorem prime_chain (j : ℕ) (ps : List ℕ) (nodup : ps.Nodup)
    (primes : ∀ p∈ps,p.Prime ∧ Odd p) : Chain (fun n => A n j) ps := by
  by_cases h : j=0
  · subst j;exact zero_chain ps (fun p hp => (primes p hp).2)
  obtain ⟨x,a,b,hx,hs,hab,_,ha,hb⟩ := roots j
  have xn : x≠0 := by intro hz;rw [hz,zero_pow (by decide)] at hx;exact h (by exact_mod_cast hx.symm)
  have bn : b≠0 := by intro hz;rw [hz,mul_zero] at hab;norm_num at hab
  apply grow a b hab ha hb ps nodup 2 _ _ (fun n => (posA j n).ne') (parityScale x)
  · intro n;unfold parityScale;split <;> first | exact one_ne_zero | exact xn
  · intro p hp n;exact odd_scale _ _ _ (primes _ hp).2
  · intro n;rw [hom_two a b bn];simpa only [mul_comm] using (trace_binet j x a b hx hs hab n).1
  · intro p hp;obtain ⟨pr,odd⟩ := primes _ hp;refine ⟨pr,?_⟩
    intro dvd;have eq := (Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp dvd
    rw [eq] at odd;exact (by decide : ¬Odd 2) odd

theorem ramsey (j : ℕ) (ps : List ℕ) (nd : ps.Nodup) (h : ∀ p∈ps,p.Prime ∧ Odd p) :
    Chain (fun n => T n j) (2::ps) :=
  ⟨fun n => A n j,fun n => double n j,prime_chain j ps nd h⟩

/-- Compute each successive quotient from its predecessor. -/
def quotientRow (f : ℕ → ℤ) (p n : ℕ) : ℤ := f (p*n)/f n

def level (j : ℕ) (pr : ℕ → ℕ) (k : ℕ) : ℕ → ℤ :=
  ((List.range k).map pr).foldl quotientRow (fun n => A n j)

private theorem last_quot (l : List ℕ) (p : ℕ) (f : ℕ → ℤ) (hn : ∀ n,f n≠0)
    (hc : Chain f (l++[p])) (n : ℕ) :
    (l.foldl quotientRow f) (p*n)=
      (l.foldl quotientRow f) n*quotientRow (l.foldl quotientRow f) p n := by
  induction l generalizing f with
  | nil =>
    obtain ⟨g,h,_⟩ := hc
    change f (p*n)=f n*(f (p*n)/f n)
    rw [h,Int.mul_ediv_cancel_left _ (hn n)]
  | cons q l ih =>
    obtain ⟨g,h,rest⟩ := hc
    have e : quotientRow f q=g := by funext k;rw [quotientRow,h,Int.mul_ediv_cancel_left _ (hn k)]
    rw [List.foldl_cons,e]
    apply ih g _ rest
    intro i hi;have hh := h i;rw [hi,mul_zero] at hh;exact hn _ hh

/-- One compatible infinite tower, for any injective enumeration of odd
primes. Level zero is exactly A191971, the doubling factor for A192062. -/
theorem infinite_chain (j : ℕ) (pr : ℕ → ℕ) (inj : Function.Injective pr)
    (hp : ∀ i,(pr i).Prime ∧ Odd (pr i)) (k n : ℕ) :
    level j pr k (pr k*n)=level j pr k n*level j pr (k+1) n := by
  let l := (List.range k).map pr
  have eq : (List.range (k+1)).map pr=l++[pr k] := by simp [List.range_succ,l]
  have nd : (l++[pr k]).Nodup := eq ▸ (List.nodup_range.map inj)
  have hh : Chain (fun n => A n j) (l++[pr k]) := by
    apply prime_chain _ _ nd
    intro p h;rw [←eq,List.mem_map] at h;obtain ⟨i,_,rfl⟩ := h;exact hp i
  simpa only [level,eq,List.foldl_append,List.foldl_cons,List.foldl_nil] using
    last_quot l (pr k) (fun n => A n j) (fun n => (posA j n).ne') hh n

end OMA.S_oeis_a192062.Full
namespace OMA.S_oeis_a192062
namespace Bridge
private theorem tp (j k : ℕ) :
    (tPair j k).1 = (Full.tPair j k).1 ∧ (tPair j k).2 = (Full.tPair j k).2 := by
  induction k with
  | zero => simp [tPair,Full.tPair]
  | succ k ih => simp only [tPair,Full.tPair,Nat.cast_add,Nat.cast_mul,ih.1,ih.2];constructor <;> trivial
private theorem ap (j k : ℕ) :
    (aPair j k).1 = (Full.aPair j k).1 ∧ (aPair j k).2 = (Full.aPair j k).2 := by
  induction k with
  | zero => simp [aPair,Full.aPair]
  | succ k ih => simp only [aPair,Full.aPair,Nat.cast_add,Nat.cast_mul,Nat.cast_one,ih.1,ih.2];constructor <;> first | trivial | ring
private theorem hT (n j : ℕ) : (T n j:ℤ)=Full.T n j := by
  unfold T Full.T;split <;> first | apply (tp ..).1 | apply (tp ..).2
private theorem hA (n j : ℕ) : (A n j:ℤ)=Full.A n j := by
  unfold A Full.A;split <;> first | apply (ap ..).1 | apply (ap ..).2
private noncomputable def pr (k : ℕ) := Nat.nth Nat.Prime (k+1)
private theorem pmono : StrictMono pr :=
  (Nat.nth_strictMono Nat.infinite_setOfPred_prime).comp (fun _ _ h => Nat.succ_lt_succ h)
private theorem hp (k : ℕ) : (pr k).Prime ∧ Odd (pr k) := by
  have h := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (k+1)
  have e := Nat.nth_strictMono Nat.infinite_setOfPred_prime (show 0<k+1 by omega)
  rw [Nat.nth_prime_zero_eq_two] at e
  exact ⟨h,h.odd_of_ne_two e.ne'⟩
private theorem nonzero (j r : ℕ) : ∀ n,Full.level j pr r n≠0 := by
  induction r with
  | zero => exact fun n => (Full.posA j n).ne'
  | succ r ih =>
    intro n hn
    have e := Full.infinite_chain j pr pmono.injective hp r n
    rw [hn,mul_zero] at e;exact ih _ e
theorem witness (j r : ℕ) : ∀ n,stage r n j=(Full.level j pr r n:ℚ) := by
  induction r with
  | zero =>
    intro n;change (A n j:ℚ)=(Full.A n j:ℚ)
    exact_mod_cast hA n j
  | succ r ih =>
    intro n;rw [stage,ih,ih]
    apply (div_eq_iff (by exact_mod_cast nonzero j r n)).mpr
    exact_mod_cast (Full.infinite_chain j pr pmono.injective hp r n).trans (mul_comm ..)
theorem result : type_of% @main := by
  refine ⟨?_,fun r n j => ⟨_,witness j r n⟩,?_,?_⟩
  · intro n j;apply Int.ofNat_inj.mp
    push_cast;rw [hT,hA,hT,Full.double,mul_comm]
  · intro i j hi
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i≠0)
    apply Int.ofNat_inj.mp;push_cast;simp only [hT]
    rw [show 2*(i+1)-1=2*i+1 by omega,show 2*(i+1)=2*i+2 by omega,
      show 2*i+2+1=2*i+3 by omega]
    linear_combination (Full.triangular i j).1
  · intro i j;apply Int.ofNat_inj.mp;push_cast;simp only [hT]
    linear_combination (Full.triangular i j).2
end Bridge
end OMA.S_oeis_a192062

theorem OMA.solution : type_of% @OMA.S_oeis_a192062.main := OMA.S_oeis_a192062.Bridge.result
