import OMAReductions.R_oeis_a086753_R1

/-!
# Distinct coefficients in a slice of Pascal's tetrahedron (A086753)

Vladimir Reshetnikov proposed the asymptotic in 2021. The registered
statement is by Sudharsan Rajendiran. The prime-gap obstruction and
factorial collision identity appear in perturbedmuffin’s LeftToSolve notes.
The proof combines a bound on both factorial shifts, uniqueness at fixed
shifts, and Watt’s short-interval theorem (Acta Arithmetica 72, 1995,
Theorem 1). `PrimeCoverage` states the analytic input explicitly.
-/

namespace TrinomialCollisionStep
abbrev Triple := ℕ × ℕ × ℕ
def prod (t : Triple) := t.1.factorial * t.2.1.factorial * t.2.2.factorial

def triples (n : ℕ) : Finset Triple :=
  ((Finset.range (n+1)) ×ˢ ((Finset.range (n+1)) ×ˢ Finset.range (n+1))).filter
    (fun t => t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ t.1+t.2.1+t.2.2=n)

@[simp] theorem mem_triples {t : Triple} {n : ℕ} : t ∈ triples n ↔
    t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ t.1+t.2.1+t.2.2=n := by
  simp only [triples, Finset.mem_filter,Finset.mem_product,Finset.mem_range]
  omega

noncomputable def lost (n : ℕ) : Finset Triple := by
  classical
  exact (triples n).filter (fun t => ∃ u ∈ triples n, t.2.2 < u.2.2 ∧ prod t = prod u)

@[simp] theorem mem_lost {t : Triple} {n : ℕ} : t ∈ lost n ↔
    t ∈ triples n ∧ ∃ u ∈ triples n, t.2.2 < u.2.2 ∧ prod t = prod u := by
  classical
  exact Finset.mem_filter
end TrinomialCollisionStep

namespace TrinomialCollisionStep
open Finset

private def shift (t : Triple) : Triple := (t.1+1,t.2.1+1,t.2.2+1)

private def edge (m y : ℕ) : Triple := (0,y,m-y)

theorem triple_count_three (n : ℕ) :
    (triples (n+3)).card = (triples n).card + (n+3)/2+1 := by
  let m := n+3
  have union : triples (n+3) = ((triples n).image shift) ∪
      ((range (m/2+1)).image (edge m)) := by
    ext t
    obtain ⟨x,y,z⟩ := t
    simp only [mem_triples,mem_union,mem_image,mem_range]
    constructor
    · rintro ⟨hxy,hyz,hs⟩
      by_cases hx : x=0
      · right
        refine ⟨y,?_,?_⟩
        · omega
        · subst x
          have hz : m-y=z := by dsimp [m]; omega
          simp only [edge,hz]
      · left
        exact ⟨(x-1,y-1,z-1),⟨by dsimp;omega,by dsimp;omega,by dsimp;omega⟩,
          by simp only [shift,Prod.mk.injEq];omega⟩
    · rintro (⟨⟨x',y',z'⟩,⟨h1,h2,h3⟩,e⟩|⟨j,hj,e⟩)
      · dsimp only at h1 h2 h3
        simp [shift] at e
        obtain ⟨rfl,rfl,rfl⟩:=e
        exact ⟨by omega,by omega,by omega⟩
      · simp [edge] at e
        obtain ⟨rfl,rfl,rfl⟩:=e
        exact ⟨by omega,by omega,by omega⟩
  have disj : Disjoint ((triples n).image shift) ((range (m/2+1)).image (edge m)) := by
    refine Finset.disjoint_left.mpr ?_
    rintro t h1 h2
    obtain ⟨u,_,rfl⟩ := mem_image.mp h1
    obtain ⟨j,_,he⟩ := mem_image.mp h2
    have := congrArg Prod.fst he
    simp [shift,edge] at this
  have inj1 : Function.Injective shift := by
    rintro ⟨a,b,c⟩ ⟨d,e,f⟩ h
    simpa [shift] using h
  have inj2 : Function.Injective (edge m) := by
    intro a b h
    exact congrArg (fun t : Triple => t.2.1) h
  rw [union,card_union_of_disjoint disj,card_image_of_injective _ inj1,card_image_of_injective _ inj2,card_range]
  omega

theorem triple_count_six (n : ℕ) : (triples (n+6)).card = (triples n).card+n+6 := by
  rw [show n+6=n+3+3 by omega,triple_count_three (n+3),triple_count_three n]
  omega

theorem triple_bounds (n : ℕ) :
    n^2+6*n ≤ 12*(triples n).card ∧ 12*(triples n).card ≤ n^2+6*n+12 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 6
    · interval_cases n <;> decide
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 6≤n)
      rw [Nat.add_comm 6 k,triple_count_six]
      have h := ih k (by omega)
      constructor <;> nlinarith [h.1,h.2]

end TrinomialCollisionStep

namespace TrinomialCollisionStep
open Finset OMA.S_oeis_a086753

def value (n : ℕ) (t : Triple) := n.factorial / prod t

private theorem prod_dvd {t : Triple} (h : t ∈ triples n) : prod t ∣ n.factorial := by
  obtain ⟨x,y,z⟩ := t
  obtain ⟨_,_,rfl⟩ := mem_triples.mp h
  exact (Nat.mul_dvd_mul_right (Nat.factorial_mul_factorial_dvd_factorial_add x y) z.factorial).trans
    (Nat.factorial_mul_factorial_dvd_factorial_add (x+y) z)

private theorem prod_eq {n : ℕ} {t u : Triple} (ht : t ∈ triples n) (hu : u ∈ triples n)
    (h : value n t = value n u) : prod t = prod u := by
  have a := Nat.div_mul_cancel (prod_dvd ht)
  have b := Nat.div_mul_cancel (prod_dvd hu)
  change value n t * prod t = _ at a
  change value n u * prod u = _ at b
  have pos : 0 < value n u := by
    by_contra! h0
    rw [show value n u=0 by omega,Nat.zero_mul] at b
    exact (Nat.factorial_pos n).ne' b.symm
  exact Nat.eq_of_mul_eq_mul_left pos (by rw [←h,a,h,b])

private theorem sorted_exists (x y z : ℕ) : ∃ t ∈ triples (x+y+z),
    prod t=x.factorial*y.factorial*z.factorial := by
  have make (i j k : ℕ) (h₁ : i≤j) (h₂ : j≤k) (hs : i+j+k=x+y+z)
      (hp : i.factorial*j.factorial*k.factorial=x.factorial*y.factorial*z.factorial) :
      ∃ t ∈ triples (x+y+z), prod t=x.factorial*y.factorial*z.factorial :=
    ⟨(i,j,k),mem_triples.mpr ⟨h₁,h₂,hs⟩,hp⟩
  rcases le_total x y with h|h
  · rcases le_total y z with a|a
    · exact make x y z h a rfl rfl
    · rcases le_total x z with b|b
      · exact make x z y b a (by omega) (by ring)
      · exact make z x y b h (by omega) (by ring)
  · rcases le_total x z with a|a
    · exact make y x z h a (by omega) (by ring)
    · rcases le_total y z with b|b
      · exact make y z x b a (by omega) (by ring)
      · exact make z y x b h (by omega) (by ring)

theorem a_image (n : ℕ) : a n = ((triples n).image (value n)).card := by
  unfold a
  congr 1
  ext v
  simp only [mem_image,mem_filter,mem_product,mem_range]
  constructor
  · rintro ⟨⟨x,y⟩,⟨_,h⟩,rfl⟩
    dsimp only at h
    let z := n-x-y
    have e : x+y+z=n := by dsimp [z];omega
    obtain ⟨t,ht,hp⟩ := sorted_exists x y z
    exact ⟨t,e ▸ ht,by simp only [value,hp,trinom,z]⟩
  · rintro ⟨⟨x,y,z⟩,ht,rfl⟩
    obtain ⟨_,_,h⟩ := mem_triples.mp ht
    dsimp only at h
    exact ⟨(x,y),⟨⟨by dsimp;omega,by dsimp;omega⟩,by dsimp;omega⟩,
      by simp [trinom,value,prod,show n-x-y=z by omega]⟩

theorem upper (n : ℕ) : a n ≤ (triples n).card := by
  rw [a_image]
  exact card_image_le

private theorem balance (x y k : ℕ) (h : x≤y) :
    (x+k).factorial*y.factorial ≤ x.factorial*(y+k).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ x k,Nat.add_succ y k,Nat.factorial_succ (x+k),Nat.factorial_succ (y+k)]
    calc
      _ = (x+k+1)*((x+k).factorial*y.factorial) := by ring
      _ ≤ (y+k+1)*(x.factorial*(y+k).factorial) :=
        Nat.mul_le_mul (by omega) ih
      _ = _ := by ring

private theorem balance_lt (x y k : ℕ) (h : x<y) :
    (x+k+1).factorial*y.factorial < x.factorial*(y+k+1).factorial := by
  simp only [Nat.factorial_succ]
  calc
    _ = (x+k+1)*((x+k).factorial*y.factorial) := by ring
    _ ≤ (x+k+1)*(x.factorial*(y+k).factorial) :=
      Nat.mul_le_mul_left _ (balance x y k h.le)
    _ < (y+k+1)*(x.factorial*(y+k).factorial) :=
      Nat.mul_lt_mul_of_pos_right (by omega) (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
    _ = _ := by ring

private theorem first_not_lt (x y u v : ℕ) (hs : x+y=u+v) (hsort : u≤v)
    (he : x.factorial*y.factorial=u.factorial*v.factorial) : ¬x<u := by
  intro hx
  let d:=u-x-1
  have hu : x+d+1=u := by dsimp [d];omega
  have hy : v+d+1=y := by omega
  have hh:=balance_lt x v d (by omega)
  rw [hu,hy,he] at hh
  omega

private theorem same_top {n : ℕ} {t u : Triple} (ht : t∈triples n) (hu : u∈triples n)
    (hz : t.2.2=u.2.2) (h : prod t=prod u) : t=u := by
  obtain ⟨x,y,z⟩:=t
  obtain ⟨a,b,c⟩:=u
  change z=c at hz
  subst c
  obtain ⟨xy,_,st⟩:=mem_triples.mp ht
  obtain ⟨ab,_,su⟩:=mem_triples.mp hu
  dsimp only at xy ab st su
  change x.factorial*y.factorial*z.factorial=a.factorial*b.factorial*z.factorial at h
  have eq := Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos z) h
  have ha:=first_not_lt x y a b (by omega) ab eq
  have hb:=first_not_lt a b x y (by omega) xy eq.symm
  have xa : x=a := by omega
  have yb : y=b := by omega
  subst a;subst b;rfl

theorem deficit (n : ℕ) : (triples n).card ≤ a n+(lost n).card := by
  classical
  let kept := triples n \ lost n
  have dis : lost n ⊆ triples n := fun _ h => (mem_lost.mp h).1
  have total : kept.card+(lost n).card=(triples n).card := card_sdiff_add_card_eq_card dis
  have inj : Set.InjOn (value n) kept := by
    intro t ht u hu e
    obtain ⟨hm,hn⟩:=mem_sdiff.mp ht
    obtain ⟨um,un⟩:=mem_sdiff.mp hu
    have hp:=prod_eq hm um e
    rcases lt_trichotomy t.2.2 u.2.2 with h|h|h
    · exact False.elim (hn (mem_lost.mpr ⟨hm,u,um,h,hp⟩))
    · exact same_top hm um h hp
    · exact False.elim (un (mem_lost.mpr ⟨um,t,hm,h,hp.symm⟩))
  have ck : kept.card ≤ a n := by
    rw [a_image,←card_image_of_injOn inj]
    exact card_le_card (image_subset_image (sdiff_subset : kept ⊆ triples n))
  omega
end TrinomialCollisionStep

namespace TrinomialCollisionStep
open Nat Finset

def rise (a k : ℕ) := (a+1).ascFactorial k

theorem rise_pos (a k : ℕ) : 0 < rise a k := by
  induction k with
  | zero => simp [rise]
  | succ k ih =>
    unfold rise at *
    rw [Nat.ascFactorial_succ]
    positivity

theorem rise_mono (k : ℕ) : Monotone (fun a => rise a k) :=
  fun _ _ h => Nat.ascFactorial_le k (by omega)

theorem rise_strict {k : ℕ} (hk : 0 < k) : StrictMono (fun a => rise a k) := by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hk.ne'
  intro a b hab
  change (a+1).ascFactorial (k+1) < (b+1).ascFactorial (k+1)
  rw [Nat.ascFactorial_succ,Nat.ascFactorial_succ]
  exact Nat.mul_lt_mul_of_lt_of_le (by omega) (rise_mono k hab.le) (rise_pos b k)

theorem fact_plus (a k : ℕ) : (a+k).factorial = a.factorial * rise a k :=
  (Nat.factorial_mul_ascFactorial a k).symm

private theorem move {a b k : ℕ} (h : a≤b) :
    (a+k).factorial*b.factorial ≤ a.factorial*(b+k).factorial := by
  rw [fact_plus a k, fact_plus b k]
  have m := Nat.mul_le_mul_left (a.factorial*b.factorial) (rise_mono k h)
  simpa only [mul_assoc,mul_left_comm,mul_comm] using m

private theorem move_lt {a b k : ℕ} (h : a<b) (hk : 0<k) :
    (a+k).factorial*b.factorial < a.factorial*(b+k).factorial := by
  rw [fact_plus a k, fact_plus b k]
  have m := Nat.mul_lt_mul_of_pos_left (rise_strict hk h) (Nat.mul_pos a.factorial_pos b.factorial_pos)
  simpa only [mul_assoc,mul_left_comm,mul_comm] using m

/-- A larger top forces a larger minimum in two distinct triples of the same weight. -/
theorem min_lt_of_collision {x y z X Y Z : ℕ}
    (xy : x≤y) (yz : y≤z) (sz : z<Z) (sum : x+y+z=X+Y+Z)
    (eq : prod (x,y,z)=prod (X,Y,Z)) : x<X := by
  by_contra! hx
  obtain ⟨d,xd⟩:=Nat.exists_eq_add_of_le hx
  subst x
  change (X+d).factorial*y.factorial*z.factorial=X.factorial*Y.factorial*Z.factorial at eq
  by_cases hY : Y≤y
  · obtain ⟨e,ye⟩:=Nat.exists_eq_add_of_le hY
    subst y
    have hz : Z=(z+d)+e := by omega
    subst Z
    have m₁ := move (a:=X) (b:=z) (k:=d) (by omega)
    have m₂ := move (a:=Y) (b:=z+d) (k:=e) (by omega)
    by_cases hd : d=0
    · subst d
      simp only [Nat.add_zero] at *
      have m:=move_lt (a:=Y) (b:=z) (k:=e) (by omega) (by omega)
      rw [mul_assoc,mul_assoc] at eq
      exact (Nat.ne_of_lt m) (Nat.eq_of_mul_eq_mul_left X.factorial_pos eq)
    · have m:=move_lt (a:=X) (b:=z) (k:=d) (by omega) (by omega)
      have a:=Nat.mul_lt_mul_of_pos_left m (Y+e).factorial_pos
      have b:=Nat.mul_le_mul_left X.factorial m₂
      have : (X+d).factorial*(Y+e).factorial*z.factorial <
          X.factorial*Y.factorial*((z+d)+e).factorial := by
        calc _ = (Y+e).factorial*((X+d).factorial*z.factorial) := by ring
             _ < (Y+e).factorial*(X.factorial*(z+d).factorial) := a
             _ = X.factorial*((Y+e).factorial*(z+d).factorial) := by ring
             _ ≤ X.factorial*(Y.factorial*((z+d)+e).factorial) := b
             _ = _ := by ring
      omega
  · obtain ⟨e,ye⟩:=Nat.exists_eq_add_of_le (Nat.le_of_lt (by omega : y<Y))
    obtain ⟨s,zs⟩:=Nat.exists_eq_add_of_le sz.le
    subst Y;subst Z
    have de : d=s+e := by omega
    subst d
    have h₁:=move (a:=X+s) (b:=y) (k:=e) (by omega)
    have h₂:=move_lt (a:=X) (b:=z) (k:=s) (by omega) (by omega)
    have : (X+(s+e)).factorial*y.factorial*z.factorial <
        X.factorial*(y+e).factorial*(z+s).factorial := by
      calc _ = ((X+s+e).factorial*y.factorial)*z.factorial := by rw [Nat.add_assoc]
           _ ≤ ((X+s).factorial*(y+e).factorial)*z.factorial := Nat.mul_le_mul_right _ h₁
           _ = (y+e).factorial*((X+s).factorial*z.factorial) := by ring
           _ < (y+e).factorial*(X.factorial*(z+s).factorial) := Nat.mul_lt_mul_of_pos_left h₂ (y+e).factorial_pos
           _ = _ := by ring
    omega

theorem shifts {x Y z r s : ℕ} (eq : prod (x,Y+r+s,z) = prod (x+r,Y,z+s)) :
    rise x r * rise z s = rise Y r * rise (Y+r) s := by
  change x.factorial*(Y+r+s).factorial*z.factorial = (x+r).factorial*Y.factorial*(z+s).factorial at eq
  rw [fact_plus (Y+r) s,fact_plus Y r,fact_plus x r,fact_plus z s] at eq
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.mul_pos x.factorial_pos Y.factorial_pos) z.factorial_pos)
  simpa only [mul_assoc,mul_left_comm,mul_comm] using eq.symm

/-- The three parameters top, minimum shift and maximum shift determine a collision. -/
theorem shifts_pin {x y z X Y r s n : ℕ} (hr : 0<r)
    (h : x+(y+r+s)+z=n) (h' : X+(Y+r+s)+z=n)
    (a : prod (x,y+r+s,z)=prod (x+r,y,z+s))
    (b : prod (X,Y+r+s,z)=prod (X+r,Y,z+s)) : x=X := by
  have imp (v w u t : ℕ) (vw : v<w) (tu : t≤u)
      (a : rise v r*rise z s=rise u r*rise (u+r) s)
      (b : rise w r*rise z s=rise t r*rise (t+r) s) : False := by
    have l:=Nat.mul_lt_mul_of_pos_right (rise_strict hr vw) (rise_pos z s)
    rw [a,b] at l
    exact (not_lt_of_ge (Nat.mul_le_mul (rise_mono r tu) (rise_mono s (by omega)))) l
  rcases lt_trichotomy x X with l|l|l
  · exact (imp x X y Y l (by omega) (shifts a) (shifts b)).elim
  · exact l
  · exact (imp X x Y y l (by omega) (shifts b) (shifts a)).elim

theorem no_prime {x y z X Y Z p : ℕ} (hp : p.Prime) (xy : x≤y) (yz : y≤z)
    (zp : z<p) (pZ : p≤Z) (eq : prod (x,y,z)=prod (X,Y,Z)) : False := by
  have dv : p ∣ prod (X,Y,Z) := dvd_mul_of_dvd_right (Nat.dvd_factorial hp.pos pZ) _
  rw [←eq] at dv
  change p ∣ x.factorial*y.factorial*z.factorial at dv
  rcases hp.dvd_mul.mp dv with d|d
  · rcases hp.dvd_mul.mp d with d|d
    · have:=hp.dvd_factorial.mp d;omega
    · have:=hp.dvd_factorial.mp d;omega
  · have:=hp.dvd_factorial.mp d;omega

end TrinomialCollisionStep

namespace TrinomialCollisionStep

/-- Multiply coordinatewise inequalities for two rising factorials. -/
private theorem scale_rise {d : ℝ} (hd : 0≤d) {u v k : ℕ}
    (h : ∀ i<k, d*((u:ℝ)+1+i) ≤ (v:ℝ)+1+i) :
    d^k*(rise u k:ℝ) ≤ (rise v k:ℝ) := by
  induction k with
  | zero => simp [rise]
  | succ k ih =>
    have h₀:=ih (fun i hi=>h i (by omega))
    have h₁:=h k (by omega)
    have v₀: 0≤d^k*(rise u k:ℝ) := by positivity
    have v₁: 0≤(v:ℝ)+1+k := by positivity
    have m:=mul_le_mul h₁ h₀ v₀ v₁
    simp only [rise,Nat.ascFactorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ]
    unfold rise at m
    calc _ = d*((u:ℝ)+1+k)*(d^k*((u+1).ascFactorial k:ℝ)) := by ring
         _ ≤ _ := m

/-- For each fixed distance from the diagonal the small coordinate moves by at
most a constant times the top-coordinate shift. -/
theorem shift_bound (D : ℕ) (hD : 0<D) : ∃ K : ℕ, ∀ x Y z r s n : ℕ,
    x+r≤Y → Y+r+s≤z → x+(Y+r+s)+z=n →
    n≤D*(Y+r+s-x) → 2*D*s≤n →
    prod (x,Y+r+s,z)=prod (x+r,Y,z+s) → r≤K*s := by
  let c : ℝ := 1+1/(4*(D:ℝ))
  have Dc : (0:ℝ)<D := by exact_mod_cast hD
  have c1 : 1<c := by exact lt_add_of_pos_right 1 (by positivity)
  obtain ⟨K,hK⟩:=pow_unbounded_of_one_lt (2*(D:ℝ)) c1
  refine ⟨K,?_⟩
  intro x Y z r s n xy yz nsum diag top eq
  have sub : (Y+r+s-x:ℕ)+x=Y+r+s := by omega
  have gapN : n≤D*(2*(Y-x)+s) := by
    have e : Y+r+s-x≤2*(Y-x)+s := by omega
    exact diag.trans (Nat.mul_le_mul_left _ e)
  have Yx : x≤Y := by omega
  have diff : (Y-x:ℕ)+x=Y := by omega
  have gapR : (n:ℝ)≤(D:ℝ)*(2*((Y:ℝ)-x)+s) := by
    have hh : (n:ℝ)≤(D:ℝ)*(2*((Y-x:ℕ):ℝ)+s) := by exact_mod_cast gapN
    simpa only [Nat.cast_sub Yx] using hh
  have topR : 2*(D:ℝ)*s≤(n:ℝ) := by exact_mod_cast top
  have dr : (n:ℝ) ≤ 4*(D:ℝ)*((Y:ℝ)-x) := by linarith [gapR,topR]
  have l : c^r*(rise x r:ℝ) ≤ (rise Y r:ℝ) := by
    apply scale_rise (by positivity : 0≤c)
    intro i hi
    have xn : x+1+i≤n := by omega
    have xr : (x:ℝ)+1+i≤(n:ℝ) := by exact_mod_cast xn
    dsimp [c]
    rw [add_mul,one_mul,one_div,inv_mul_eq_div]
    have hq := (div_le_iff₀ (by positivity : (0:ℝ)<4*(D:ℝ))).mpr
      (show (x:ℝ)+1+i ≤ ((Y:ℝ)-x)*(4*(D:ℝ)) by linarith)
    linarith
  have m : ((2*(D:ℝ))⁻¹)^s*(rise z s:ℝ) ≤ (rise (Y+r) s:ℝ) := by
    apply scale_rise (by positivity)
    intro i hi
    have zn : z+1+i≤n := by omega
    have zr : (z:ℝ)+1+i≤(n:ℝ) := by exact_mod_cast zn
    have d0 : Y+r+s-x≤Y+r+s := by omega
    have d1 := diag.trans (Nat.mul_le_mul_left D d0)
    have d2 : (n:ℝ)≤(D:ℝ)*(Y+r+s) := by exact_mod_cast d1
    have dn : (n:ℝ)≤2*(D:ℝ)*(Y+r) := by linarith [d2,topR]
    rw [inv_mul_eq_div]
    push_cast
    apply (div_le_iff₀ (by positivity : (0:ℝ)<2*(D:ℝ))).mpr
    calc (z:ℝ)+1+i ≤ n := zr
      _ ≤ 2*D*(Y+r) := dn
      _ ≤ _ := by nlinarith [mul_nonneg (by positivity : 0≤(i:ℝ)) Dc.le]
  have id : (rise x r:ℝ)*(rise z s:ℝ) = (rise Y r:ℝ)*(rise (Y+r) s:ℝ) := by exact_mod_cast shifts eq
  have posx : (0:ℝ)<rise x r := by exact_mod_cast rise_pos x r
  have posz : (0:ℝ)<rise z s := by exact_mod_cast rise_pos z s
  have invpos : (0:ℝ)<(2*(D:ℝ))⁻¹ := by positivity
  have joint:=mul_le_mul l m (by positivity) (by positivity)
  have cc : c^r*((2*(D:ℝ))⁻¹)^s ≤ 1 := by
    apply (mul_le_mul_iff_left₀ (by positivity : (0:ℝ)<(rise x r:ℝ)*(rise z s:ℝ))).mp
    calc (c^r*((2*(D:ℝ))⁻¹)^s) * ((rise x r:ℝ)*(rise z s:ℝ)) =
        (c^r*(rise x r:ℝ))*(((2*(D:ℝ))⁻¹)^s*(rise z s:ℝ)) := by ring
      _ ≤ _ := joint
      _ = _ := by rw [←id,one_mul]
  have cr : c^r ≤ (2*(D:ℝ))^s := by
    rw [inv_pow, ←div_eq_mul_inv] at cc
    simpa using (div_le_iff₀ (by positivity : (0:ℝ)<(2*(D:ℝ))^s)).mp cc
  have ck : c^r ≤ c^(K*s) := by
    rw [pow_mul]
    exact cr.trans (pow_le_pow_left₀ (by positivity) hK.le s)
  exact (pow_le_pow_iff_right₀ c1).mp ck

end TrinomialCollisionStep

namespace TrinomialCollisionStep
open Finset

/-- Starting points of forward intervals which fail to contain a prime. -/
noncomputable def gapBad (n H : ℕ) : Finset ℕ := by
  classical
  exact (range (n+1)).filter (fun z => ¬ ∃ p : ℕ, p.Prime ∧ z<p ∧ p≤z+H)

@[simp] theorem mem_gapBad {n H z : ℕ} : z∈gapBad n H ↔ z≤n ∧ ¬ ∃ p : ℕ, p.Prime ∧ z<p ∧ p≤z+H := by
  classical
  simp only [gapBad,mem_filter,mem_range,Nat.lt_succ_iff]

noncomputable def partner (n : ℕ) (t : Triple) : Triple := by
  classical
  exact if h : t∈lost n then ((mem_lost.mp h).2).choose else t

theorem partner_spec {n : ℕ} {t : Triple} (h : t∈lost n) :
    partner n t ∈ triples n ∧ t.2.2 < (partner n t).2.2 ∧ prod t=prod (partner n t) := by
  classical
  simpa only [partner,dif_pos h] using ((mem_lost.mp h).2).choose_spec

noncomputable def rshift (n : ℕ) (t : Triple) := (partner n t).1-t.1
noncomputable def sshift (n : ℕ) (t : Triple) := (partner n t).2.2-t.2.2

theorem shape {n x y z : ℕ} (h : (x,y,z)∈lost n) :
    let u := partner n (x,y,z)
    let r := rshift n (x,y,z)
    let s := sshift n (x,y,z)
    0<r ∧ 0<s ∧ x+r=u.1 ∧ z+s=u.2.2 ∧ u.2.1+r+s=y ∧
    prod (x,u.2.1+r+s,z)=prod (x+r,u.2.1,z+s) := by
  obtain ⟨ht,_,_,_⟩:=mem_lost.mp h
  obtain ⟨u,sz,e⟩:=partner_spec h
  obtain ⟨xy,yz,ts⟩:=mem_triples.mp ht
  obtain ⟨XY,YZ,us⟩:=mem_triples.mp u
  rcases hp : partner n (x,y,z) with ⟨X,Y,Z⟩
  rw [hp] at sz e XY YZ us
  dsimp only at sz xy yz ts XY YZ us
  have rx := min_lt_of_collision xy yz sz (ts.trans us.symm) e
  dsimp only [rshift,sshift]
  rw [hp]
  dsimp only
  have h₁ : x+(X-x)=X := by omega
  have h₂ : z+(Z-z)=Z := by omega
  have h₃ : Y+(X-x)+(Z-z)=y := by omega
  exact ⟨by omega,by omega,h₁,h₂,h₃,by rwa [h₃,h₁,h₂]⟩

theorem sshift_bound {n H x y z : ℕ} (h : (x,y,z)∈lost n) (good : z∉gapBad n H) :
    sshift n (x,y,z) ≤ H := by
  obtain ⟨ht,_⟩:=mem_lost.mp h
  obtain ⟨xy,yz,ts⟩:=mem_triples.mp ht
  dsimp only at xy yz ts
  have G : ∃ p : ℕ, p.Prime ∧ z<p ∧ p≤z+H := by
    by_contra ng
    exact good (mem_gapBad.mpr ⟨by omega,ng⟩)
  obtain ⟨p,prime,zp,pu⟩:=G
  obtain ⟨_,sz,e⟩:=partner_spec h
  rcases hp : partner n (x,y,z) with ⟨X,Y,Z⟩
  rw [hp] at sz e
  dsimp only [sshift]
  rw [hp]
  dsimp only
  by_contra! bad
  exact no_prime prime xy yz zp (by omega : p≤Z) e

noncomputable def shiftCode (n : ℕ) (t : Triple) : Triple := (t.2.2,rshift n t,sshift n t)

theorem shiftCode_inj (n : ℕ) : Set.InjOn (shiftCode n) (lost n : Set Triple) := by
  rintro ⟨x,y,z⟩ h ⟨X,Y,Z⟩ h' same
  change (x,y,z)∈lost n at h
  change (X,Y,Z)∈lost n at h'
  have zz := congrArg Prod.fst same
  change z=Z at zz
  subst Z
  have rr := congrArg (fun t : Triple => t.2.1) same
  change rshift n (x,y,z)=rshift n (X,Y,z) at rr
  have ss := congrArg (fun t : Triple => t.2.2) same
  change sshift n (x,y,z)=sshift n (X,Y,z) at ss
  obtain ⟨hr,_,_,_,vy,e⟩:=shape h
  obtain ⟨_,_,_,_,vY,e'⟩:=shape h'
  obtain ⟨_,_,sum⟩:=mem_triples.mp (mem_lost.mp h).1
  obtain ⟨_,_,sum'⟩:=mem_triples.mp (mem_lost.mp h').1
  dsimp only at sum sum'
  rw [←rr,←ss] at vY e'
  have xx:=shifts_pin hr (by omega : x+((partner n (x,y,z)).2.1+rshift n (x,y,z)+sshift n (x,y,z))+z=n)
      (by omega : X+((partner n (X,Y,z)).2.1+rshift n (x,y,z)+sshift n (x,y,z))+z=n) e e'
  obtain rfl : x=X := xx
  have : y=Y := by omega
  subst Y
  rfl

theorem loss_bound (D : ℕ) (hD : 0<D) : ∃ K : ℕ, ∀ n H : ℕ, 2*D*H≤n →
    (lost n).card ≤ (n+1)*(gapBad n H).card+(n+1)*(n/D+1)+(n+1)*((K*H+1)*(H+1)) := by
  classical
  obtain ⟨K,sk⟩:=shift_bound D hD
  refine ⟨K,?_⟩
  intro n H top
  let A:=(lost n).filter (fun t=>t.2.2∈gapBad n H)
  let G:=(lost n).filter (fun t=>t.2.2∉gapBad n H)
  let B:=G.filter (fun t=>D*(t.2.1-t.1)<n)
  let C:=G.filter (fun t=>¬D*(t.2.1-t.1)<n)
  have cut₁ : A.card+G.card=(lost n).card := card_filter_add_card_filter_not _
  have cut₂ : B.card+C.card=G.card := card_filter_add_card_filter_not _
  have ac : A.card ≤ (n+1)*(gapBad n H).card := by
    calc _ ≤ ((range (n+1)) ×ˢ gapBad n H).card := by
          apply card_le_card_of_injOn (fun t : Triple => (t.1,t.2.2))
          · rintro ⟨x,y,z⟩ ht
            obtain ⟨hl,hb⟩:=mem_filter.mp ht
            obtain ⟨_,_,sum⟩:=mem_triples.mp (mem_lost.mp hl).1
            exact mem_product.mpr ⟨mem_range.mpr (by dsimp only at sum ⊢;omega),hb⟩
          · rintro ⟨x,y,z⟩ ht ⟨X,Y,Z⟩ hu eq
            obtain ⟨_,_,u⟩:=mem_triples.mp (mem_lost.mp (mem_filter.mp ht).1).1
            obtain ⟨_,_,v⟩:=mem_triples.mp (mem_lost.mp (mem_filter.mp hu).1).1
            simp only [Prod.mk.injEq] at eq ⊢
            dsimp only at u v
            omega
         _ = _ := by simp
  have bc : B.card ≤ (n+1)*(n/D+1) := by
    calc _ ≤ ((range (n+1)) ×ˢ range (n/D+1)).card := by
          apply card_le_card_of_injOn (fun t : Triple => (t.1,t.2.1-t.1))
          · rintro ⟨x,y,z⟩ ht
            obtain ⟨hg,hb⟩:=mem_filter.mp ht
            have hl:=(mem_filter.mp hg).1
            obtain ⟨xy,_,sum⟩:=mem_triples.mp (mem_lost.mp hl).1
            dsimp only at hb xy sum ⊢
            have q : y-x≤n/D := (Nat.le_div_iff_mul_le hD).mpr (by simpa only [Nat.mul_comm] using hb.le)
            exact mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩
          · rintro ⟨x,y,z⟩ ht ⟨X,Y,Z⟩ hu eq
            obtain ⟨a,_,u⟩:=mem_triples.mp (mem_lost.mp (mem_filter.mp (mem_filter.mp ht).1).1).1
            obtain ⟨b,_,v⟩:=mem_triples.mp (mem_lost.mp (mem_filter.mp (mem_filter.mp hu).1).1).1
            simp only [Prod.mk.injEq] at eq ⊢
            dsimp only at a b u v
            omega
         _ = _ := by simp
  have cc : C.card≤(n+1)*((K*H+1)*(H+1)) := by
    calc _ ≤ ((range (n+1)) ×ˢ (range (K*H+1) ×ˢ range (H+1))).card := by
          apply card_le_card_of_injOn (shiftCode n)
          · rintro ⟨x,y,z⟩ ht
            obtain ⟨hg,diag⟩:=mem_filter.mp ht
            obtain ⟨hl,hb⟩:=mem_filter.mp hg
            obtain ⟨xy,yz,ts⟩:=mem_triples.mp (mem_lost.mp hl).1
            obtain ⟨u,_,_⟩:=partner_spec hl
            obtain ⟨XY,_,_⟩:=mem_triples.mp u
            obtain ⟨_,_,xr,_,vy,e⟩:=shape hl
            dsimp only at xy yz ts hb diag
            have hs:=sshift_bound hl hb
            have hr:=sk x (partner n (x,y,z)).2.1 z (rshift n (x,y,z)) (sshift n (x,y,z)) n
              (by simpa only [xr] using XY) (by rwa [vy]) (by rwa [vy]) (by rw [vy];omega)
              ((Nat.mul_le_mul_left _ hs).trans top) e
            have rk:=hr.trans (Nat.mul_le_mul_left K hs)
            exact mem_product.mpr ⟨mem_range.mpr (by dsimp only [shiftCode];omega),
              mem_product.mpr ⟨mem_range.mpr (by dsimp only [shiftCode];omega),mem_range.mpr (by dsimp only [shiftCode];omega)⟩⟩
          · apply (shiftCode_inj n).mono
            intro t ht
            exact (mem_filter.mp (mem_filter.mp ht).1).1
         _ = _ := by simp
  omega

end TrinomialCollisionStep

theorem OMA.solution : OMA.R_oeis_a086753_R1.H2 := by
  intro D hD
  obtain ⟨K,est⟩:=TrinomialCollisionStep.loss_bound D hD
  refine ⟨K,?_⟩
  intro n H ht
  have e:=est n H ht
  have c:=TrinomialCollisionStep.triple_bounds n
  have d:=TrinomialCollisionStep.deficit n
  have u:=TrinomialCollisionStep.upper n
  change n^2+6*n≤12*(OMA.S_oeis_a086753.a n+(n+1)*(TrinomialCollisionStep.gapBad n H).card+(n+1)*(n/D+1)+(n+1)*((K*H+1)*(H+1))) ∧ _
  omega
