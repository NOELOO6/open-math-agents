import OMAStatements.S_oeis_a309666
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic
import Mathlib.Data.Nat.Sqrt
import Mathlib.RingTheory.PowerSeries.Basic

/-! # Regular continued-fraction denominators and a run of ones

For a nonsquare positive radicand the continued fraction is infinite.
The functions below use its fractional part, remove one digit by the
ordinary floor-and-invert operation, and compute the convergent
denominators starting with 1.
-/

namespace Conjectures.FibonacciCF

export OMA.S_oeis_a309666 (digit shift digitAt den hasDenominators fracRoot selected radicand candidate eligible sequence)
def ones (k : ℕ) (x : ℝ) := ∀ i < k,digitAt x i=1

theorem all_earlier {P : ℕ → Prop} (k : ℕ) : (∀ i < k+1,P i) ↔ (∀ i < k,P i) ∧ P k := by
  constructor
  · exact fun h => ⟨fun i hi => h i (by omega),h k (by omega)⟩
  · intro ⟨h,e⟩ i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
    · exact h i lt
    · exact e

theorem matches_ones (k : ℕ) (x : ℝ) : hasDenominators (k+1) x ↔ ones k x := by
  induction k with
  | zero => simp [hasDenominators,ones,den]
  | succ k ih =>
    change (∀ i < (k+1)+1,_) ↔ ∀ i < k+1,_
    rw [all_earlier (P:=fun i => den x i=(Nat.fib (i+1):ℤ)) (k+1),all_earlier (P:=fun i => digitAt x i=1) k]
    change (hasDenominators (k+1) x ∧ _) ↔ ones k x ∧ _
    refine and_congr_left' ih |>.trans ?_
    apply and_congr_right
    intro o
    have m:=ih.mpr o
    cases k with
    | zero => simp [den,Nat.fib_add_two]
    | succ k =>
      have dp:=m (k+1) (by omega)
      have prev:=m k (by omega)
      have pos : 0 < (Nat.fib (k+1+1):ℤ) := by exact_mod_cast Nat.fib_pos.mpr (by omega)
      rw [den,dp,prev,Nat.fib_add_two (n:=k+1),Nat.cast_add]
      constructor
      · intro e
        have hz : (digitAt x (k+1)-1)*(Nat.fib (k+1+1):ℤ)=0 := by linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right pos.ne')
      · intro e;rw [e];ring

theorem ones_tail (n : ℕ) (x : ℝ) : ones (n+1) x ↔ digit x=1 ∧ ones n (shift x) := by
  constructor
  · intro h
    refine ⟨h 0 (by omega),?_⟩
    intro i hi
    exact h (i+1) (by omega)
  · intro ⟨h,rest⟩ i hi
    cases i with
    | zero => exact h
    | succ i => exact rest i (by omega)

theorem irrational_shift {x : ℝ} (irr : Irrational x) : Irrational (shift x) :=
  irr.inv.sub_intCast _

theorem shift_unit {x : ℝ} (irr : Irrational x) : 0 < shift x ∧ shift x < 1 := by
  exact ⟨(Int.fract_nonneg _).lt_of_ne (irrational_shift irr).ne_zero.symm,Int.fract_lt_one _⟩

end Conjectures.FibonacciCF

/-! # The continued-fraction cylinder with all partial quotients equal to one -/

namespace Conjectures.FibonacciCF

def between {R : Type*} [LT R] (a b x : R) := (a<x ∧ x<b) ∨ (b<x ∧ x<a)
noncomputable def mob (x : ℝ) : ℝ := 1/(1+x)

theorem mob_interval {x : ℝ} (h : 0 ≤ x) : 0 ≤ mob x ∧ mob x ≤ 1 := by
  unfold mob
  exact ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith)⟩

theorem endpoints (n : ℕ) {x : ℝ} (h : 0 ≤ x ∧ x ≤ 1) :
    0 ≤ mob^[n] x ∧ mob^[n] x ≤ 1 := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply'];exact mob_interval ih.1

theorem mob_anti {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : mob a < mob b ↔ b < a := by
  unfold mob
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  constructor <;> intro h <;> linarith

theorem flip {a b x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) :
    between (mob a) (mob b) (mob x) ↔ between a b x := by
  unfold between
  rw [mob_anti ha hx,mob_anti hx hb,mob_anti hb hx,mob_anti hx ha]
  tauto

theorem cylinder (n : ℕ) (x : ℝ) (h : 0 < x ∧ x < 1) (irr : Irrational x) :
    ones n x ↔ between (mob^[n] 0) (mob^[n] 1) x := by
  induction n generalizing x with
  | zero => simp [ones,between,h.1,h.2]
  | succ n ih =>
    let u:=x⁻¹-1
    have hU : 0 ≤ u := sub_nonneg.mpr ((one_le_inv₀ h.1).mpr h.2.le)
    have back : mob u=x := by simp [mob,u,one_div]
    have a:=endpoints n (x:=0) (by constructor <;> norm_num)
    have b:=endpoints n (x:=1) (by constructor <;> norm_num)
    rw [ones_tail,Function.iterate_succ_apply',Function.iterate_succ_apply' (f:=mob) n 1]
    have eq : between (mob (mob^[n] 0)) (mob (mob^[n] 1)) x ↔
        between (mob^[n] 0) (mob^[n] 1) u := by
      conv_lhs => rw [← back]
      exact flip a.1 b.1 hU
    rw [eq]
    have tail_eq (hd : digit x=1) : shift x=u := by
      unfold shift Int.fract u
      change _-((digit x:ℤ):ℝ)=_
      rw [hd];norm_num
    constructor
    · rintro ⟨hd,ho⟩
      exact tail_eq hd ▸ (ih _ (shift_unit irr) (irrational_shift irr)).mp ho
    · intro hu
      have unit : 0 < u ∧ u < 1 := by
        rcases hu with ⟨l,r⟩|⟨l,r⟩ <;> constructor <;> linarith [a.1,a.2,b.1,b.2]
      have hd : digit x=1 := by
        apply Int.floor_eq_iff.mpr
        simp only [Int.cast_one]
        dsimp [u] at unit
        constructor <;> linarith [unit.1,unit.2]
      refine ⟨hd,(ih _ (shift_unit irr) (irrational_shift irr)).mpr ?_⟩
      rwa [tail_eq hd]

theorem mob_fib (n : ℕ) : mob^[n] 0=(Nat.fib n:ℝ)/Nat.fib (n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,Nat.fib_add_two (n:=n),Nat.cast_add]
    have pos : 0 < (Nat.fib (n+1):ℝ) := by exact_mod_cast Nat.fib_pos.mpr (by omega)
    unfold mob
    field_simp
    ring

theorem right_fib (n : ℕ) : mob^[n] 1=(Nat.fib (n+1):ℝ)/Nat.fib (n+2) := by
  have e:=mob_fib (n+1)
  rw [Function.iterate_succ_apply] at e
  simpa [mob] using e

end Conjectures.FibonacciCF

/-! # Comparing square roots with consecutive Fibonacci ratios -/

namespace Conjectures.FibonacciCF



def oval (p q : ℤ) := p^2+p*q-q^2

theorem oval_next (p q : ℤ) : oval q (p+q) = -oval p q := by unfold oval;ring

theorem fib_oval (n : ℕ) :
    oval (Nat.fib n) (Nat.fib (n+1)) = -1 ∨ oval (Nat.fib n) (Nat.fib (n+1)) = 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.fib_add_two (n:=n),Nat.cast_add,oval_next]
    rcases ih with h|h <;> rw [h] <;> norm_num

theorem fraction_data {m : ℕ} (hm : ¬IsSquare m) :
    0 < m.sqrt ∧ 0 < fracRoot m ∧ fracRoot m < 1 ∧ Irrational (fracRoot m) := by
  have irr:=irrational_sqrt_natCast_iff.mpr hm
  have mpos : 0 < m := by
    by_contra! zero
    have eq : m=0 := by omega
    exact hm ⟨0,eq⟩
  have a : 0 < m.sqrt := Nat.le_sqrt.mpr (by omega)
  have low : (m.sqrt:ℝ)^2 ≤ m := by exact_mod_cast Nat.sqrt_le' m
  have high : (m:ℝ) < ((m.sqrt:ℝ)+1)^2 := by exact_mod_cast Nat.lt_succ_sqrt' m
  have sq:=Real.sq_sqrt (by positivity : (0:ℝ) ≤ m)
  have pos:=Real.sqrt_nonneg (m:ℝ)
  have sub : Irrational (fracRoot m) := irr.sub_natCast _
  refine ⟨a,?_,?_,sub⟩
  · apply lt_of_le_of_ne _ sub.ne_zero.symm
    unfold fracRoot
    nlinarith [Nat.cast_nonneg (α:=ℝ) m.sqrt]
  · unfold fracRoot
    nlinarith [Nat.cast_nonneg (α:=ℝ) m.sqrt]

def width (m : ℕ) : ℤ := 2*(m.sqrt:ℤ)-1
def height (m : ℕ) : ℤ := (m:ℤ)-(m.sqrt:ℤ)^2-1

private theorem signed_identity (m : ℕ) (p q : ℤ) (hq : 0 < q) :
    ((q*(height m*q-width m*p)-oval p q:ℤ):ℝ)=
      (q:ℝ)^2*(fracRoot m-(p:ℝ)/q)*(Real.sqrt m+m.sqrt+(p:ℝ)/q) := by
  have sq:=Real.sq_sqrt (by positivity : (0:ℝ) ≤ m)
  have pos : (q:ℝ)≠0 := by exact_mod_cast hq.ne'
  unfold height width oval fracRoot
  push_cast
  field_simp
  nlinarith only [sq,congrArg (fun x : ℝ => x*(q:ℝ)^2) sq]

theorem lower_endpoint (m : ℕ) (p q : ℤ) (ha : 0 < m.sqrt) (hp : 0 ≤ p) (hq : 0 < q)
    (h : oval p q= -1) :
    (p:ℝ)/q < fracRoot m ↔ width m*p ≤ height m*q := by
  have qr : (0:ℝ)<q := by exact_mod_cast hq
  have pr : (0:ℝ)≤p := by exact_mod_cast hp
  have ar : (0:ℝ)<m.sqrt := by exact_mod_cast ha
  have positive : (0:ℝ) < Real.sqrt m+m.sqrt+(p:ℝ)/q := by positivity
  have sign : (0:ℤ) < q*(height m*q-width m*p)-oval p q ↔ (p:ℝ)/q < fracRoot m := by
    rw [← Int.cast_lt (R:=ℝ),Int.cast_zero,signed_identity _ _ _ hq,
      mul_pos_iff_of_pos_right positive,mul_pos_iff_of_pos_left (sq_pos_of_pos qr),sub_pos]
  rw [← sign,h]
  constructor
  · intro lt
    by_contra! bad
    have := Int.mul_le_mul_of_nonneg_left (show height m*q-width m*p ≤ -1 by omega) hq.le
    nlinarith
  · intro ge
    have := mul_nonneg hq.le (sub_nonneg.mpr ge)
    omega

theorem upper_endpoint (m : ℕ) (p q : ℤ) (ha : 0 < m.sqrt) (hp : 0 ≤ p) (hq : 0 < q)
    (h : oval p q=1) :
    fracRoot m < (p:ℝ)/q ↔ height m*q ≤ width m*p := by
  have qr : (0:ℝ)<q := by exact_mod_cast hq
  have pr : (0:ℝ)≤p := by exact_mod_cast hp
  have ar : (0:ℝ)<m.sqrt := by exact_mod_cast ha
  have positive : (0:ℝ) < Real.sqrt m+m.sqrt+(p:ℝ)/q := by positivity
  have sign : q*(height m*q-width m*p)-oval p q < (0:ℤ) ↔ fracRoot m < (p:ℝ)/q := by
    rw [← Int.cast_lt (R:=ℝ),Int.cast_zero,signed_identity _ _ _ hq,
      mul_neg_iff,mul_neg_iff]
    have hs:=sq_pos_of_pos qr
    constructor
    · rintro (⟨_,hp⟩|⟨hh,_⟩)
      · linarith
      · rcases hh with ⟨_,h⟩|⟨h,_⟩ <;> linarith
    · intro lt;exact Or.inr ⟨Or.inl ⟨hs,sub_neg.mpr lt⟩,positive⟩

  rw [← sign,h]
  constructor
  · intro lt
    by_contra! bad
    have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ height m*q-width m*p by omega) hq.le
    nlinarith
  · intro ge
    have := mul_nonpos_of_nonneg_of_nonpos hq.le (sub_nonpos.mpr ge)
    omega

end Conjectures.FibonacciCF

/-! # Lattice points between the two neighboring Fibonacci fractions -/

namespace Conjectures.FibonacciCF

def coordinates (p q b c : ℤ) : Prop := ∃ x y : ℕ,
  b=(x:ℤ)*q+(y:ℤ)*(p+q) ∧ c=(x:ℤ)*p+(y:ℤ)*q

private theorem unimodular (p q b c z : ℤ) (det : q*q-p*(p+q)=z) (unit : z*z=1) :
    coordinates p q b c ↔ 0 ≤ (b*q-c*(p+q))*z ∧ 0 ≤ (c*q-b*p)*z := by
  constructor
  · rintro ⟨x,y,rfl,rfl⟩
    constructor
    · calc
        0 ≤ (x:ℤ) := by positivity
        _ = (x:ℤ)*(q*q-p*(p+q))*z := by rw [det,mul_assoc,unit,mul_one]
        _ = _ := by ring
    · calc
        0 ≤ (y:ℤ) := by positivity
        _ = (y:ℤ)*(q*q-p*(p+q))*z := by rw [det,mul_assoc,unit,mul_one]
        _ = _ := by ring
  · rintro ⟨hx,hy⟩
    refine ⟨((b*q-c*(p+q))*z).toNat,((c*q-b*p)*z).toNat,?_,?_⟩
    · rw [Int.toNat_of_nonneg hx,Int.toNat_of_nonneg hy]
      calc
        b = b*(q*q-p*(p+q))*z := by rw [det,mul_assoc,unit,mul_one]
        _ = _ := by ring
    · rw [Int.toNat_of_nonneg hx,Int.toNat_of_nonneg hy]
      calc
        c = c*(q*q-p*(p+q))*z := by rw [det,mul_assoc,unit,mul_one]
        _ = _ := by ring

theorem window (m : ℕ) (p q : ℤ) (ha : 0 < m.sqrt) (hp : 0 ≤ p) (hq : 0 < q)
    (norm : oval p q= -1 ∨ oval p q=1) :
    between ((p:ℝ)/q) ((q:ℝ)/(p+q)) (fracRoot m) ↔ coordinates p q (width m) (height m) := by
  have pos : 0 < p+q := by omega
  have rpos : 0 < (p:ℝ)+q := by exact_mod_cast pos
  have qr : (0:ℝ)<q := by exact_mod_cast hq
  have det : q*q-p*(p+q) = -oval p q := by unfold oval;ring
  rcases norm with h|h
  · have d : q*q-p*(p+q)=1 := by rw [det,h];norm_num
    have d1 : oval q (p+q)=1 := by rw [oval_next,h];norm_num
    have order : (p:ℝ)/q < (q:ℝ)/(p+q) := (div_lt_div_iff₀ qr rpos).mpr (by
      have e : (q:ℝ)*q-p*(p+q)=1 := by exact_mod_cast d
      linarith)
    have e1:=lower_endpoint m p q ha hp hq h
    have e2:=upper_endpoint m q (p+q) ha hq.le pos d1
    push_cast at e2
    rw [unimodular _ _ _ _ 1 d (by decide)]
    simp only [mul_one]
    unfold between
    constructor
    · rintro (⟨a,b⟩|⟨b,a⟩)
      · exact ⟨sub_nonneg.mpr (e2.mp b),sub_nonneg.mpr (e1.mp a)⟩
      · linarith
    · rintro ⟨a,b⟩
      exact Or.inl ⟨e1.mpr (sub_nonneg.mp b),e2.mpr (sub_nonneg.mp a)⟩
  · have d : q*q-p*(p+q)= -1 := by rw [det,h]
    have d1 : oval q (p+q)= -1 := by rw [oval_next,h]
    have order : (q:ℝ)/(p+q) < (p:ℝ)/q := (div_lt_div_iff₀ rpos qr).mpr (by
      have e : (q:ℝ)*q-p*(p+q)= -1 := by exact_mod_cast d
      linarith)
    have e1:=upper_endpoint m p q ha hp hq h
    have e2:=lower_endpoint m q (p+q) ha hq.le pos d1
    push_cast at e2
    rw [unimodular _ _ _ _ (-1) d (by decide)]
    simp only [mul_neg_one,neg_sub,sub_nonneg]
    unfold between
    constructor
    · rintro (⟨a,b⟩|⟨b,a⟩)
      · linarith
      · exact ⟨e2.mp b,e1.mp a⟩
    · rintro ⟨b,a⟩
      exact Or.inr ⟨e2.mpr b,e1.mpr a⟩

theorem root_coords (m k : ℕ) (hm : ¬IsSquare m) :
    hasDenominators (k+1) (fracRoot m) ↔
      coordinates (Nat.fib k) (Nat.fib (k+1)) (width m) (height m) := by
  obtain ⟨a,l,r,irr⟩:=fraction_data hm
  rw [matches_ones,cylinder _ _ ⟨l,r⟩ irr,mob_fib,right_fib,Nat.fib_add_two (n:=k),Nat.cast_add]
  have e:=window m (Nat.fib k) (Nat.fib (k+1)) a (by positivity)
    (by exact_mod_cast Nat.fib_pos.mpr (by omega)) (fib_oval k)
  simpa only [Int.cast_natCast] using e

end Conjectures.FibonacciCF

/-! # The least radicand with a Fibonacci prefix of denominators -/

namespace Conjectures.FibonacciCF



theorem selected_parity (k : ℕ) :
    (selected (Nat.fib k) (Nat.fib (k+1))).2%2=1 := by
  have cop:=Nat.fib_coprime_fib_succ k
  unfold selected
  split
  · assumption
  · rename_i h
    change (Nat.fib k+Nat.fib (k+1))%2=1
    by_contra bad
    have d : 2∣Nat.gcd (Nat.fib k) (Nat.fib (k+1)) := Nat.dvd_gcd (by omega) (by omega)
    rw [show Nat.gcd (Nat.fib k) (Nat.fib (k+1))=1 from cop] at d
    omega

theorem selected_le (p q : ℕ) (le : p ≤ q) : (selected p q).1 ≤ (selected p q).2 := by
  unfold selected
  split <;> dsimp <;> omega

theorem radicand_data (u v : ℕ) (par : v%2=1) (le : u ≤ v) :
    ¬IsSquare (radicand u v) ∧ width (radicand u v)=v ∧ height (radicand u v)=u := by
  let a:=(v+1)/2
  have eq : 2*a=v+1 := by dsimp [a];omega
  have root : (radicand u v).sqrt=a := Nat.eq_sqrt'.mpr (by
    change a^2 ≤ a^2+u+1 ∧ a^2+u+1 < (a+1)^2
    constructor <;> nlinarith) |>.symm
  refine ⟨?_,?_,?_⟩
  · rintro ⟨z,hz⟩
    have e : (radicand u v).sqrt=z := by rw [hz,Nat.sqrt_eq]
    rw [root] at e;subst z
    change a^2+u+1=a*a at hz
    nlinarith
  · unfold width;rw [root]
    omega
  · unfold height;rw [root]
    change ((a^2+u+1:ℕ):ℤ)-(a:ℤ)^2-1=_
    push_cast;ring

theorem selected_coords (p q : ℕ) :
    coordinates p q (selected p q).2 (selected p q).1 := by
  unfold selected
  split
  · exact ⟨1,0,by simp,by simp⟩
  · exact ⟨0,1,by simp,by simp⟩

theorem selected_min (p q m : ℕ) (le : p ≤ q) (ha : 0 < m.sqrt)
    (coords : coordinates p q (width m) (height m)) :
    ((selected p q).2:ℤ) ≤ width m ∧ ((selected p q).1:ℤ) ≤ height m := by
  obtain ⟨x,y,wb,hc⟩:=coords
  have wbpos : 0 < width m := by unfold width;omega
  have hsum : (1:ℤ) ≤ (x:ℤ)+y := by
    by_contra! h
    have x0 : x=0 := by omega
    have y0 : y=0 := by omega
    simp [x0,y0] at wb
    omega
  have pp : (0:ℤ) ≤ p := by positivity
  have qq : (0:ℤ) ≤ q := by positivity
  have y0 : (0:ℤ) ≤ y := by positivity
  have lr : (p:ℤ) ≤ q := by exact_mod_cast le
  unfold selected
  split
  · dsimp
    constructor
    · have b:=mul_le_mul_of_nonneg_right hsum qq
      nlinarith [mul_nonneg y0 pp]
    · have b:=mul_le_mul_of_nonneg_right hsum pp
      nlinarith [mul_nonneg y0 (sub_nonneg.mpr lr)]
  · rename_i even
    have y1 : 0 < y := by
      by_contra! zero
      have z : y=0 := by omega
      simp [z,width] at wb
      obtain ⟨t,ht⟩ : 2∣q := by omega
      rw [ht] at wb
      push_cast at wb
      have two : (x:ℤ)*(2*(t:ℤ))=2*((x:ℤ)*t) := by ring
      omega
    have yi : (1:ℤ) ≤ y := by exact_mod_cast y1
    dsimp
    push_cast
    constructor
    · have b:=mul_le_mul_of_nonneg_right yi (add_nonneg pp qq)
      nlinarith [mul_nonneg (show (0:ℤ) ≤ x by positivity) qq]
    · have b:=mul_le_mul_of_nonneg_right yi qq
      nlinarith [mul_nonneg (show (0:ℤ) ≤ x by positivity) pp]

theorem minimum (k : ℕ) : sequence (k+1)=candidate k := by
  let p:=Nat.fib k
  let q:=Nat.fib (k+1)
  let z:=selected p q
  have r:=radicand_data z.1 z.2 (selected_parity k) (selected_le _ _ Nat.fib_le_fib_succ)
  change (if k+1=0 then _ else _)=radicand z.1 z.2
  rw [if_neg (by omega)]
  have good : eligible (k+1) (radicand z.1 z.2) := by
    refine ⟨r.1,(root_coords _ _ r.1).mpr ?_⟩
    rw [r.2.1,r.2.2]
    exact selected_coords _ _
  let S : Set ℕ := {m | eligible (k+1) m}
  have least (m : ℕ) (hm : eligible (k+1) m) : radicand z.1 z.2 ≤ m := by
    obtain ⟨ns,matchD⟩:=hm
    have ⟨b,c⟩:=selected_min p q m Nat.fib_le_fib_succ (fraction_data ns).1 ((root_coords _ _ ns).mp matchD)
    have rb : width (radicand z.1 z.2) ≤ width m := r.2.1 ▸ b
    have rc : height (radicand z.1 z.2) ≤ height m := r.2.2 ▸ c
    unfold width at rb
    have root : ((radicand z.1 z.2).sqrt:ℤ) ≤ m.sqrt := by omega
    unfold height at rc
    have sq:=mul_self_le_mul_self (by positivity : (0:ℤ) ≤ (radicand z.1 z.2).sqrt) root
    exact_mod_cast (show (radicand z.1 z.2:ℤ) ≤ m by nlinarith only [rc,sq])
  exact le_antisymm (Nat.sInf_le (s:=S) good) (least _ (Nat.sInf_mem (s:=S) ⟨_,good⟩))

end Conjectures.FibonacciCF

/-! # Barker's recurrence of order sixteen

After multiplication by four, each term is a quadratic polynomial in
two consecutive Fibonacci numbers. The choice of polynomial is made by
the parity of the denominator. Fibonacci addition reduces every offset
to a linear form in the same two initial values.
-/

namespace Conjectures.FibonacciCF

def fourValue (p q : ℕ) : ℤ :=
  if q%2=1 then ((q:ℤ)+1)^2+4*p+4 else ((p:ℤ)+q+1)^2+4*q+4

theorem four_term (k : ℕ) :
    4*(sequence (k+1):ℤ)=fourValue (Nat.fib k) (Nat.fib (k+1)) := by
  let p:=Nat.fib k
  let q:=Nat.fib (k+1)
  let z:=selected p q
  have hp : z.2%2=1 := selected_parity k
  have h : 2*((z.2+1)/2)=z.2+1 := by omega
  have hz : 2*(((z.2+1)/2:ℕ):ℤ)=(z.2:ℤ)+1 := by exact_mod_cast h
  rw [minimum]
  change 4*(radicand z.1 z.2:ℤ)=fourValue p q
  have eq : 4*(radicand z.1 z.2:ℤ)=((z.2:ℤ)+1)^2+4*z.1+4 := by
    unfold radicand;simp only [Nat.cast_add,Nat.cast_pow,Nat.cast_one]
    nlinarith only [congrArg (fun v : ℤ => v^2) hz]
  rw [eq]
  dsimp [z,selected,fourValue]
  split <;> simp

def lin (p q : ℕ) : ℕ → ℕ
  | 0 => p
  | i+1 => Nat.fib i*p+Nat.fib (i+1)*q

theorem offset (t i : ℕ) : Nat.fib (t+i)=lin (Nat.fib t) (Nat.fib (t+1)) i := by
  cases i with
  | zero => rfl
  | succ i =>
    change Nat.fib (t+i+1)=_
    rw [Nat.fib_add]
    simp [lin,mul_comm]

def difference (f : ℕ → ℤ) : ℤ :=
  f 16-f 15-21*f 13+21*f 12+50*f 10-50*f 9+86*f 7-86*f 6+13*f 4-13*f 3-f 1+f 0

theorem polynomial_identity (p q : ℕ) :
    difference (fun i => fourValue (lin p q i) (lin p q (i+1)))=0 := by
  norm_num [difference,lin,Nat.fib_add_two]
  rcases Nat.mod_two_eq_zero_or_one p with hp|hp <;> rcases Nat.mod_two_eq_zero_or_one q with hq|hq
  all_goals simp (disch := omega) only [fourValue,if_pos,if_neg]
  all_goals push_cast <;> ring

theorem recurrence_forward (t : ℕ) :
    difference (fun i => (sequence (t+i+1):ℤ))=0 := by
  have scaled (i : ℕ) : 4*(sequence (t+i+1):ℤ)=
      fourValue (lin (Nat.fib t) (Nat.fib (t+1)) i) (lin (Nat.fib t) (Nat.fib (t+1)) (i+1)) := by
    rw [four_term]
    exact congrArg₂ fourValue (offset t i) (by simpa only [Nat.add_assoc] using offset t (i+1))
  have poly:=polynomial_identity (Nat.fib t) (Nat.fib (t+1))
  have four_diff (f : ℕ → ℤ) : difference (fun i => 4*f i)=4*difference f := by unfold difference;ring
  have eq:=congrArg difference (funext scaled)
  rw [four_diff,poly] at eq
  omega

end Conjectures.FibonacciCF

/-! # A309666. The least square roots with Fibonacci convergent denominators

Dresden defines the sequence using nonsquares and regular continued fractions.
Barker conjectured the recurrence and the rational generating function in 2019.
The earlier square-root period formula in A071296 concerns a related
periodic condition. Here the all-prefix minimum follows directly from the
Farey determinant for the two ends of a continued-fraction cylinder.
-/

namespace Conjectures.FibonacciCF
open PowerSeries
open scoped PowerSeries

theorem sequence_zero : sequence 0=0 := by simp [sequence]

theorem recurrence (n : ℕ) (hn : 16 < n) :
    (sequence n:ℤ)=(sequence (n-1):ℤ)+21*sequence (n-3)-21*sequence (n-4)-50*sequence (n-6)+50*sequence (n-7)-86*sequence (n-9)+86*sequence (n-10)-13*sequence (n-12)+13*sequence (n-13)+sequence (n-15)-sequence (n-16) := by
  obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 17 ≤ n)
  have h:=recurrence_forward t
  unfold difference at h
  simp only [Nat.add_assoc,Nat.reduceAdd,Nat.add_zero] at h
  rw [show 17+t-1=t+16 by omega]
  rw [show 17+t-3=t+14 by omega]
  rw [show 17+t-4=t+13 by omega]
  rw [show 17+t-6=t+11 by omega]
  rw [show 17+t-7=t+10 by omega]
  rw [show 17+t-9=t+8 by omega]
  rw [show 17+t-10=t+7 by omega]
  rw [show 17+t-12=t+5 by omega]
  rw [show 17+t-13=t+4 by omega]
  rw [show 17+t-15=t+2 by omega]
  rw [show 17+t-16=t+1 by omega]
  rw [Nat.add_comm 17 t]
  linarith

theorem generating_function :
    (1-X)*(1+X)*(1-3*X+X^2)*(1-X+X^2)*(1-X-X^2)*(1+X+2*X^2-X^3+X^4)*(1+3*X+8*X^2+3*X^3+X^4)*PowerSeries.mk (fun n => (sequence n:ℤ))=
    (X*(2+X+4*X^2-42*X^3-15*X^4-39*X^5+100*X^6+X^7-61*X^8+172*X^9+31*X^10-17*X^11+26*X^12-2*X^13+X^14-2*X^15) : ℤ⟦X⟧) := by
  let F : ℤ⟦X⟧:=PowerSeries.mk fun n => (sequence n:ℤ)
  let P : ℤ⟦X⟧:=C 2*X^1+X^2+C 4*X^3-C 42*X^4-C 15*X^5-C 39*X^6+C 100*X^7+X^8-C 61*X^9+C 172*X^10+C 31*X^11-C 17*X^12+C 26*X^13-C 2*X^14+X^15-C 2*X^16
  have h : F-(X^1*F)-C 21*(X^3*F)+C 21*(X^4*F)+C 50*(X^6*F)-C 50*(X^7*F)+C 86*(X^9*F)-C 86*(X^10*F)+C 13*(X^12*F)-C 13*(X^13*F)-(X^15*F)+(X^16*F)=P := by
    ext n
    by_cases small : n < 17
    · interval_cases n <;>
        simp only [map_sub,map_add,coeff_C_mul,coeff_X_pow_mul',P,coeff_X_pow,F,coeff_mk] <;>
        norm_num [minimum,sequence_zero,candidate,selected,radicand,Nat.fib_add_two]
    · obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 17 ≤ n)
      rw [Nat.add_comm 17 t]
      have shiftAt (i j : ℕ) (eq : t+17=j+i) : coeff (t+17) (X^i*F)=coeff j F :=
        eq ▸ coeff_X_pow_mul F i j
      simp only [map_sub,map_add,coeff_C_mul,shiftAt 1 (t+16) rfl,shiftAt 3 (t+14) rfl,shiftAt 4 (t+13) rfl,shiftAt 6 (t+11) rfl,shiftAt 7 (t+10) rfl,shiftAt 9 (t+8) rfl,shiftAt 10 (t+7) rfl,shiftAt 12 (t+5) rfl,shiftAt 13 (t+4) rfl,shiftAt 15 (t+2) rfl,shiftAt 16 (t+1) rfl,F,coeff_mk,P,coeff_X_pow]
      simp (disch := omega) only [if_neg,add_zero,mul_zero,sub_zero]
      have hr:=recurrence_forward t
      simp only [difference,Nat.add_assoc,Nat.reduceAdd,Nat.add_zero] at hr
      linarith
  change (1-X)*(1+X)*(1-3*X+X^2)*(1-X+X^2)*(1-X-X^2)*(1+X+2*X^2-X^3+X^4)*(1+3*X+8*X^2+3*X^3+X^4)*F=X*(2+X+4*X^2-42*X^3-15*X^4-39*X^5+100*X^6+X^7-61*X^8+172*X^9+31*X^10-17*X^11+26*X^12-2*X^13+X^14-2*X^15)
  simp only [P,map_ofNat] at h
  linear_combination h

end Conjectures.FibonacciCF

theorem OMA.solution : type_of% @OMA.S_oeis_a309666.main :=
  ⟨Conjectures.FibonacciCF.minimum,Conjectures.FibonacciCF.recurrence,Conjectures.FibonacciCF.generating_function⟩
