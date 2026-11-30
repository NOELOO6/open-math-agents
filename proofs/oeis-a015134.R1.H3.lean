import OMAReductions.R_oeis_a015134_R1

/-! The Cassini invariant for Fibonacci cycles, including its lift at the
ramified prime 5. The classical sign change is discussed by R. C. Johnson,
Fibonacci numbers and matrices, §5.4.1. -/
namespace FibonacciNorm

def norm {R : Type*} [CommRing R] (x y : R) := y^2-x*y-x^2

theorem norm_step {R : Type*} [CommRing R] (x y : R) :
    norm y (x+y) = -norm x y := by unfold norm; ring

theorem norm_change {R : Type*} [CommRing R] (x y h a b : R) :
    norm (x+h*a) (y+h*b) = norm x y +
      h*((-y-2*x)*a+(2*y-x)*b) + h^2*norm a b := by unfold norm; ring

/-- The divided invariant has no choice of lift when the reduction lies on
the line y = 3x in characteristic 5. -/
theorem lift_independent (x k a b m : ℤ) :
    25*m ∣ norm (x+5*m*a) (3*x+5*k+5*m*b) - norm x (3*x+5*k) := by
  use (-x-k)*a+(x+2*k)*b+m*norm a b
  unfold norm
  ring

theorem ramified_value (x k : ℤ) : norm x (3*x+5*k) = 5*(x^2+5*x*k+5*k^2) := by
  unfold norm; ring

theorem ramified_step (x k : ℤ) :
    (3*x+5*k)^2+5*(3*x+5*k)*(-x-2*k)+5*(-x-2*k)^2 = -(x^2+5*x*k+5*k^2) := by ring

open Polynomial in
theorem norm_surjective_prime (p : ℕ) [hp : Fact p.Prime] (p5 : p ≠ 5) :
    Function.Surjective (fun a : ZMod p × ZMod p => norm a.1 a.2) := by
  classical
  rcases hp.out.eq_two_or_odd with rfl | odd
  · decide
  intro u
  have five : (5 : ZMod p) ≠ 0 := by
    change ((5:ℕ) : ZMod p) ≠ 0
    exact fun h => p5 ((Nat.prime_dvd_prime_iff_eq hp.out (by decide)).mp ((ZMod.natCast_eq_zero_iff 5 p).mp h))
  have two : (2 : ZMod p) ≠ 0 := by
    change ((2:ℕ) : ZMod p) ≠ 0
    exact fun h => (hp.out.coprime_iff_not_dvd.mp (Nat.odd_iff.mpr odd).coprime_two_left.symm) ((ZMod.natCast_eq_zero_iff 2 p).mp h)
  let f : (ZMod p)[X] := X^2-C (4*u)
  let g : (ZMod p)[X] := C (-5)*X^2
  have fdeg : f.degree = 2 := degree_X_pow_sub_C (by decide) _
  have gdeg : g.degree = 2 := by rw [show g = C (-5)*X^2 from rfl, degree_C_mul (neg_ne_zero.mpr five),degree_X_pow]; rfl
  obtain ⟨z,x,h⟩ := FiniteField.exists_root_sum_quadratic fdeg gdeg (by simpa [ZMod.card] using odd)
  simp only [f,g,eval_mul,eval_sub,eval_pow,eval_X,eval_C] at h
  refine ⟨(x,(z+x)/2),?_⟩
  dsimp [norm]
  field_simp
  linear_combination h

/-- A unit value cannot have both partial derivatives vanish away from 5. -/
theorem nonsingular (p : ℕ) [hp : Fact p.Prime] (p5 : p ≠ 5)
    {x y : ZMod p} (hu : norm x y ≠ 0) : -y-2*x ≠ 0 ∨ 2*y-x ≠ 0 := by
  by_contra! h
  have five : (5 : ZMod p) ≠ 0 := by
    change ((5:ℕ) : ZMod p) ≠ 0
    exact fun h => p5 ((Nat.prime_dvd_prime_iff_eq hp.out (by decide)).mp ((ZMod.natCast_eq_zero_iff 5 p).mp h))
  have eq : 5*y=0 := by linear_combination -h.1+2*h.2
  have ey := (mul_eq_zero.mp eq).resolve_left five
  have ex : x=0 := by simpa [ey] using h.2
  simp [norm,ex,ey] at hu

end FibonacciNorm

namespace FibonacciNorm

private theorem cast_norm (p : ℕ) (x y : ℤ) :
    ((norm x y : ℤ) : ZMod p) = norm (x : ZMod p) (y : ZMod p) := by
  unfold norm
  push_cast
  rfl

private theorem linear_correction {p : ℕ} [Fact p.Prime] (D E t : ℤ)
    (unit : (D : ZMod p) ≠ 0 ∨ (E : ZMod p) ≠ 0) :
    ∃ a b : ℤ, (p : ℤ) ∣ t+D*a+E*b := by
  obtain h | h := unit
  · let z : ZMod p := -(t : ZMod p) / (D : ZMod p)
    refine ⟨z.val,0,(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_⟩
    push_cast
    rw [ZMod.natCast_zmod_val]
    dsimp [z]
    field_simp
    ring
  · let z : ZMod p := -(t : ZMod p) / (E : ZMod p)
    refine ⟨0,z.val,(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_⟩
    push_cast
    rw [ZMod.natCast_zmod_val]
    dsimp [z]
    field_simp
    ring

/-- Every integer prime to p is a value of the Cassini norm modulo every
positive power of p, for all primes p other than five. -/
theorem unit_at_prime_power (p : ℕ) [hp : Fact p.Prime] (p5 : p ≠ 5)
    (u : ℤ) (hu : (u : ZMod p) ≠ 0) (j : ℕ) :
    ∃ x y : ℤ, (p:ℤ)^(j+1) ∣ norm x y-u := by
  induction j with
  | zero =>
    obtain ⟨⟨x,y⟩,eq⟩ := norm_surjective_prime p p5 (u : ZMod p)
    refine ⟨x.val,y.val,?_⟩
    rw [zero_add,pow_one,←ZMod.intCast_zmod_eq_zero_iff_dvd]
    rw [Int.cast_sub,cast_norm]
    simpa using sub_eq_zero.mpr eq
  | succ j ih =>
    obtain ⟨x,y,t,h⟩ := ih
    let q : ℤ := (p:ℤ)^(j+1)
    have pq : (p:ℤ) ∣ q := ⟨(p:ℤ)^j,by dsimp [q]; rw [pow_succ]; ring⟩
    have same : norm (x : ZMod p) (y : ZMod p) = (u : ZMod p) := by
      apply sub_eq_zero.mp
      rw [←cast_norm,←Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd,h]
      exact dvd_mul_of_dvd_left pq _
    have unit := nonsingular p p5 (same ▸ hu)
    have unit' : ((-y-2*x : ℤ) : ZMod p) ≠ 0 ∨ ((2*y-x : ℤ) : ZMod p) ≠ 0 := by
      push_cast
      exact unit
    obtain ⟨a,b,v,hv⟩ := linear_correction (-y-2*x) (2*y-x) t unit'
    refine ⟨x+q*a,y+q*b, v+(p:ℤ)^j*norm a b,?_⟩
    change norm (x+q*a) (y+q*b)-u = q*p*(v+(p:ℤ)^j*norm a b)
    rw [norm_change]
    change norm x y-u = q*t at h
    have qp : (p:ℤ)^j*p = q := (pow_succ ..).symm
    linear_combination h + q*hv - q*norm a b*qp

end FibonacciNorm

namespace FibonacciNorm

private theorem map_norm {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x y : R) :
    f (norm x y) = norm (f x) (f y) := by simp [norm]

private theorem prime_power_unit (p j : ℕ) [h : Fact p.Prime] (h5 : p ≠ 5)
    (u : (ZMod (p^(j+1)))ˣ) :
    ∃ x y : ZMod (p^(j+1)), norm x y = u := by
  let d := p^(j+1)
  have hd : p ∣ d := dvd_pow_self _ (by omega)
  let f : ZMod d →+* ZMod p := ZMod.castHom hd _
  let t := (u : ZMod d).val
  have val : (t : ZMod d) = u := ZMod.natCast_zmod_val _
  have reduced : (t : ZMod p) = f u := by rw [←val,map_natCast]
  have nonzero : ((t:ℤ) : ZMod p) ≠ 0 := by
    rw [Int.cast_natCast,reduced]
    exact (u.isUnit.map f).ne_zero
  obtain ⟨x,y,div⟩ := unit_at_prime_power p h5 t nonzero j
  refine ⟨x,y,?_⟩
  rw [←val,←cast_norm]
  apply sub_eq_zero.mp
  rw [←Int.cast_natCast t,←Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact_mod_cast div

/-- Away from 5 every unit residue occurs as the norm of a pair. -/
theorem unit_at_coprime_modulus (d : ℕ) (hd : 0 < d) (h5 : ¬5 ∣ d) (u : (ZMod d)ˣ) :
    ∃ x y : ZMod d, norm x y = u := by
  induction d using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p j hp =>
    cases j with
    | zero =>
      letI : Subsingleton (ZMod (p^0)) := by rw [pow_zero]; infer_instance
      exact ⟨0,0,Subsingleton.elim _ _⟩
    | succ j =>
      letI : Fact p.Prime := ⟨hp⟩
      exact prime_power_unit p j (fun e => h5 (e ▸ dvd_pow_self _ (by omega))) u
  | coprime a b ha hb coprime ihA ihB =>
    let f := ZMod.chineseRemainder coprime
    let g := (RingHom.fst (ZMod a) (ZMod b)).comp f.toRingHom
    let h := (RingHom.snd (ZMod a) (ZMod b)).comp f.toRingHom
    obtain ⟨xa,ya,ea⟩ := ihA (by omega) (fun v => h5 (dvd_mul_of_dvd_left v b)) (Units.map g.toMonoidHom u)
    obtain ⟨xb,yb,eb⟩ := ihB (by omega) (fun v => h5 (dvd_mul_of_dvd_right v a)) (Units.map h.toMonoidHom u)
    let x := f.symm (xa,xb)
    let y := f.symm (ya,yb)
    refine ⟨x,y,f.injective ?_⟩
    apply Prod.ext
    · change g (norm x y) = g u
      rw [map_norm]
      simpa [g,x,y] using ea
    · change h (norm x y) = h u
      rw [map_norm]
      simpa [h,x,y] using eb

end FibonacciNorm

namespace FibonacciNorm

def fibPerm (R : Type*) [AddCommGroup R] : Equiv.Perm (R × R) where
  toFun v := (v.2,v.1+v.2)
  invFun v := (v.2-v.1,v.1)
  left_inv := by rintro ⟨x,y⟩; simp
  right_inv := by rintro ⟨x,y⟩; simp

def Primitive {R : Type*} [CommRing R] (v : R × R) : Prop :=
  ∃ a b, a*v.1 + b*v.2 = 1

theorem primitive_of_norm {R : Type*} [CommRing R] {x y : R} (hu : IsUnit (norm x y)) :
    Primitive (x,y) := by
  obtain ⟨u,hu⟩ := hu
  refine ⟨(↑(u⁻¹):R)*(-x-y),(↑(u⁻¹):R)*y,?_⟩
  change _*x+_*y=1
  calc
    _ = (↑(u⁻¹):R)*norm x y := by unfold norm; ring
    _ = 1 := by rw [←hu]; simp

def PrimVec (R : Type*) [CommRing R] := {v : R × R // Primitive v}

def primPerm (R : Type*) [CommRing R] : Equiv.Perm (PrimVec R) where
  toFun v := ⟨fibPerm R v.val,by
    obtain ⟨a,b,h⟩ := v.property
    refine ⟨b-a,a,?_⟩
    change (b-a)*v.val.2+a*(v.val.1+v.val.2)=1
    linear_combination h⟩
  invFun v := ⟨(fibPerm R).symm v.val,by
    obtain ⟨a,b,h⟩ := v.property
    refine ⟨b,a+b,?_⟩
    change b*(v.val.2-v.val.1)+(a+b)*v.val.1=1
    linear_combination h⟩
  left_inv v := Subtype.ext ((fibPerm R).left_inv v.val)
  right_inv v := Subtype.ext ((fibPerm R).right_inv v.val)

abbrev PrimCycle (d : ℕ) := Quotient (Equiv.Perm.SameCycle.setoid (primPerm (ZMod d)))

instance (d : ℕ) [NeZero d] : Finite (PrimVec (ZMod d)) := by unfold PrimVec; infer_instance

def energy {R : Type*} [CommRing R] (v : PrimVec R) := norm v.val.1 v.val.2

theorem energy_step {R : Type*} [CommRing R] (v : PrimVec R) :
    energy (primPerm R v) = -energy v := norm_step _ _

theorem energy_pow {R : Type*} [CommRing R] (v : PrimVec R) (k : ℕ) :
    energy ((primPerm R ^ k) v) = energy v ∨ energy ((primPerm R ^ k) v) = -energy v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,energy_step]
    obtain h | h := ih <;> simp [h]

theorem energy_same {d : ℕ} [NeZero d] {v w : PrimVec (ZMod d)}
    (h : (primPerm (ZMod d)).SameCycle v w) :
    energy w = energy v ∨ energy w = -energy v := by
  obtain ⟨k,rfl⟩ := h.exists_nat_pow_eq
  exact energy_pow v k

/-- If each fibre of a labelling is contained in a pair determined by one
of its members, there are at most twice as many labels as fibres. -/
theorem card_by_two {A B V : Type*} [Finite A] [Finite B] (f : A → B)
    (tag : A → V) (hinj : Function.Injective tag) (s : V → V)
    (fibres : ∀ i j, f i=f j → tag i=tag j ∨ tag i=s (tag j)) :
    Nat.card A ≤ 2*Nat.card B := by
  classical
  let pick (y : Set.range f) : A := y.property.choose
  let rep (a : A) := pick ⟨f a,⟨a,rfl⟩⟩
  have same (a : A) : f (rep a) = f a := (show ∃ t, f t=f a from ⟨a,rfl⟩).choose_spec
  have equiv {a b} (h : f a = f b) : rep a = rep b := by
    apply congrArg pick
    exact Subtype.ext h
  let code (a : A) : B × Bool := (f a, decide (tag a = tag (rep a)))
  have inj : Function.Injective code := by
    intro a b eq
    have hab : f a = f b := congrArg Prod.fst eq
    have repEq := equiv hab
    have bits : decide (tag a=tag (rep a)) = decide (tag b=tag (rep b)) := congrArg Prod.snd eq
    rw [←repEq] at bits
    apply hinj
    by_cases ha : tag a = tag (rep a)
    · have hb : tag b = tag (rep a) := by simpa [ha] using bits.symm
      exact ha.trans hb.symm
    · have hb : tag b ≠ tag (rep a) := by simpa [ha] using bits.symm
      have left := (fibres a (rep a) (same a).symm).resolve_left ha
      have right := (fibres b (rep a) (hab.symm.trans (same a).symm)).resolve_left hb
      exact left.trans right.symm
  simpa [Nat.card_prod,Nat.mul_comm] using Nat.card_le_card_of_injective code inj

theorem unramified_cycle_bound (d : ℕ) [NeZero d] (h5 : ¬5 ∣ d) :
    d.totient ≤ 2*Nat.card (PrimCycle d) := by
  classical
  have seeds (u : (ZMod d)ˣ) : ∃ v : PrimVec (ZMod d), energy v=u := by
    obtain ⟨x,y,h⟩ := unit_at_coprime_modulus d (NeZero.pos _) h5 u
    refine ⟨⟨(x,y),primitive_of_norm (h ▸ u.isUnit)⟩,h⟩
  let f (u : (ZMod d)ˣ) : PrimCycle d := Quotient.mk _ (seeds u).choose
  have bound := card_by_two f (fun u : (ZMod d)ˣ => (u : ZMod d)) Units.val_injective Neg.neg (by
    intro i j eq
    have same := energy_same (Quotient.exact (show f j=f i from eq.symm))
    simpa only [(seeds i).choose_spec,(seeds j).choose_spec] using same)
  simpa only [Nat.card_eq_fintype_card (α := (ZMod d)ˣ),ZMod.card_units_eq_totient] using bound

end FibonacciNorm

namespace FibonacciNorm

/-- The elementary Bezout condition defining primitive pairs forces full
additive order, including at composite moduli. -/
theorem primitive_order (d : ℕ) (v : PrimVec (ZMod d)) : addOrderOf v.val = d := by
  obtain ⟨a,b,bez⟩ := v.property
  apply Nat.dvd_antisymm
  · apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    apply Prod.ext <;> simp [nsmul_eq_mul]
  · rw [←ZMod.natCast_eq_zero_iff]
    let k := addOrderOf v.val
    have zero : k • v.val = 0 := addOrderOf_nsmul_eq_zero _
    have hx : (k:ZMod d)*v.val.1 = 0 := by simpa [nsmul_eq_mul] using congrArg Prod.fst zero
    have hy : (k:ZMod d)*v.val.2 = 0 := by simpa [nsmul_eq_mul] using congrArg Prod.snd zero
    change (k : ZMod d) = 0
    linear_combination a*hx+b*hy-(k:ZMod d)*bez

/-- Multiplication by the complementary divisor embeds the additive
group of residues modulo d into the residues modulo n. -/
theorem scale_exists {d n : ℕ} (hn : 0 < n) (hd : d ∣ n) :
    ∃ f : ZMod d →+ ZMod n, Function.Injective f := by
  obtain ⟨k,rfl⟩ := hd
  have kpos : 0 < k := Nat.pos_of_mul_pos_left hn
  let F : ℤ →+ ZMod (d*k) := {
    toFun := fun z => (z:ZMod (d*k))*(k:ZMod (d*k))
    map_zero' := by simp
    map_add' := by intros; push_cast; ring }
  have vanish : F d = 0 := by
    change ((d:ℤ):ZMod (d*k))*(k:ZMod (d*k))=0
    rw [Int.cast_natCast,←Nat.cast_mul,ZMod.natCast_self]
  refine ⟨ZMod.lift d ⟨F,vanish⟩,(ZMod.lift_injective d).mpr ?_⟩
  intro z hz
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
  change (z:ZMod (d*k))*(k:ZMod (d*k))=0 at hz
  have raw : ((d*k:ℕ):ℤ) ∣ z*(k:ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by
    simpa only [Int.cast_mul,Int.cast_natCast] using hz)
  rw [Nat.cast_mul] at raw
  exact (mul_dvd_mul_iff_right (by exact_mod_cast kpos.ne' : (k:ℤ)≠0)).mp raw

def fibAdd (R : Type*) [AddCommGroup R] : (R × R) ≃+ (R × R) where
  toEquiv := fibPerm R
  map_add' := by rintro ⟨x,y⟩ ⟨a,b⟩; apply Prod.ext <;> simp [fibPerm] <;> abel

theorem same_order {R : Type*} [AddCommGroup R] [Finite R] {v w : R × R}
    (h : (fibPerm R).SameCycle v w) : addOrderOf v = addOrderOf w := by
  obtain ⟨k,rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',Equiv.Perm.mul_apply]
    exact ih.trans ((fibAdd R).addOrderOf_eq _).symm

end FibonacciNorm

namespace FibonacciNorm

abbrev Cycle (d : ℕ) := Quotient (Equiv.Perm.SameCycle.setoid (fibPerm (ZMod d)))

private theorem powers_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+ S)
    (k : ℕ) (x : PrimVec R) :
    (f.prodMap f) (((primPerm R)^k) x).val = ((fibPerm S)^k) ((f.prodMap f) x.val) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ' (primPerm R),pow_succ' (fibPerm S),Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,←ih]
    apply Prod.ext
    · rfl
    · exact f.map_add _ _

private def cycleMap {d n : ℕ} [NeZero d] (f : ZMod d →+ ZMod n) :
    PrimCycle d → Cycle n :=
  Quotient.map (fun v : PrimVec (ZMod d) => (f.prodMap f) v.val) (by
    intro a b h
    obtain ⟨k,hk⟩ := (show (primPerm (ZMod d)).SameCycle a b from h).exists_nat_pow_eq
    refine ⟨(k:ℤ),?_⟩
    rw [zpow_natCast,←powers_map,hk])

private theorem cycleMap_injective {d n : ℕ} [NeZero d] [NeZero n]
    (f : ZMod d →+ ZMod n) (inj : Function.Injective f) : Function.Injective (cycleMap f) := by
  intro C D
  induction C using Quotient.inductionOn with
  | _ a =>
    induction D using Quotient.inductionOn with
    | _ b =>
      intro eq
      have h : (fibPerm (ZMod n)).SameCycle ((f.prodMap f) a.val) ((f.prodMap f) b.val) :=
        Quotient.exact eq
      obtain ⟨k,hk⟩ := h.exists_nat_pow_eq
      apply Quotient.sound
      refine ⟨(k:ℤ),?_⟩
      rw [zpow_natCast]
      apply Subtype.ext
      exact (inj.prodMap inj) ((powers_map f k a).trans hk)

private noncomputable def cycleOrder (n : ℕ) [NeZero n] : Cycle n → ℕ :=
  Quotient.lift addOrderOf (fun _ _ h => same_order h)

private theorem map_order {d n : ℕ} [NeZero d] [NeZero n] (f : ZMod d →+ ZMod n)
    (inj : Function.Injective f) (C : PrimCycle d) : cycleOrder n (cycleMap f C) = d := by
  induction C using Quotient.inductionOn with
  | _ a =>
    change addOrderOf ((f.prodMap f) a.val) = d
    exact (addOrderOf_injective (f.prodMap f) (inj.prodMap inj) _).trans (primitive_order d a)

/-- Primitive cycles at different divisors give disjoint sets of cycles at
the ambient modulus. -/
theorem divisor_strata (n : ℕ) [NeZero n] :
    (∑ d ∈ n.divisors, Nat.card (PrimCycle d)) ≤ Nat.card (Cycle n) := by
  classical
  letI (d : ↥n.divisors) : NeZero d.val :=
    ⟨(Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors d.property) (NeZero.pos n)).ne'⟩
  have ex (d : ↥n.divisors) := scale_exists (NeZero.pos n) (Nat.dvd_of_mem_divisors d.property)
  let f (d : ↥n.divisors) := (ex d).choose
  have inj (d : ↥n.divisors) : Function.Injective (f d) := (ex d).choose_spec
  let embed (z : Σ d : ↥n.divisors, PrimCycle d.val) := cycleMap (f z.1) z.2
  have one : Function.Injective embed := by
    rintro ⟨d,C⟩ ⟨e,D⟩ eq
    have same : d=e := by
      apply Subtype.ext
      calc
        _ = cycleOrder n (cycleMap (f d) C) := (map_order _ (inj d) C).symm
        _ = cycleOrder n (cycleMap (f e) D) := congrArg (cycleOrder n) eq
        _ = _ := map_order _ (inj e) D
    subst e
    exact congrArg (Sigma.mk d) (cycleMap_injective _ (inj d) eq)
  have bound := Nat.card_le_card_of_injective embed one
  rw [Nat.card_sigma] at bound
  calc
    _ = ∑ d : ↥n.divisors, Nat.card (PrimCycle d.val) := (Finset.sum_coe_sort n.divisors (fun d => Nat.card (PrimCycle d))).symm
    _ ≤ _ := bound

/-- The same bounded natural-number orbit encoding as in the A015134
registry statement, credited there to jsnider3. -/
def stepNat (n : ℕ) (v : ℕ × ℕ) : ℕ × ℕ := (v.2,(v.1+v.2)%n)

def orbitNat (n : ℕ) (v : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (n*n)).image (fun k => (stepNat n)^[k] v)

def countNat (n : ℕ) : ℕ := ((Finset.range n ×ˢ Finset.range n).image (orbitNat n)).card

private def residues (n : ℕ) (v : ℕ × ℕ) : ZMod n × ZMod n := (v.1,v.2)

private theorem step_cast (n k : ℕ) (v : ℕ × ℕ) :
    residues n ((stepNat n)^[k] v) = ((fibPerm (ZMod n))^k) (residues n v) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',pow_succ',Equiv.Perm.mul_apply,←ih]
    apply Prod.ext
    · rfl
    · simp [residues,stepNat,fibPerm]

/-- The natural-number orbit table contains a separate entry for each
cycle of the Fibonacci permutation. -/
theorem cycle_le_count (n : ℕ) [NeZero n] : Nat.card (Cycle n) ≤ countNat n := by
  classical
  let cells := (Finset.range n ×ˢ Finset.range n).image (orbitNat n)
  let v (C : Cycle n) : ℕ × ℕ := (C.out.1.val,C.out.2.val)
  have cast (C : Cycle n) : residues n (v C) = C.out := by simp [residues,v]
  let encode (C : Cycle n) : ↥cells := ⟨orbitNat n (v C),Finset.mem_image.mpr
    ⟨v C,Finset.mem_product.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _),Finset.mem_range.mpr (ZMod.val_lt _)⟩,rfl⟩⟩
  have inj : Function.Injective encode := by
    intro A B eq
    have mem : v B ∈ orbitNat n (v B) := Finset.mem_image.mpr
      ⟨0,Finset.mem_range.mpr (Nat.mul_pos (NeZero.pos _) (NeZero.pos _)),by simp⟩
    have same : orbitNat n (v A) = orbitNat n (v B) := congrArg Subtype.val eq
    rw [←same] at mem
    obtain ⟨k,_,hk⟩ := Finset.mem_image.mp mem
    have rel : (fibPerm (ZMod n)).SameCycle A.out B.out := by
      refine ⟨(k:ℤ),?_⟩
      rw [zpow_natCast,←cast A,←step_cast,hk,cast B]
    exact (Quotient.out_eq A).symm.trans ((Quotient.sound rel).trans (Quotient.out_eq B))
  have h := Nat.card_le_card_of_injective encode inj
  simpa only [Nat.card_eq_fintype_card (α := ↥cells),Fintype.card_coe,cells,countNat] using h

/-- Summing the primitive bounds implies the exact lower bound in the
registry's bounded-orbit formulation. -/
theorem nutt_of_primitive (primitive : ∀ d : ℕ, 1<d → d.totient ≤ 2*Nat.card (PrimCycle d))
    (n : ℕ) (hn : 1 ≤ n) : ((n:ℚ)+1)/2 ≤ countNat n := by
  classical
  letI : NeZero n := ⟨by omega⟩
  have first : 1 ≤ Nat.card (PrimCycle 1) := by
    letI : Nonempty (PrimVec (ZMod 1)) := ⟨⟨(0,0),0,0,Subsingleton.elim _ _⟩⟩
    letI : Nonempty (PrimCycle 1) := ⟨Quotient.mk _ (Classical.choice (inferInstance : Nonempty (PrimVec (ZMod 1))))⟩
    exact Nat.card_pos
  have hsum : (∑ d ∈ n.divisors, (d.totient+(if d=1 then 1 else 0))) ≤
      ∑ d ∈ n.divisors,2*Nat.card (PrimCycle d) := by
    apply Finset.sum_le_sum
    intro d hd
    by_cases one : d=1
    · subst d; simp; omega
    · have pos := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) (NeZero.pos n)
      simpa [one] using primitive d (by omega)
  rw [Finset.sum_add_distrib,Nat.sum_totient,←Finset.mul_sum] at hsum
  have ones : (∑ d ∈ n.divisors, if d=1 then 1 else 0) = 1 := by simp [Nat.one_mem_divisors,NeZero.ne n]
  rw [ones] at hsum
  have target := hsum.trans (Nat.mul_le_mul_left 2 ((divisor_strata n).trans (cycle_le_count n)))
  have rat : (n:ℚ)+1 ≤ 2*(countNat n:ℚ) := by exact_mod_cast target
  linarith

end FibonacciNorm

namespace FibonacciNorm

theorem fib_map {R S : Type*} [AddCommGroup R] [AddCommGroup S] (f : R →+ S)
    (v : R × R) (k : ℕ) :
    (f.prodMap f) (((fibPerm R)^k) v) = ((fibPerm S)^k) ((f.prodMap f) v) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ' (fibPerm R),pow_succ' (fibPerm S),Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,←ih]
    apply Prod.ext
    · rfl
    · exact f.map_add _ _

def pairNorm {R : Type*} [CommRing R] (v : R × R) := norm v.1 v.2

private theorem pairNorm_step {R : Type*} [CommRing R] (v : R × R) :
    pairNorm (fibPerm R v) = -pairNorm v := norm_step _ _

theorem norm_on_orbit {R : Type*} [CommRing R] (v : R × R) (k : ℕ) :
    pairNorm (((fibPerm R)^k) v) = (-1:R)^k*pairNorm v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ' (fibPerm R),Equiv.Perm.mul_apply]
    rw [pairNorm_step,ih,pow_succ]
    ring

theorem tangent_transport (m : ℕ) (a b : ℤ) (k : ℕ)
    (h : (fibPerm (ZMod (5*m))^k) ((a:ZMod (5*m)),3*(a:ZMod (5*m))) =
      ((b:ZMod (5*m)),3*(b:ZMod (5*m)))) :
    (b:ZMod (5*m))^2 = (-1:ZMod (5*m))^k * (a:ZMod (5*m))^2 := by
  let v := (fibPerm ℤ ^ k) (a,3*a)
  let red := Int.castAddHom (ZMod (5*m))
  have endp : (red.prodMap red) v = (red b,red (3*b)) := by
    change (red.prodMap red) ((fibPerm ℤ ^ k) (a,3*a)) = _
    rw [fib_map]
    simpa [red,AddMonoidHom.prodMap] using h
  have hx : (b:ZMod (5*m)) = (v.1:ZMod (5*m)) := (congrArg Prod.fst endp).symm
  have hy : ((3*b:ℤ):ZMod (5*m)) = (v.2:ZMod (5*m)) := (congrArg Prod.snd endp).symm
  obtain ⟨r,hr⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hx
  obtain ⟨s,hs⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hy
  push_cast at hr hs
  have x : v.1 = b+5*m*r := by linarith
  have y : v.2 = 3*b+5*m*s := by linarith
  have div : 25*(m:ℤ) ∣ pairNorm v-5*b^2 := by
    have d := lift_independent b 0 r s (m:ℤ)
    have h0 : norm b (3*b)=5*b^2 := by unfold norm; ring
    simpa only [pairNorm,x,y,mul_zero,add_zero,h0] using d
  have id : pairNorm v = (-1:ℤ)^k*(5*a^2) := by
    rw [show pairNorm v=(-1:ℤ)^k*pairNorm (a,3*a) from norm_on_orbit _ _]
    dsimp [pairNorm,norm]; ring
  have cancel : (5:ℤ)*(5*m) ∣ 5*((-1:ℤ)^k*a^2-b^2) := by
    rw [id] at div
    convert div using 1 <;> ring
  have reduced := (mul_dvd_mul_iff_left (by decide : (5:ℤ) ≠ 0)).mp cancel
  apply sub_eq_zero.mp
  have dz : ((((-1:ℤ)^k*a^2-b^2):ℤ):ZMod (5*m))=0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by exact_mod_cast reduced)
  push_cast at dz
  linear_combination -dz

def squareHom (b : ℕ) : (ZMod b)ˣ →* (ZMod b)ˣ where
  toFun u := u^2
  map_one' := one_pow _
  map_mul' x y := mul_pow x y _

abbrev SquareUnits (b : ℕ) := (squareHom b).range

theorem units_le_twice_squares (e : ℕ) :
    (5^(e+1)).totient ≤ 2*Nat.card (SquareUnits (5^(e+1))) := by
  classical
  let b := 5^(e+1)
  let U := (ZMod b)ˣ
  letI : IsCyclic U := ZMod.isCyclic_units_of_prime_pow 5 (by decide) (by decide) _
  let f := squareHom b
  have ker : Nat.card f.ker ≤ 2 := by
    let S := Finset.univ.filter (fun x : U => x^2=1)
    let emb (x : f.ker) : ↥S := ⟨x.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,x.property⟩⟩
    have emb_inj : Function.Injective emb := by
      intro a b eq
      apply Subtype.ext
      exact congrArg (fun x : ↥S => x.val) eq
    have h := Nat.card_le_card_of_injective emb emb_inj
    have bound : S.card ≤ 2 := IsCyclic.card_pow_eq_one_le (by decide)
    simpa only [Nat.card_eq_fintype_card (α:=↥S),Fintype.card_coe] using h.trans
      (show Nat.card (↥S) ≤ 2 by simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using bound)
  have size := Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv] at size
  have src : b.totient = Nat.card U := by
    rw [Nat.card_eq_fintype_card]; exact (ZMod.card_units_eq_totient b).symm
  calc
    _ = Nat.card U := src
    _ = _ := size
    _ ≤ Nat.card (SquareUnits b)*2 := Nat.mul_le_mul_left _ ker
    _ = _ := Nat.mul_comm ..

end FibonacciNorm

namespace FibonacciNorm

private def seed {R : Type*} [CommRing R] (lane : Bool) (t : R) : R × R :=
  if lane then (t,3*t) else (0,t)

private theorem seed_primitive {R : Type*} [CommRing R] (lane : Bool) (t : Rˣ) :
    Primitive (seed lane (t:R)) := by
  cases lane with
  | false => exact ⟨0,↑(t⁻¹),by simp [seed]⟩
  | true => exact ⟨↑(t⁻¹),0,by simp [seed]⟩

@[simp] private theorem seed_norm_false {R : Type*} [CommRing R] (t : R) :
    pairNorm (seed false t) = t^2 := by simp [seed,pairNorm,norm]

@[simp] private theorem seed_norm_true {R : Type*} [CommRing R] (t : R) :
    pairNorm (seed true t) = 5*t^2 := by simp [seed,pairNorm,norm]; ring

/-- The two families remain disjoint and each of their square labels
changes by the same sign as the ordinary norm at the other primes. -/
theorem seed_transport (m : ℕ) [NeZero m] (left right : Bool)
    (a b : (ZMod (5*m))ˣ) (k : ℕ)
    (h : (fibPerm (ZMod (5*m))^k) (seed left (a:ZMod (5*m))) = seed right (b:ZMod (5*m))) :
    right=left ∧ (b:ZMod (5*m))^2 = (-1:ZMod (5*m))^k*(a:ZMod (5*m))^2 := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  have energy := norm_on_orbit (seed left (a:ZMod (5*m))) k
  rw [h] at energy
  let f : ZMod (5*m) →+* ZMod 5 := ZMod.castHom (dvd_mul_right 5 m) _
  have an : f a ≠ 0 := (a.isUnit.map f).ne_zero
  have bn : f b ≠ 0 := (b.isUnit.map f).ne_zero
  have zero : (5:ZMod 5)=0 := by decide
  have f5 : f 5=0 := by
    change f ((5:ℕ):ZMod (5*m))=0
    rw [map_natCast]; exact zero
  cases left <;> cases right
  · exact ⟨rfl,by simpa using energy⟩
  · simp only [seed_norm_false,seed_norm_true] at energy
    have eq := congrArg f energy
    simp [map_mul,map_pow,f5,zero,an] at eq
  · simp only [seed_norm_false,seed_norm_true] at energy
    have eq := congrArg f energy
    simp [map_mul,map_pow,f5,zero,bn] at eq
  · refine ⟨rfl,?_⟩
    have h' := tangent_transport m (a:ZMod (5*m)).val (b:ZMod (5*m)).val k (by
      simpa [seed] using h)
    simpa only [Int.cast_natCast,ZMod.natCast_zmod_val] using h'

private def combine {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    (f : R ≃+* A × B) (v : PrimVec A) (w : PrimVec B) : PrimVec R :=
  ⟨(f.symm (v.val.1,w.val.1),f.symm (v.val.2,w.val.2)),by
    obtain ⟨a,b,hv⟩ := v.property
    obtain ⟨c,d,hw⟩ := w.property
    refine ⟨f.symm (a,c),f.symm (b,d),f.injective ?_⟩
    simp only [map_add,map_mul,f.apply_symm_apply,map_one]
    exact Prod.ext hv hw⟩

private abbrev Parameters (b c : ℕ) := Bool × (ZMod c)ˣ × SquareUnits b

private def label {b c : ℕ} (v : Parameters b c) : Bool × ZMod c × ZMod b :=
  (v.1,(v.2.1 : ZMod c),(v.2.2.val : ZMod b))

private theorem label_injective (b c : ℕ) : Function.Injective (@label b c) := by
  rintro ⟨i,u,s⟩ ⟨j,v,t⟩ eq
  have hi := congrArg Prod.fst eq
  have hu := congrArg (fun z => z.2.1) eq
  have hs := congrArg (fun z => z.2.2) eq
  exact Prod.ext hi (Prod.ext (Units.ext hu) (Subtype.ext (Units.ext hs)))

private noncomputable def root {b : ℕ} (s : SquareUnits b) : (ZMod b)ˣ := s.property.choose

private theorem root_squared {b : ℕ} (s : SquareUnits b) : ((root s):ZMod b)^2 = (s.val:ZMod b) :=
  congrArg (fun x : (ZMod b)ˣ => (x:ZMod b)) s.property.choose_spec

private noncomputable def coprimeSeed {c : ℕ} [NeZero c] (hc : ¬5 ∣ c) (u : (ZMod c)ˣ) : PrimVec (ZMod c) := by
  let h := unit_at_coprime_modulus c (NeZero.pos _) hc u
  let x := h.choose
  let y := h.choose_spec.choose
  exact ⟨(x,y),primitive_of_norm (h.choose_spec.choose_spec ▸ u.isUnit)⟩

private theorem coprimeSeed_energy {c : ℕ} [NeZero c] (hc : ¬5 ∣ c) (u : (ZMod c)ˣ) :
    pairNorm (coprimeSeed hc u).val = u := (unit_at_coprime_modulus c (NeZero.pos _) hc u).choose_spec.choose_spec

private theorem sign_integers (k : ℕ) : (-1:ℤ)^k=1 ∨ (-1:ℤ)^k= -1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ]; obtain h | h := ih <;> simp [h]

end FibonacciNorm

namespace FibonacciNorm

/-- The ramified prime contributes two disjoint families of primitive
cycles. Their signed invariants pair up simultaneously in both CRT factors. -/
theorem ramified_cycle_bound (e c : ℕ) [NeZero c] (hc : ¬5 ∣ c) :
    (c*(5*5^e)).totient ≤ 2*Nat.card (PrimCycle (c*(5*5^e))) := by
  classical
  let m := 5^e
  let b := 5*m
  have bp : b=5^(e+1) := (pow_succ' ..).symm
  letI : NeZero m := ⟨by dsimp [m]; positivity⟩
  letI : NeZero b := ⟨by dsimp [b,m]; positivity⟩
  have cop : c.Coprime b := by
    rw [bp]
    exact ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr hc).symm.pow_right _
  let F := ZMod.chineseRemainder cop
  let g := (RingHom.fst (ZMod c) (ZMod b)).comp F.toRingHom
  let h := (RingHom.snd (ZMod c) (ZMod b)).comp F.toRingHom
  let S (i : Parameters b c) : PrimVec (ZMod (c*b)) := combine F (coprimeSeed hc i.2.1)
    ⟨seed i.1 ((root i.2.2):ZMod b),seed_primitive i.1 (root i.2.2)⟩
  have projA (i : Parameters b c) :
      (g.toAddMonoidHom.prodMap g.toAddMonoidHom) (S i).val = (coprimeSeed hc i.2.1).val := by
    apply Prod.ext <;> simp [S,combine,g,AddMonoidHom.prodMap]
  have projB (i : Parameters b c) :
      (h.toAddMonoidHom.prodMap h.toAddMonoidHom) (S i).val = seed i.1 ((root i.2.2):ZMod b) := by
    apply Prod.ext <;> simp [S,combine,h,AddMonoidHom.prodMap]
  let f (i : Parameters b c) : PrimCycle (c*b) := Quotient.mk _ (S i)
  have bound := card_by_two f label (label_injective b c)
    (fun z : Bool × ZMod c × ZMod b => (z.1,-z.2.1,-z.2.2)) (by
      intro i j eq
      have same : (primPerm (ZMod (c*b))).SameCycle (S j) (S i) := Quotient.exact eq.symm
      obtain ⟨k,hk⟩ := same.exists_nat_pow_eq
      have a := powers_map g.toAddMonoidHom k (S j)
      have b' := powers_map h.toAddMonoidHom k (S j)
      rw [hk,projA,projA] at a
      rw [hk,projB,projB] at b'
      have ac := norm_on_orbit (coprimeSeed hc j.2.1).val k
      rw [←a,coprimeSeed_energy,coprimeSeed_energy] at ac
      obtain ⟨lane,bb⟩ := seed_transport m j.1 i.1 (root j.2.2) (root i.2.2) k b'.symm
      change ((root i.2.2):ZMod b)^2=(-1:ZMod b)^k*((root j.2.2):ZMod b)^2 at bb
      rw [root_squared,root_squared] at bb
      obtain sign | sign := sign_integers k
      · have sa : (-1:ZMod c)^k=1 := by simpa using congrArg (fun z : ℤ => (z:ZMod c)) sign
        have sb : (-1:ZMod b)^k=1 := by simpa using congrArg (fun z : ℤ => (z:ZMod b)) sign
        left
        exact Prod.ext lane (Prod.ext (by simpa [label,sa] using ac) (by simpa [label,sb] using bb))
      · have sa : (-1:ZMod c)^k= -1 := by simpa using congrArg (fun z : ℤ => (z:ZMod c)) sign
        have sb : (-1:ZMod b)^k= -1 := by simpa using congrArg (fun z : ℤ => (z:ZMod b)) sign
        right
        exact Prod.ext lane (Prod.ext (by simpa [label,sa] using ac) (by simpa [label,sb] using bb)))
  have squares : b.totient≤2*Nat.card (SquareUnits b) := by rw [bp]; exact units_le_twice_squares e
  have cu : Nat.card (ZMod c)ˣ=c.totient := by rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient]
  change (c*b).totient ≤ _
  rw [Nat.totient_mul cop]
  calc
    _ ≤ c.totient*(2*Nat.card (SquareUnits b)) := Nat.mul_le_mul_left _ squares
    _ = Nat.card (Parameters b c) := by simp [Parameters,Nat.card_prod,cu]; ring
    _ ≤ _ := bound

/-- Elliot Nutt's lower bound, for exactly the bounded natural-number
orbit count that defines OEIS A015134 in the registry. -/
theorem nutt (n : ℕ) (hn : 1 ≤ n) : ((n:ℚ)+1)/2 ≤ countNat n := by
  refine nutt_of_primitive ?_ n hn
  intro d hd
  letI : NeZero d := ⟨by omega⟩
  by_cases cop : ¬5∣d
  · exact unramified_cycle_bound d cop
  obtain ⟨e,c,hc,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (NeZero.ne d) 5 (by decide)
  cases e with
  | zero => simp only [pow_zero,one_mul] at eq; exact False.elim (cop (eq ▸ hc))
  | succ e =>
    have hcpos : c ≠ 0 := by intro z; simp [z] at eq; omega
    letI : NeZero c := ⟨hcpos⟩
    rw [eq,pow_succ',Nat.mul_comm (5*5^e) c]
    exact ramified_cycle_bound e c hc

end FibonacciNorm

theorem OMA.solution : OMA.R_oeis_a015134_R1.H3 := by
  intro n hn
  exact FibonacciNorm.nutt n hn
