import OMAStatements.S_oeis_a233332
import Mathlib

/-! Full proof of Jeffery’s rhombus-corona congruence by @NOELOO6. -/

/-! # Bounded compositions in Jeffery's first-corona counting formula -/

namespace Conjectures.Corona
open Finset
noncomputable section

abbrev Good (n a : ℕ) := {c : Composition a // c.blocks.all (fun j => decide (j ≤ n-1)) = true}

def boundedCount (n a : ℕ) : ℕ := Fintype.card (Good n a)

lemma good_iff {n a : ℕ} (c : Composition a) :
    c.blocks.all (fun j => decide (j ≤ n-1)) = true ↔ ∀ j ∈ c.blocks, j ≤ n-1 := by simp

lemma small_count {n a : ℕ} (ha : a<n) : boundedCount n a = 2^(a-1) := by
  classical
  have h : ∀ c : Composition a, c.blocks.all (fun j => decide (j ≤ n-1)) = true :=
    fun c => (good_iff c).mpr (fun j hj => by have := c.blocks_le hj; omega)
  let e : Good n a ≃ Composition a :=
    { toFun := Subtype.val
      invFun := fun c => ⟨c,h c⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Fintype.card_congr e).trans (composition_card a)

private lemma good_heq {n a b : ℕ} (ha : a=b) {x : Good n a} {y : Good n b}
    (he : x.val.blocks=y.val.blocks) : HEq x y := by
  subst b
  exact heq_of_eq (Subtype.ext (Composition.ext he))

/-- In a composition of s+n-1, removing its first block leaves a composition
of s+i, where i counts backwards from the maximal allowed block length. -/
private def splitFirst {n : ℕ} (hn : 2≤n) (s : ℕ) :
    Good n (s+(n-1)) ≃ (i : Fin (n-1)) × Good n (s+i.val) where
  toFun c := by
    let L := c.val.blocks
    have hsum : L.sum = s+(n-1) := c.val.blocks_sum
    have hne : L≠[] := by intro he; simp [he] at hsum; omega
    have hmem : L.headI ∈ L := by cases hh : L with
                                     | nil => contradiction
                                     | cons a t => simp
    have hpos : 0<L.headI := c.val.blocks_pos hmem
    have hle := (good_iff c.val).mp c.property _ hmem
    let i : Fin (n-1) := ⟨n-1-L.headI,by omega⟩
    refine ⟨i,⟨⟨L.tail,?_,?_⟩,?_⟩⟩
    · intro j hj
      exact c.val.blocks_pos (List.mem_of_mem_tail hj)
    · have := List.headI_add_tail_sum L
      dsimp only [i]
      omega
    · apply (good_iff _).mpr
      intro j hj
      exact (good_iff c.val).mp c.property _ (List.mem_of_mem_tail hj)
  invFun p := by
    let h := n-1-p.1.val
    refine ⟨⟨h::p.2.val.blocks,?_,?_⟩,?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl|ht
      · dsimp [h]; have := p.1.isLt; omega
      · exact p.2.val.blocks_pos ht
    · simp only [List.sum_cons,Composition.blocks_sum]
      dsimp [h]; have := p.1.isLt; omega
    · apply (good_iff _).mpr
      intro j hj
      rcases List.mem_cons.mp hj with rfl|ht
      · exact Nat.sub_le _ _
      · exact (good_iff _).mp p.2.property _ ht
  left_inv c := by
    apply Subtype.ext
    apply Composition.ext
    change (n-1-(n-1-c.val.blocks.headI)) :: c.val.blocks.tail = c.val.blocks
    obtain ⟨v,hv⟩ := c
    obtain ⟨l,hl,hs⟩ := v
    cases l with
    | nil => simp at hs; omega
    | cons a t =>
      change (n-1-(n-1-a))::t=a::t
      have hb : a≤n-1 := by simpa using ((good_iff _).mp hv a (by simp))
      congr 1; omega
  right_inv := by
    rintro ⟨i,c⟩
    apply Sigma.ext
    · apply Fin.ext
      change n-1-(n-1-i.val)=i.val
      have := i.isLt; omega
    · apply good_heq (by
        change s+(n-1-(n-1-i.val)) = s+i.val
        have := i.isLt; omega)
      rfl

theorem sliding_window {n : ℕ} (hn : 2≤n) (s : ℕ) :
    boundedCount n (s+(n-1)) = ∑ i ∈ range (n-1), boundedCount n (s+i) := by
  unfold boundedCount
  rw [Fintype.card_congr (splitFirst hn s), Fintype.card_sigma,Fin.sum_univ_eq_sum_range (fun i => Fintype.card (Good n (s+i)))]

theorem count_step {n : ℕ} (hn : 2≤n) (s : ℕ) :
    boundedCount n (s+n) + boundedCount n s = 2*boundedCount n (s+(n-1)) := by
  have h := sliding_window hn (s+1)
  have h2 := sliding_window hn s
  have w : s+1+(n-1)= s+n := by omega
  rw [w] at h
  have h3 : (∑ i ∈ range (n-1),boundedCount n (s+1+i)) + boundedCount n s =
      (∑ i ∈ range (n-1),boundedCount n (s+i)) + boundedCount n (s+(n-1)) := by
    have he := Finset.sum_range_succ' (fun i => boundedCount n (s+i)) (n-1)
    rw [Finset.sum_range_succ] at he
    simpa only [Nat.add_zero,Nat.add_right_comm s 1, Nat.add_assoc] using he.symm
  omega

theorem count_at {n : ℕ} (hn : 2≤n) : boundedCount n n + 1 = 2^(n-1) := by
  have h := count_step hn 0
  simp only [Nat.zero_add,small_count (show 0<n by omega),Nat.zero_sub,pow_zero,
    small_count (show n-1<n by omega)] at h
  rw [show n-1=(n-1-1)+1 by omega,pow_succ]
  omega

theorem high_dvd {n r : ℕ} (hn : 2≤n) (hr : r<n) :
    2^(r-1) ∣ boundedCount n (n+r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h := count_step hn (r+1)
    rw [show r+1+n=n+(r+1) by omega, show r+1+(n-1)=n+r by omega,
      small_count hr] at h
    obtain ⟨z,hz⟩ := ih (by omega)
    cases r with
    | zero => simp
    | succ r =>
      simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero] at h hz ⊢
      have he : 2^(r+1) ∣ 2*boundedCount n (n+(r+1)) := by
        rw [hz,pow_succ]
        exact ⟨z,by ring⟩
      rw [←h] at he
      exact (Nat.dvd_add_iff_left (dvd_refl _)).mpr he

end
end Conjectures.Corona

/-! # Divisibility of angle weights and half-turn symmetry -/

namespace Conjectures.Corona
open Finset
noncomputable section

def ways (n : ℕ) (a : ℤ) : ℕ := if a<0 then 0 else boundedCount n a.toNat

def residue (n : ℕ) (a : ℤ) : ℕ :=
  if a < (n : ℤ) then a.toNat else a.toNat-n

lemma angle_dvd {n : ℕ} (hn : 2≤n) {a : ℤ} (ha : 0≤a) (hb : a<2*(n:ℤ)) :
    2^(residue n a - 1) ∣ ways n a := by
  rw [ways,if_neg (by omega)]
  by_cases hh : a<(n:ℤ)
  · simp [residue,hh,small_count (show a.toNat<n by omega)]
  · rw [residue,if_neg hh]
    have hx : n+(a.toNat-n) = a.toNat := by omega
    simpa only [hx] using (high_dvd hn (r:=a.toNat-n) (by omega))

def weight (n k x y u v : ℕ) : ℕ :=
  ways n ((k:ℤ)+v-x) * ways n ((n:ℤ)-k+x-y) *
  ways n ((k:ℤ)+y-u) * ways n ((n:ℤ)-k+u-v)

lemma weight_turn (n k x y u v : ℕ) : weight n k x y u v = weight n k u v x y := by
  unfold weight; ring

lemma off_dvd {n k x y u v : ℕ} (hn : 4≤n) (hk : 1≤k) (hk' : k<n)
    (hx : x<n-1) (hy : y<n-1) (hu : u<n-1) (hv : v<n-1) (hne : x≠u ∨ y≠v) :
    2^(n-4) ∣ weight n k x y u v := by
  let a : ℤ := (k:ℤ)+v-x
  let b : ℤ := (n:ℤ)-k+x-y
  let c : ℤ := (k:ℤ)+y-u
  let d : ℤ := (n:ℤ)-k+u-v
  change 2^(n-4) ∣ ways n a * ways n b * ways n c * ways n d
  by_cases ha : a<0
  · simp [ways,ha]
  by_cases hb : b<0
  · simp [ways,hb]
  by_cases hc : c<0
  · simp [ways,hc]
  by_cases hd : d<0
  · simp [ways,hd]
  have hall : a+b+c+d=2*(n:ℤ) := by dsimp [a,b,c,d]; ring
  have hab : a+b=(n:ℤ)+v-y := by dsimp [a,b]; ring
  have hbc : b+c=(n:ℤ)+x-u := by dsimp [b,c]; ring
  have htop : a<2*(n:ℤ) ∧ b<2*(n:ℤ) ∧ c<2*(n:ℤ) ∧ d<2*(n:ℤ) := by
    dsimp [a,b,c,d]; omega
  have hl : n-4 ≤ (residue n a-1)+(residue n b-1)+(residue n c-1)+(residue n d-1) := by
    unfold residue
    split_ifs <;> omega
  apply dvd_trans (pow_dvd_pow 2 hl)
  simp only [pow_add]
  exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
    (angle_dvd (by omega) (by omega) htop.1) (angle_dvd (by omega) (by omega) htop.2.1))
    (angle_dvd (by omega) (by omega) htop.2.2.1)) (angle_dvd (by omega) (by omega) htop.2.2.2)

abbrev Modulus (n : ℕ) := ZMod (2^(n-3))

lemma vanish_cast {n z : ℕ} (hd : 2^(n-3) ∣ z) : (z : Modulus n)=0 :=
  (ZMod.natCast_eq_zero_iff ..).mpr hd

lemma turn_cancel {n k x y u v : ℕ} (hn : 4≤n) (hk : 1≤k) (hk' : k<n)
    (hx : x<n-1) (hy : y<n-1) (hu : u<n-1) (hv : v<n-1) (hne : x≠u ∨ y≠v) :
    (weight n k x y u v : Modulus n) + weight n k u v x y = 0 := by
  rw [←weight_turn n k x y u v, ←Nat.cast_add]
  apply vanish_cast
  have hd := off_dvd hn hk hk' hx hy hu hv hne
  obtain ⟨z,hz⟩ := hd
  rw [hz,show n-3=(n-4)+1 by omega,pow_succ]
  exact ⟨z,by ring⟩

lemma fixed_cast {n k x y : ℕ} (hn : 4≤n) :
    (weight n k x y x y : Modulus n) =
      if (k:ℤ)+y-x=0 ∨ (k:ℤ)+y-x=n then 1 else 0 := by
  let a : ℤ := (k:ℤ)+y-x
  have he : (n:ℤ)-k+x-y=n-a := by dsimp [a]; ring
  change ((ways n a * ways n ((n:ℤ)-k+x-y) * ways n a * ways n ((n:ℤ)-k+x-y) : ℕ) : Modulus n) =
      if a=0 ∨ a=n then 1 else 0
  rw [he]
  have wz : ways n 0 = 1 := by simp [ways,small_count (show 0<n by omega)]
  have wn : (ways n (n:ℤ) : Modulus n) = -1 := by
    have cc := congrArg (fun z : ℕ => (z : Modulus n)) (count_at (by omega : 2≤n))
    have hp : ((2^(n-1) : ℕ) : Modulus n)=0 := vanish_cast (pow_dvd_pow 2 (by omega))
    rw [hp,Nat.cast_add,Nat.cast_one] at cc
    simp only [ways,Int.natCast_nonneg,not_lt.mpr (Int.natCast_nonneg n),if_false, Int.toNat_natCast]
    linear_combination cc
  by_cases h : a=0 ∨ a=n
  · rw [if_pos h]
    rcases h with h|h
    · rw [h,sub_zero,wz]; push_cast; rw [wn]; ring
    · rw [h,sub_self,wz]; push_cast; rw [wn]; ring
  rw [if_neg h]
  by_cases hh : a<0
  · simp [ways,hh]
  by_cases hh' : (n:ℤ)-a<0
  · simp [ways,hh']
  have ha : 0<a ∧ a<(n:ℤ) := by omega
  apply vanish_cast
  simp only [ways,if_neg hh,if_neg hh',
    small_count (show a.toNat<n by omega),small_count (show ((n:ℤ)-a).toNat<n by omega)]
  simp only [←pow_add]
  apply pow_dvd_pow
  omega

end
end Conjectures.Corona

/-! # The half-turn on four core parameters -/

namespace Conjectures.Corona
open Finset
noncomputable section

lemma half_turn_sum {ι R : Type*} [Fintype ι] [CommRing R]
    (f : ι → ι → R) (hf : ∀ i j, i≠j → f i j+f j i=0) :
    (∑ i, ∑ j, f i j) = ∑ i, f i i := by
  classical
  have hs (s : Finset ι) : (∑ i ∈ s, ∑ j ∈ s, f i j) = ∑ i ∈ s, f i i := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp only [sum_insert ha,sum_add_distrib,ih]
      have he : (∑ j ∈ s, f a j) + ∑ j ∈ s, f j a = 0 := by
        rw [←sum_add_distrib]
        exact sum_eq_zero (fun j hj => hf a j (fun h => ha (h ▸ hj)))
      linear_combination he
  exact hs univ

abbrev Point (n : ℕ) := Fin (n-1) × Fin (n-1)

def core (n k : ℕ) (p q : Point n) := weight n k p.1.val p.2.val q.1.val q.2.val

private lemma single_in_row {n k : ℕ} (hn : 4≤n) (hk1 : 1≤k) (hk : k<n) (y : Fin (n-1)) :
    (∑ x : Fin (n-1), if (k:ℤ)+y.val-x.val=0 ∨ (k:ℤ)+y.val-x.val=n
      then (1:Modulus n) else 0) =
      if y.val=n-1-k then 0 else 1 := by
  classical
  have hy := y.isLt
  by_cases he : y.val=n-1-k
  · rw [if_pos he]
    apply sum_eq_zero
    intro x _
    have := x.isLt
    rw [if_neg (by omega)]
  rw [if_neg he]
  by_cases hs : k+y.val<n-1
  · let u : Fin (n-1) := ⟨k+y.val,hs⟩
    have h (x : Fin (n-1)) : ((k:ℤ)+y.val-x.val=0 ∨ (k:ℤ)+y.val-x.val=n) ↔ x=u := by
      rw [Fin.ext_iff]
      change _ ↔ x.val=k+y.val
      have := x.isLt; omega
    simp_rw [h]
    simp
  · have hz : n≤k+y.val := by omega
    let u : Fin (n-1) := ⟨k+y.val-n,by omega⟩
    have h (x : Fin (n-1)) : ((k:ℤ)+y.val-x.val=0 ∨ (k:ℤ)+y.val-x.val=n) ↔ x=u := by
      rw [Fin.ext_iff]
      change _ ↔ x.val=k+y.val-n
      have := x.isLt; omega
    simp_rw [h]
    simp

theorem sum_fixed {n k : ℕ} (hn : 4≤n) (hk1 : 1≤k) (hk : k<n) :
    (∑ p : Point n, (core n k p p : Modulus n)) = ((n-2 : ℕ) : Modulus n) := by
  classical
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  simp only [core,fixed_cast hn,single_in_row hn hk1 hk]
  let bad : Fin (n-1) := ⟨n-1-k,by omega⟩
  have he (y : Fin (n-1)) : (if y.val=n-1-k then (0:Modulus n) else 1) =
      1 - (if y=bad then 1 else 0) := by
    have hh : y=bad ↔ y.val=n-1-k := Fin.ext_iff
    by_cases hy : y=bad
    · simp [hy,bad]
    · simp [hy,mt hh.mpr hy]
  simp_rw [he]
  rw [sum_sub_distrib]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul, mul_one,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]
  simp only [show n-2=(n-1)-1 by omega,Nat.cast_sub (by omega : 1≤n-1),
    Nat.cast_sub (by omega : 1≤n),Nat.cast_one]

theorem sum_core {n k : ℕ} (hn : 4≤n) (hk1 : 1≤k) (hk : k<n) :
    Nat.ModEq (2^(n-3)) (∑ p : Point n, ∑ q : Point n, core n k p q) (n-2) := by
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  push_cast
  rw [half_turn_sum (fun p q : Point n => (core n k p q : Modulus n))]
  · exact sum_fixed hn hk1 hk
  · intro p q h
    apply turn_cancel hn hk1 hk p.1.isLt p.2.isLt q.1.isLt q.2.isLt
    by_contra! hh
    exact h (Prod.ext (Fin.ext hh.1) (Fin.ext hh.2))

end
end Conjectures.Corona

/-! # Jeffery’s four-parameter count of rhombus coronas.

The registry definitions were formalized by @retiredrats from L. Edson Jeffery’s counting formula.
-/

namespace Conjectures.Corona
open Finset
noncomputable section

/-- The four core parameters for index `m`, in the order used by Jeffery's
counting formula. -/
def coreParameter (n m : ℕ) (i : Fin 4) : ℕ :=
  1 + m / (n - 1) ^ (3 - i.val) % (n - 1)

/-- The angle available at side `i`, measured in units of `π / n`. -/
def availableAngle (n k m : ℕ) (i : Fin 4) : ℤ :=
  (if Even i.val then (k : ℤ) else (n : ℤ) - k) +
    (coreParameter n m (i - 1) : ℤ) - coreParameter n m i

/-- The number of compositions of the available angle into allowed parts.
A negative angle rules out the core. -/
def angleWays (n : ℕ) (angle : ℤ) : ℕ :=
  if angle < 0 then 0
  else (Finset.univ.filter fun c : Composition angle.toNat =>
    c.blocks.all fun part => decide (part ≤ n - 1)).card

/-- The number of first coronas of the rhombus with angles `k * π / n`
and `(n - k) * π / n`. -/
def coronaCount (n k : ℕ) : ℕ :=
  ∑ m ∈ Finset.range ((n - 1) ^ 4),
    ∏ i : Fin 4, angleWays n (availableAngle n k m i)

private lemma angle_eq (n : ℕ) (a : ℤ) : angleWays n a = ways n a := by
  unfold angleWays ways
  split_ifs
  · rfl
  · change _ = Fintype.card {c : Composition a.toNat //
        c.blocks.all (fun j => decide (j ≤ n-1)) = true}
    rw [Fintype.card_subtype]

private def encode (n : ℕ) : (Point n × Point n) ≃ Fin ((n-1)^4) :=
  (((finProdFinEquiv (m:=n-1) (n:=n-1)).prodCongr finProdFinEquiv).trans finProdFinEquiv).trans
    (finCongr (by ring))

private lemma encode_value (n : ℕ) (p q : Point n) : (encode n (p,q)).val =
    q.2.val + (n-1)*(q.1.val + (n-1)*(p.2.val + (n-1)*p.1.val)) := by
  change q.2.val + (n-1)*q.1.val + ((n-1)*(n-1))*(p.2.val+(n-1)*p.1.val) = _
  ring

private lemma peel_div {b x : ℕ} (hx : x<b) (z : ℕ) : (x+b*z)/b=z := by
  rw [Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt hx,Nat.zero_add]

private lemma peel_mod {b x : ℕ} (hx : x<b) (z : ℕ) : (x+b*z)%b=x := by
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx]

private lemma encoded_core {n k : ℕ} (p q : Point n) :
    (∏ i : Fin 4,angleWays n (availableAngle n k (encode n (p,q)).val i)) =
    core n k p q := by
  let b := n-1
  let m := (encode n (p,q)).val
  have hm : m=q.2.val+b*(q.1.val+b*(p.2.val+b*p.1.val)) := encode_value n p q
  have h1 : m/b=q.1.val+b*(p.2.val+b*p.1.val) := by rw [hm,peel_div q.2.isLt]
  have h2 : m/b^2=p.2.val+b*p.1.val := by
    rw [pow_two,←Nat.div_div_eq_div_mul,h1,peel_div q.1.isLt]
  have h3 : m/b^3=p.1.val := by
    rw [pow_succ,←Nat.div_div_eq_div_mul,h2,peel_div p.2.isLt]
  have t0 : coreParameter n m 0=1+p.1.val := by
    change 1+(m/b^3)%b=_
    rw [h3,Nat.mod_eq_of_lt p.1.isLt]
  have t1 : coreParameter n m 1=1+p.2.val := by
    change 1+(m/b^2)%b=_
    rw [h2,peel_mod p.2.isLt]
  have t2 : coreParameter n m 2=1+q.1.val := by
    change 1+(m/b^1)%b=_
    rw [pow_one,h1,peel_mod q.1.isLt]
  have t3 : coreParameter n m 3=1+q.2.val := by
    change 1+(m/b^0)%b=_
    rw [pow_zero,Nat.div_one,hm,peel_mod q.2.isLt]
  change (∏ i : Fin 4,angleWays n (availableAngle n k m i)) = _
  simp only [Fin.prod_univ_succ, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    angle_eq,availableAngle]
  have h0 : -(1:Fin 4)=3 := by decide
  have h2' : (2:Fin 4)-1=1 := by decide
  have h3' : (2:Fin 3).succ=(3:Fin 4) := by decide
  have h31 : (3:Fin 4)-1=2 := by decide
  have hodd : ¬Even (3:ℕ) := by decide
  norm_num [h0,h2',h3',h31,hodd,t0,t1,t2,t3,core,weight] <;> ring_nf
  rw [h0,t3]
  push_cast
  ring_nf

theorem count_congruence {n k : ℕ} (hn : 3≤n) (hk : 1≤k) (hk' : k≤n/2) :
    Nat.ModEq (2^(n-3)) (coronaCount n k) (n-2) := by
  by_cases hn4 : 4≤n
  · have he : coronaCount n k = ∑ p : Point n, ∑ q : Point n, core n k p q := by
      unfold coronaCount
      rw [←Fin.sum_univ_eq_sum_range (fun m => ∏ i : Fin 4, angleWays n (availableAngle n k m i)),
        ←(encode n).sum_comp,Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => encoded_core p q
    rw [he]
    exact sum_core hn4 hk (by omega)
  · have : n-3=0 := by omega
    simp [this,Nat.ModEq,Nat.mod_one]

end
end Conjectures.Corona

theorem OMA.solution : type_of% @OMA.S_oeis_a233332.main := by
  intro n k hn hk hk'
  exact Conjectures.Corona.count_congruence hn hk hk'
