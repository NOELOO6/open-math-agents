import OMAStatements.S_oeis_a109037
import Mathlib.NumberTheory.FrobeniusNumber
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

namespace OMA.S_oeis_a109037.Proof

open Multiset

/-- Unpack a submultiset of a multiset with one distinguished part. -/
theorem split_head {a : ℕ} {s t : Multiset ℕ} (h : s ≤ a ::ₘ t) :
    s ≤ t ∨ ∃ r ≤ t, s = a ::ₘ r := by
  classical
  by_cases ha : a ∈ s
  · right
    refine ⟨s.erase a, ?_, (cons_erase ha).symm⟩
    rwa [← cons_erase ha, cons_le_cons_iff] at h
  · exact Or.inl ((le_cons_of_notMem ha).1 h)

/-- Merge reducible groups in the residual partition. All surviving subsums
already occurred in the original multiset. -/
theorem reduce_parts (A : ℕ → Prop) (s : Multiset ℕ)
    (h : ∀ x ∈ s, 0 < x ∧ A x) :
    ∃ v : Multiset ℕ, v.sum = s.sum ∧ (∀ x ∈ v, 0 < x ∧ A x) ∧
      (∀ t ≤ v, 2 ≤ t.card → ¬ A t.sum) ∧
      ∀ t ≤ v, ∃ u ≤ s, u.sum = t.sum := by
  classical
  induction s using (measure Multiset.card).wf.induction with
  | h s ih =>
    by_cases bad : ∃ b ≤ s, 2 ≤ b.card ∧ A b.sum
    · obtain ⟨b,hb,hcard,hab⟩ := bad
      let r := s-b
      have hrs : r+b=s := Multiset.sub_add_cancel hb
      have hr : r ≤ s := hrs ▸ le_add_right le_rfl
      have hsum := congrArg Multiset.sum hrs
      have hc := congrArg Multiset.card hrs
      simp only [sum_add,card_add] at hsum hc
      have hbp : 0 < b.sum := by
        have hn : b ≠ 0 := by rintro rfl; simp at hcard
        obtain ⟨x,hx⟩ := exists_mem_of_ne_zero hn
        exact (h x (mem_of_le hb hx)).1.trans_le (le_sum_of_mem hx)
      let v := b.sum ::ₘ r
      have hv : v.card < s.card := by simp [v]; omega
      obtain ⟨w,hw,hwA,hwir,hlift⟩ := ih v hv (by
        intro x hx
        rcases mem_cons.1 hx with rfl | hx
        · exact ⟨hbp,hab⟩
        · exact h x (mem_of_le hr hx))
      refine ⟨w,by simpa [v,add_comm] using hw.trans (show v.sum=s.sum by simp [v]; omega),
        hwA,hwir,?_⟩
      intro t ht
      obtain ⟨u,hu,hu'⟩ := hlift t ht
      rcases split_head hu with hu | ⟨z,hz,rfl⟩
      · exact ⟨u,hu.trans hr,hu'⟩
      · refine ⟨z+b,hrs ▸ add_le_add_left hz b,?_⟩
        simpa [add_comm] using hu'
    · refine ⟨s,rfl,h,?_,fun t ht => ⟨t,ht,rfl⟩⟩
      exact fun t ht hc ha => bad ⟨t,ht,hc,ha⟩

/-- Each modulus is a square, and minus one is a quadratic residue modulo it. -/
def rootMod (i x : ℕ) := (840*i*x)^2+1
def modulus (i x : ℕ) := (rootMod i x)^2

private theorem mod_pair (i j x : ℕ) (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ 4) :
    Nat.Coprime (modulus i x) (modulus j x) := by
  apply Nat.Coprime.pow_left
  apply Nat.Coprime.pow_right
  apply Nat.isCoprime_iff_coprime.mp
  unfold rootMod
  push_cast
  have hi3 : i ≤ 3 := by omega
  interval_cases i <;> interval_cases j
  · exact ⟨1-940800*(x:ℤ)^2,235200*(x:ℤ)^2,by ring⟩
  · exact ⟨1-793800*(x:ℤ)^2,88200*(x:ℤ)^2,by ring⟩
  · exact ⟨1-752640*(x:ℤ)^2,47040*(x:ℤ)^2,by ring⟩
  · exact ⟨1-5080320*(x:ℤ)^2,2257920*(x:ℤ)^2,by ring⟩
  · exact ⟨1-3763200*(x:ℤ)^2,940800*(x:ℤ)^2,by ring⟩
  · exact ⟨1-14515200*(x:ℤ)^2,8164800*(x:ℤ)^2,by ring⟩


theorem mod_representation (i x n : ℕ) :
    ∃ a b, a^2+b^2 ≡ n [MOD modulus i x] := by
  let v := 420*i*x
  let Q := modulus i x
  have hQ : Q=(4*v^2+1)^2 := by dsimp [Q,modulus,rootMod,v]; ring
  let I := v*(4*v^2+3)
  have hI : I^2+1=Q*(v^2+1) := by rw [hQ]; dsimp [I]; ring
  have ho : Q%2=1 := by simp [hQ,Nat.pow_mod, Nat.add_mod,Nat.mul_mod]
  let e := if n%2=1 then 0 else 1
  let m := n+e*Q
  have hm : m%2=1 := by
    dsimp [m,e]
    split <;> simp_all [Nat.add_mod]
  let z := m/2
  have hz : 2*z+1=n+e*Q := by dsimp [z]; change 2*(m/2)+1=m; omega
  refine ⟨z+1,I*z,Nat.ModEq.symm ?_⟩
  have hh : (z+1)^2+(I*z)^2 = n+Q*(e+(v^2+1)*z^2) := by
    calc
      _ = (2*z+1)+(I^2+1)*z^2 := by ring
      _ = _ := by rw [hz,hI]; ring
  rw [hh]
  simp [Nat.ModEq,Q]

private theorem mod_small {i x : ℕ} (hi : i ≤ 4) (hx : 1 ≤ x) :
    modulus i x ≤ 4000^4*x^4 := by
  have h : 840*i*x ≤ 3360*x := Nat.mul_le_mul_right x (by omega)
  have h' : (840*i*x)^2+1 ≤ (4000*x)^2 := by
    have := Nat.pow_le_pow_left h 2
    nlinarith [Nat.pow_le_pow_left hx 2]
  simpa [modulus,rootMod,mul_pow,← pow_mul] using Nat.pow_le_pow_left h' 2

private theorem mod_large {i x : ℕ} (hi : 1 ≤ i) (_hx : 1 ≤ x) :
    2*x^4 ≤ modulus i x := by
  have h : 2*x ≤ 840*i*x := Nat.mul_le_mul_right x (by omega)
  have h' : (2*x)^2 ≤ (840*i*x)^2+1 := by have := Nat.pow_le_pow_left h 2; omega
  have := Nat.pow_le_pow_left h' 2
  dsimp [modulus,rootMod]
  nlinarith only [this, Nat.zero_le (x^4)]

set_option maxHeartbeats 1600000 in
/-- Four pairwise-coprime moduli guarantee one avoids a prescribed nonzero
offset. Each modulus has size O(M^(1/4)). -/
theorem pick_modulus (D M t : ℕ) (ht : t ≤ 2*M)
    (hM : (16*(D*(4000^4*16)^3+1))^4 ≤ M) :
    ∃ i x, 1 ≤ i ∧ 1 ≤ x ∧ D*(modulus i x)^3 ≤ M ∧
      (t=0 ∨ ¬ modulus i x ∣ t) := by
  let T := Nat.nthRoot 16 M
  let x := T+1
  have hT : 1 ≤ T := by
    apply (Nat.le_nthRoot_iff (by decide : 16 ≠ 0)).2
    apply le_trans (b := (16*(D*(4000^4*16)^3+1))^4) ?_ hM
    simp only [one_pow]
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hlow : T^16 ≤ M := Nat.pow_nthRoot_le (.inl (by decide))
  have hhigh : M < x^16 := Nat.lt_pow_nthRoot_add_one (by decide) _
  have hx : 1 ≤ x := by dsimp [x]; omega
  have upper (i : ℕ) (hi : i ≤ 4) : D*(modulus i x)^3 ≤ M := by
    have h2 : x ≤ 2*T := by dsimp [x]; omega
    have hs : modulus i x ≤ (4000^4*16)*T^4 := by
      calc
        _ ≤ 4000^4*x^4 := mod_small hi hx
        _ ≤ 4000^4*(2*T)^4 := by gcongr
        _ = _ := by ring
    have hd : D*(4000^4*16)^3 ≤ T^4 := by
      have he : (16*(D*(4000^4*16)^3+1))^4 < (x^4)^4 := by
        simpa only [← pow_mul] using hM.trans_lt hhigh
      have hlt := (Nat.pow_lt_pow_iff_left (by decide : 4 ≠ 0)).1 he
      have hle : x^4 ≤ 16*T^4 := by simpa [mul_pow] using Nat.pow_le_pow_left h2 4
      exact (Nat.le_succ _).trans ((Nat.mul_lt_mul_left (by decide : 0 < 16)).1 (hlt.trans_le hle)).le
    calc
      _ ≤ D*((4000^4*16)*T^4)^3 := by gcongr
      _ = (D*(4000^4*16)^3)*T^12 := by ring
      _ ≤ T^4*T^12 := by gcongr
      _ = T^16 := by ring
      _ ≤ _ := hlow
  by_cases ht0 : t=0
  · exact ⟨1,x,by decide,hx,upper 1 (by decide),Or.inl ht0⟩
  by_contra! no
  have allD (i : ℕ) (hi : 1 ≤ i) (hj : i ≤ 4) : modulus i x ∣ t := by
    exact (no i x hi hx (upper i hj)).2
  have cop (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ 4) :=
    mod_pair i j x hi hij hj
  have h12 := (cop 1 2 (by decide) (by decide) (by decide)).mul_dvd_of_dvd_of_dvd
    (allD 1 (by decide) (by decide)) (allD 2 (by decide) (by decide))
  have h34 := (cop 3 4 (by decide) (by decide) (by decide)).mul_dvd_of_dvd_of_dvd
    (allD 3 (by decide) (by decide)) (allD 4 (by decide) (by decide))
  have hcross : Nat.Coprime (modulus 1 x*modulus 2 x) (modulus 3 x*modulus 4 x) := by
    apply Nat.Coprime.mul_left <;> apply Nat.Coprime.mul_right <;> apply cop <;> decide
  have hprod := Nat.le_of_dvd (Nat.pos_of_ne_zero ht0)
    (hcross.mul_dvd_of_dvd_of_dvd h12 h34)
  have low (i : ℕ) (hi : 1 ≤ i) := mod_large hi hx
  have ht' : (2*x^4 * (2*x^4))*(2*x^4 * (2*x^4)) ≤ t :=
    (Nat.mul_le_mul (Nat.mul_le_mul (low 1 (by decide)) (low 2 (by decide)))
      (Nat.mul_le_mul (low 3 (by decide)) (low 4 (by decide)))).trans hprod
  nlinarith only [ht',hhigh,ht]
/-- Choose a square root in the required residue class just below a given level. -/
def below (U Q a j : ℕ) := (U/Q-j)*Q + a%Q

theorem below_bounds {U Q a j : ℕ} (hq : 0 < Q) (hj : j*Q ≤ U) :
    below U Q a j + j*Q = U-U%Q+a%Q ∧ below U Q a j ≡ a [MOD Q] := by
  have hd := (Nat.le_div_iff_mul_le hq).2 hj
  have hu := Nat.div_add_mod U Q
  have he : (U/Q-j)*Q+j*Q=U/Q*Q := by rw [← Nat.add_mul,Nat.sub_add_cancel hd]
  constructor
  · dsimp [below]; rw [mul_comm Q] at hu; omega
  · simp [below,Nat.ModEq]

/-- A109038(n): the number of irreducible partitions of `n` into triangular numbers smaller than `n`. -/
noncomputable def a (n : ℕ) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Nat.Partition n)).filter (fun p =>
    (∀ x ∈ p.parts, IsTri x ∧ x < n) ∧
      ∀ t ∈ p.parts.powerset, 2 ≤ Multiset.card t → ¬ (IsTri t.sum ∧ t.sum < n))).card





def tri (k : ℕ) := k*(k+1)/2

private theorem tri_twice (k : ℕ) : 2*tri k=k*(k+1) :=
  Nat.mul_div_cancel' (Nat.two_dvd_mul_add_one k)

private theorem tri_step (k : ℕ) : tri (k+1)=tri k+k+1 := by
  nlinarith only [tri_twice k,tri_twice (k+1)]

private theorem tri_mono : StrictMono tri :=
  strictMono_nat_of_lt_succ fun k => by rw [tri_step]; omega

private theorem IsTri_iff {x : ℕ} : IsTri x ↔ ∃ k, tri k=x := Iff.rfl

private theorem self_le_tri (k : ℕ) : k ≤ tri k := by
  induction k with
  | zero => omega
  | succ k ih => rw [tri_step]; omega

private def level (n : ℕ) := Nat.findGreatest (fun k => tri k ≤ n) n

private theorem level_bounds (n : ℕ) : tri (level n) ≤ n ∧ n < tri (level n+1) := by
  have h0 : tri 0 ≤ n := by simp [tri]
  refine ⟨Nat.findGreatest_spec (P:=fun k => tri k ≤ n) (m:=0) (Nat.zero_le n) h0,?_⟩
  by_contra! hn
  have := Nat.le_findGreatest (P:=fun k => tri k ≤ n) ((self_le_tri _).trans hn) hn
  change level n+1 ≤ level n at this
  omega

private theorem odd_rep {Q : ℕ} (hq : Q%2=1) (a : ℕ) :
    ∃ l, 2*l+1 ≡ a [MOD Q] := by
  by_cases h : a%2=1
  · exact ⟨a/2,by rw [show 2*(a/2)+1=a by omega]⟩
  · have h' : (a+Q)%2=1 := by rw [Nat.add_mod]; omega
    refine ⟨(a+Q)/2,?_⟩
    rw [show 2*((a+Q)/2)+1=a+Q by omega]
    simp

private theorem tri_representation (i x n : ℕ) :
    ∃ a b, tri a+tri b ≡ n [MOD modulus i x] := by
  let Q := modulus i x
  have ho : Q%2=1 := by simp [Q,modulus,rootMod,Nat.pow_mod,Nat.add_mod,Nat.mul_mod]
  have hc : Nat.Coprime Q 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr ho)
  have hc8 : Nat.Coprime Q 8 := hc.pow_right 3
  obtain ⟨s,t,hr⟩ := mod_representation i x (8*n+2)
  obtain ⟨a,ha⟩ := odd_rep ho s
  obtain ⟨b,hb⟩ := odd_rep ho t
  have hh := ((ha.pow 2).add (hb.pow 2)).trans hr
  have he : (2*a+1)^2+(2*b+1)^2=8*(tri a+tri b)+2 := by
    nlinarith only [tri_twice a,tri_twice b]
  rw [he] at hh
  exact ⟨a,b,Nat.ModEq.cancel_left_of_coprime hc8 (Nat.ModEq.add_right_cancel' 2 hh)⟩

private theorem tri_mod_congr {Q a b : ℕ} (hq : Nat.Coprime Q 2) (h : a ≡ b [MOD Q]) :
    tri a ≡ tri b [MOD Q] := by
  apply Nat.ModEq.cancel_left_of_coprime hq
  rw [tri_twice,tri_twice]
  exact h.mul (h.add_right 1)

/-- Units of sizes Q(2Q−1) and Q(2Q+1) are both triangular. -/
private theorem make_filler {Q D : ℕ} (hQ : 2 ≤ Q) (hdiv : Q ∣ D) (hD : 4*Q^3 ≤ D) :
    ∃ f : Multiset ℕ, f.sum=D ∧ ∀ x ∈ f, 0 < x ∧ IsTri x ∧ Q ∣ x := by
  obtain ⟨v,hv⟩ := hdiv
  let u := 2*Q-1
  let w := 2*Q+1
  have hu : u+1=2*Q := by dsimp [u]; omega
  have hw : w=2*Q+1 := rfl
  have hc : Nat.Coprime u w := by
    apply Nat.isCoprime_iff_coprime.mp
    refine ⟨-((Q:ℤ)+1),(Q:ℤ),?_⟩
    have hu' := congrArg (fun k : ℕ => (k:ℤ)) hu
    push_cast at hu'
    simp only [hw]; push_cast
    linear_combination -(Q+1 : ℤ)*hu'
  have hprod : u*w ≤ v := by
    have hh : Q*(4*Q^2) ≤ Q*v := by simpa only [hv] using (show Q*(4*Q^2) ≤ D by nlinarith only [hD])
    have hh' := Nat.le_of_mul_le_mul_left hh (by omega)
    dsimp [w]
    nlinarith only [hh',congrArg (fun t => t*(2*Q+1)) hu]
  have hupos : 0 < u*w := Nat.mul_pos (by omega) (by dsimp [w]; omega)
  have hr := (frobeniusNumber_iff.1 (frobeniusNumber_pair hc (by omega) (by dsimp [w]; omega))).2 v (by omega)
  obtain ⟨a,b,hab⟩ := (AddSubmonoid.mem_closure_pair u w v).1 hr
  simp only [nsmul_eq_mul] at hab
  have h1 : tri u=Q*u := by nlinarith only [tri_twice u,congrArg (fun t => t*u) hu]
  have h2 : tri (2*Q)=Q*w := by rw [hw]; nlinarith only [tri_twice (2*Q)]
  refine ⟨replicate a (Q*u)+replicate b (Q*w),?_,?_⟩
  · simp
    nlinarith only [hv,congrArg (fun t => Q*t) hab]
  · intro x hx
    rcases mem_add.1 hx with ha | hb
    · obtain rfl := eq_of_mem_replicate ha
      exact ⟨Nat.mul_pos (by omega) (by omega),⟨u,h1⟩,dvd_mul_right _ _⟩
    · obtain rfl := eq_of_mem_replicate hb
      exact ⟨Nat.mul_pos (by omega) (by dsimp [w]; omega),⟨2*Q,h2⟩,dvd_mul_right _ _⟩


def Irreducible {n : ℕ} (p : Nat.Partition n) : Prop :=
  (∀ x ∈ p.parts, x < n ∧ IsTri x) ∧
  ∀ s ≤ p.parts, 2 ≤ s.card → s.sum < n → ¬ IsTri s.sum

private structure Seed (n : ℕ) where
  L : ℕ
  B : ℕ
  Q : ℕ
  f : Multiset ℕ
  hB : 0 < tri B
  good : ∀ x ∈ f, 0 < x ∧ IsTri x ∧ Q ∣ x
  total : tri L+tri B+f.sum=n
  dominant : tri B+f.sum < tri L
  gap : f.sum < L+1
  top : ∀ z, 0 < z → z ≤ f.sum → Q ∣ z → ¬ IsTri (n-z)

private theorem Seed.realize {n : ℕ} (d : Seed n) :
    ∃ p : Nat.Partition n, Irreducible p ∧ tri d.L ∈ p.parts ∧
      ∀ x ∈ p.parts, x ≤ tri d.L := by
  let s := tri d.B ::ₘ d.f
  have hs : s.sum=tri d.B+d.f.sum := by simp [s]
  have hA : ∀ x ∈ s, 0 < x ∧ IsTri x := by
    intro x hx
    rcases mem_cons.1 hx with rfl | hx
    · exact ⟨d.hB,⟨d.B,rfl⟩⟩
    · exact ⟨(d.good x hx).1,(d.good x hx).2.1⟩
  obtain ⟨v,hv,ha,hi,hlift⟩ := reduce_parts IsTri s hA
  have ht := d.total
  have hd := d.dominant
  have hB := d.hB
  let p : Nat.Partition n := ⟨tri d.L ::ₘ v,by
    intro x hx
    rcases mem_cons.1 hx with rfl | hx
    · omega
    · exact (ha x hx).1,by simp; omega⟩
  have hmax : ∀ x ∈ p.parts, x ≤ tri d.L := by
    intro x hx
    rcases mem_cons.1 hx with rfl | hx
    · rfl
    · have := le_sum_of_mem hx; omega
  refine ⟨p,⟨?_,?_⟩,mem_cons_self _ _,hmax⟩
  · intro x hx
    have := hmax x hx
    refine ⟨by omega,?_⟩
    rcases mem_cons.1 hx with rfl | hx
    · exact ⟨d.L,rfl⟩
    · exact (ha x hx).2
  · intro w hw hc hsmall hws
    rcases split_head hw with hw | ⟨r,hr,rfl⟩
    · exact hi _ hw hc hws
    · have hr0 : r ≠ 0 := by rintro rfl; simp at hc
      obtain ⟨x,hx⟩ := exists_mem_of_ne_zero hr0
      have hpos := (ha x (mem_of_le hr hx)).1.trans_le (le_sum_of_mem hx)
      obtain ⟨u,hu,he⟩ := hlift r hr
      simp only [sum_cons] at hws hsmall
      rcases split_head hu with hu | ⟨z,hz,rfl⟩
      · obtain ⟨q,hq⟩ := IsTri_iff.1 hws
        obtain ⟨v',hv'⟩ := exists_add_of_le hu
        have hup : u.sum ≤ d.f.sum := by rw [hv',sum_add]; omega
        have hh := d.gap
        by_cases hq' : q ≤ d.L
        · have := tri_mono.monotone hq'; omega
        · have := tri_mono.monotone (show d.L+1 ≤ q by omega)
          rw [tri_step] at this
          omega
      · obtain ⟨v',hv'⟩ := exists_add_of_le hz
        have hsum : d.f.sum=z.sum+v'.sum := by rw [hv',sum_add]
        have hle : v' ≤ d.f := by rw [hv']; exact le_add_left le_rfl
        have hdvd := Multiset.dvd_sum (s:=v') fun x hx => (d.good x (mem_of_le hle hx)).2.2
        simp only [sum_cons] at he
        have eqn : n-v'.sum=tri d.L+r.sum := by omega
        exact d.top v'.sum (by omega) (by omega) hdvd (eqn ▸ hws)

private theorem top_gap {n M D Q : ℕ} (hlo : tri M ≤ n) (hhi : n < tri (M+1))
    (hm : 4 ≤ M) (hd : 2*D ≤ M) (hoff : n-tri M=0 ∨ ¬ Q ∣ n-tri M) :
    ∀ z, 0 < z → z ≤ D → Q ∣ z → ¬ IsTri (n-z) := by
  rintro z hz hzd hq ⟨k,hk⟩
  change tri k=n-z at hk
  have hm' := self_le_tri M
  have hzs : n=tri k+z := by omega
  have hkm : k ≤ M := by
    by_contra! hh
    have := tri_mono.monotone (show M+1 ≤ k from hh)
    omega
  have he : k=M := by
    by_contra hh
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show M ≠ 0 by omega)
    have hle := tri_mono.monotone (show k ≤ m by omega)
    change tri (m+1) ≤ n at hlo
    have hh' := tri_step m
    omega
  subst k
  have hh : n-tri M=z := by omega
  rw [hh] at hoff
  rcases hoff with h|h
  · omega
  · exact h hq

set_option maxHeartbeats 1600000 in
private theorem build_seed {n M Q a b K : ℕ} (hmlo : tri M ≤ n)
    (hmhi : n < tri (M+1)) (hq2 : 2 ≤ Q) (hc : Nat.Coprime Q 2)
    (hrep : tri a+tri b ≡ n [MOD Q]) (hoff : n-tri M=0 ∨ ¬ Q ∣ n-tri M)
    (hbig : 10000*(K+4)*Q^3 ≤ M) (i : Fin K) :
    ∃ d : Seed n, d.L=below M Q a (i.val+2) := by
  let j := i.val+2
  let L := below M Q a j
  have hi := i.isLt
  have hq : 0 < Q := by omega
  have hj2 : 2 ≤ j := by dsimp [j]; omega
  have hjK : j+1 ≤ K+3 := by dsimp [j]; omega
  have hq3 : Q ≤ Q^3 := Nat.le_self_pow (by decide) _
  have hMQ : 10000*(K+4)*Q ≤ M := (Nat.mul_le_mul_left _ hq3).trans hbig
  have hsmall : (K+4)*Q ≤ M := by rw [Nat.mul_assoc] at hMQ; omega
  have hjQ : j*Q ≤ M := (Nat.mul_le_mul_right Q (by omega : j ≤ K+4)).trans hsmall
  obtain ⟨hL,hLa⟩ := below_bounds (a:=a) hq hjQ
  change L+j*Q = _ at hL
  have hrem := Nat.mod_lt M hq
  have hrem' := Nat.mod_lt a hq
  have hremM := Nat.mod_le M Q
  have hjLo := Nat.mul_le_mul_right Q hj2
  have hbound := Nat.mul_le_mul_right Q hjK
  have hLM : L+Q ≤ M := by omega
  have hgap : M+1 ≤ L+(K+4)*Q := by
    simp only [Nat.add_mul,one_mul] at hbound ⊢
    omega
  have hgap8 : 8*(M-L) ≤ M := by
    have he := Nat.sub_add_cancel (show L ≤ M by omega)
    nlinarith only [hMQ,hgap,he]
  have hm : 100 ≤ M := by nlinarith only [hMQ,hq,Nat.zero_le (K*Q)]
  have hdom : n < 2*tri L := by
    have he := Nat.sub_add_cancel (show L ≤ M by omega)
    have h5 : 5*(M+2) ≤ 6*L := by omega
    have hh := Nat.pow_le_pow_left h5 2
    nlinarith only [hh,hmhi,tri_twice (M+1),tri_twice L,Nat.zero_le L,Nat.zero_le M]
  let R := n-tri L
  have hLn : tri L ≤ n := (tri_mono.monotone (show L ≤ M by omega)).trans hmlo
  have hR : R+tri L=n := Nat.sub_add_cancel hLn
  have hRM : Q*M ≤ 2*R := by
    have he := Nat.sub_add_cancel (show L ≤ M by omega)
    have hp : Q*M ≤ (M-L)*(M+L+1) := Nat.mul_le_mul (by omega) (by omega)
    nlinarith only [hp,hR,hmlo,tri_twice M,tri_twice L,congrArg (fun t => t*(M+L+1)) he]
  have hRup : R ≤ 3*(K+4)*M*Q := by
    have hp : (M+1-L)*(M+1+L+1) ≤ ((K+4)*Q)*(3*M) := by
      apply Nat.mul_le_mul <;> omega
    have he' := Nat.sub_add_cancel (show L ≤ M+1 by omega)
    nlinarith only [hR,hmhi,hp,tri_twice (M+1),tri_twice L,
      congrArg (fun x => x*(M+1+L+1)) he',Nat.zero_le R]
  let S := level R
  obtain ⟨hS,hSucc⟩ := level_bounds R
  change tri S ≤ R at hS
  change R < tri (S+1) at hSucc
  have hSl : 10*Q^2 ≤ S := by
    have hpre : tri (10*Q^2) ≤ R := by
      have h4 := Nat.mul_le_mul_left Q hbig
      have hqpow : Q^2 ≤ Q^4 := Nat.pow_le_pow_right hq (by decide)
      nlinarith only [hRM,h4,tri_twice (10*Q^2),hqpow,Nat.zero_le (K*Q^4),Nat.zero_le (Q^4)]
    by_contra! hh
    exact (not_lt_of_ge hpre) (hSucc.trans_le (tri_mono.monotone hh))
  have hSq : 3*Q ≤ S := by have := Nat.le_self_pow (by decide : 2 ≠ 0) Q; omega
  let B := below S Q b 2
  obtain ⟨hB,hBb⟩ := below_bounds (U:=S) (a:=b) (j:=2) hq (by omega)
  change B+2*Q=_ at hB
  have hsr := Nat.mod_lt S hq
  have hbr := Nat.mod_lt b hq
  have hsr' := Nat.mod_le S Q
  have hBpos : 0 < B := by omega
  have hBS : B+Q ≤ S := by omega
  have hBd : S+1 ≤ B+3*Q := by omega
  have hBR : tri B ≤ R := (tri_mono.monotone (show B ≤ S by omega)).trans hS
  let D := R-tri B
  have hDB : D+tri B=R := Nat.sub_add_cancel hBR
  have hDlo : 4*Q^3 ≤ D := by
    have hp : Q*S ≤ (S-B)*(S+B+1) := Nat.mul_le_mul (by omega) (by omega)
    have he := Nat.sub_add_cancel (show B ≤ S by omega)
    have hlow := Nat.mul_le_mul_left Q hSl
    nlinarith only [hp,hDB,hS,tri_twice S,tri_twice B,hlow,
      congrArg (fun x => x*(S+B+1)) he,Nat.zero_le (Q^3)]
  have hD : D ≤ 6*Q*S := by
    have hp : (S+1-B)*(S+1+B+1) ≤ (3*Q)*(4*S) := by
      apply Nat.mul_le_mul <;> omega
    have he := Nat.sub_add_cancel (show B ≤ S+1 by omega)
    nlinarith only [hDB,hSucc,hp,tri_twice (S+1),tri_twice B,congrArg (fun x => x*(S+1+B+1)) he]
  have hSbound : 12*Q*S ≤ M := by
    have hsq' : (12*Q*S)^2 ≤ M^2 := by
      calc
        _ = (144*Q^2)*S^2 := by ring
        _ ≤ (144*Q^2)*(6*(K+4)*M*Q) := by
          apply Nat.mul_le_mul_left
          nlinarith only [hS,hRup,tri_twice S,Nat.zero_le S]
        _ = (864*(K+4)*Q^3)*M := by ring
        _ ≤ M*M := by
          apply Nat.mul_le_mul_right
          calc
            _ ≤ 10000*(K+4)*Q^3 := by gcongr; decide
            _ ≤ _ := hbig
        _ = _ := by ring
    exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).1 hsq'
  have hDsmall : 2*D ≤ M := by nlinarith only [hD,hSbound]
  have hdvd : Q ∣ D := by
    have hh : tri L+tri B ≡ n [MOD Q] := ((tri_mod_congr hc hLa).add (tri_mod_congr hc hBb)).trans hrep
    have he : n-(tri L+tri B)=D := by omega
    rw [← he]
    exact (Nat.modEq_iff_dvd' (by omega)).1 hh
  obtain ⟨f,hf,hgood⟩ := make_filler hq2 hdvd hDlo
  have hBp : 0 < tri B := by simpa [tri] using tri_mono hBpos
  refine ⟨⟨L,B,Q,f,hBp,hgood,by omega,by omega,by omega,?_⟩,rfl⟩
  exact top_gap hmlo hmhi (by omega) (hf ▸ hDsmall) hoff

private theorem count_eq (n : ℕ) : a n=Nat.card {p : Nat.Partition n // Irreducible p} := by
  classical
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  unfold a
  congr 1
  apply Finset.filter_congr
  intro p _
  unfold Irreducible
  simp only [Multiset.mem_powerset]
  constructor
  · rintro ⟨hp,hs⟩
    exact ⟨fun x hx => (hp x hx).symm,fun t ht hc hlt htri => hs t ht hc ⟨htri,hlt⟩⟩
  · rintro ⟨hp,hs⟩
    exact ⟨fun x hx => (hp x hx).symm,fun t ht hc ⟨hr,hl⟩ => hs t ht hc hl hr⟩

/-- For every prescribed number of partitions, every sufficiently large
integer has that many different irreducible partitions into smaller triangular numbers. -/
theorem many_partitions (K n : ℕ)
    (hn : (16*(10000*(K+4)*(4000^4*16)^3+1))^8 ≤ n) : K ≤ a n := by
  classical
  let D := 10000*(K+4)
  let A := (16*(D*(4000^4*16)^3+1))^4
  have hn' : A^2 ≤ n := by simpa only [A,D,← pow_mul] using hn
  let M := level n
  obtain ⟨hmlo,hmhi⟩ := level_bounds n
  change tri M ≤ n at hmlo
  change n < tri (M+1) at hmhi
  have hm : A ≤ M := by
    by_contra! hh
    have ht := hmhi.trans_le (tri_mono.monotone (show M+1 ≤ A from hh))
    have hsq : tri A ≤ A^2 := by nlinarith only [tri_twice A,Nat.le_self_pow (by decide : 2 ≠ 0) A]
    omega
  have ht : n-tri M ≤ 2*M := by rw [tri_step] at hmhi; omega
  obtain ⟨j,x,hj,hx,hsize,hoff⟩ := pick_modulus D M (n-tri M) ht hm
  let Q := modulus j x
  have hQ2 : 2 ≤ Q := by
    have hp : 0 < 840*j*x := by positivity
    have hh := Nat.pow_le_pow_left (show 1 ≤ 840*j*x from hp) 2
    have hh' := Nat.pow_le_pow_left (show 2 ≤ (840*j*x)^2+1 by omega) 2
    exact (by decide : 2 ≤ 2^2) |>.trans hh'
  have hQ : 0 < Q := by omega
  have ho : Q%2=1 := by simp [Q,modulus,rootMod,Nat.pow_mod,Nat.add_mod,Nat.mul_mod]
  have hc := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr ho)
  obtain ⟨a,b,hrep⟩ := tri_representation j x n
  have seeds (i : Fin K) := build_seed hmlo hmhi hQ2 hc hrep hoff hsize i
  choose d hd using seeds
  choose p hp hmem hmax using fun i => (d i).realize
  let f (i : Fin K) : {p : Nat.Partition n // Irreducible p} := ⟨p i,hp i⟩
  have hinj : Function.Injective f := by
    intro i k he
    have heq : p i=p k := congrArg Subtype.val he
    have hle : tri (d i).L ≤ tri (d k).L := hmax k _ (heq ▸ hmem i)
    have hge : tri (d k).L ≤ tri (d i).L := hmax i _ (heq.symm ▸ hmem k)
    have hroots : (d i).L=(d k).L := tri_mono.injective (le_antisymm hle hge)
    rw [hd i,hd k] at hroots
    have hQ3 : Q ≤ Q^3 := Nat.le_self_pow (by decide) _
    have hu := (Nat.mul_le_mul_left D hQ3).trans hsize
    have bound (l : Fin K) : (l.val+2)*Q ≤ M := by
      apply le_trans (Nat.mul_le_mul_right Q (show l.val+2 ≤ D by dsimp [D]; omega))
      exact hu
    have hi := (below_bounds (a:=a) hQ (bound i)).1
    have hk := (below_bounds (a:=a) hQ (bound k)).1
    have he' : (i.val+2)*Q=(k.val+2)*Q := by omega
    apply Fin.ext
    have := Nat.eq_of_mul_eq_mul_right hQ he'
    omega
  exact (by simpa only [Nat.card_fin] using Nat.card_le_card_of_injective f hinj : K ≤ _).trans_eq (count_eq n).symm

theorem tendsto_count : Filter.Tendsto a Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_atTop.2 fun K => ⟨_,many_partitions K⟩

theorem nontriangular_iff {n : ℕ} (hn : ¬ IsTri n) (p : Nat.Partition n) :
    AbsolutelyIrreducible p ↔ Irreducible p := by
  constructor
  · rintro ⟨hp,hs⟩
    refine ⟨fun k hk => ⟨?_,hp k hk⟩,fun s he hc _ => hs s he hc⟩
    have hle := p.le_of_mem_parts hk
    exact lt_of_le_of_ne hle (fun he => hn (he ▸ hp k hk))
  · rintro ⟨hp,hs⟩
    refine ⟨fun k hk => (hp k hk).2,?_⟩
    intro s he hc hsq
    obtain ⟨v,hv⟩ := exists_add_of_le he
    have hle : s.sum ≤ n := by rw [← p.parts_sum,hv,Multiset.sum_add]; omega
    exact hs s he hc (lt_of_le_of_ne hle (fun h => hn (h ▸ hsq))) hsq

/-- A109037 tends to infinity when restricted to nontriangular indices. -/
theorem nontriangular_growth (K : ℕ) :
    ∃ N, ∀ n ≥ N, ¬ IsTri n → K ≤ absoluteCount n := by
  classical
  obtain ⟨N,hN⟩ := Filter.tendsto_atTop_atTop.1 tendsto_count K
  refine ⟨N,fun n hn hns => (hN n hn).trans_eq ?_⟩
  rw [count_eq]
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight (fun p => (nontriangular_iff hns p).symm)

theorem unbounded_absoluteCount (K : ℕ) : ∃ n, K ≤ absoluteCount n := by
  obtain ⟨N,hN⟩ := nontriangular_growth K
  refine ⟨tri (N+1)+1,hN _ (by have := self_le_tri (N+1); omega) ?_⟩
  rintro ⟨k,hk⟩
  change tri k=tri (N+1)+1 at hk
  by_cases h : k ≤ N+1
  · have := tri_mono.monotone h; omega
  · have := tri_mono.monotone (show (N+1)+1 ≤ k by omega)
    rw [tri_step (N+1)] at this
    omega


end OMA.S_oeis_a109037.Proof

open OMA.S_oeis_a109037.Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a109037.main := ⟨nontriangular_growth,unbounded_absoluteCount⟩
