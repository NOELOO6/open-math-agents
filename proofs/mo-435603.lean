import OMAStatements.S_mo_435603
import Mathlib
namespace TreeReturn
open OMA.S_mo_435603 Filter Topology
private structure Jet (f : ℝ→ℝ) (v d q : ℝ) : Prop where
  val : f 1=v
  first : HasDerivAt f d 1
  second : HasDerivAt (deriv f) q 1
  near : ∀ᶠ x in 𝓝 (1:ℝ), DifferentiableAt ℝ f x

private lemma jc (c : ℝ) : Jet (fun _=>c) c 0 0 :=
  ⟨rfl,hasDerivAt_const _ _,by simpa using (hasDerivAt_const (1:ℝ) (0:ℝ)),
    Eventually.of_forall (fun _=>differentiableAt_const _)⟩
private lemma jx : Jet (fun x:ℝ=>x) 1 1 0 :=
  ⟨rfl,hasDerivAt_id _,by simpa using (hasDerivAt_const (1:ℝ) (1:ℝ)),
    Eventually.of_forall (fun _=>differentiableAt_id)⟩
private lemma ja {f g : ℝ→ℝ} {v a b w d e : ℝ} (F : Jet f v a b) (G : Jet g w d e) :
    Jet (fun x=>f x+g x) (v+w) (a+d) (b+e) := by
  refine ⟨by simp [F.val,G.val],F.first.add G.first,?_,?_⟩
  · apply (F.second.add G.second).congr_of_eventuallyEq
    filter_upwards [F.near,G.near] with x hf hg using (hf.hasDerivAt.add hg.hasDerivAt).deriv
  · filter_upwards [F.near,G.near] with x hf hg using hf.add hg
private lemma jm {f g : ℝ→ℝ} {v a b w d e : ℝ} (F : Jet f v a b) (G : Jet g w d e) :
    Jet (fun x=>f x*g x) (v*w) (a*w+v*d) (b*w+2*a*d+v*e) := by
  refine ⟨by simp [F.val,G.val],by convert! F.first.mul G.first using 1 <;> first | rfl | simp [F.val,G.val],?_,?_⟩
  · have gradient := (F.second.mul G.first).add (F.first.mul G.second)
    have GG : HasDerivAt (fun x=>deriv f x*g x+f x*deriv g x) (b*w+2*a*d+v*e) 1 := by
      convert! gradient using 1 <;> first | rfl | (simp [F.val,G.val,F.first.deriv,G.first.deriv] <;> ring)
    apply GG.congr_of_eventuallyEq
    filter_upwards [F.near,G.near] with x hf hg using (hf.hasDerivAt.mul hg.hasDerivAt).deriv
  · filter_upwards [F.near,G.near] with x hf hg using hf.mul hg
private lemma ji {f : ℝ→ℝ} {a b : ℝ} (F : Jet f 1 a b) :
    Jet (fun x=>(f x)⁻¹) 1 (-a) (2*a^2-b) := by
  have nz : f 1≠0 := by rw [F.val];norm_num
  have near : ∀ᶠ x in 𝓝 (1:ℝ), f x≠0 := F.first.continuousAt.eventually_ne nz
  refine ⟨by simp [F.val],by convert! F.first.inv nz using 1 <;> first | rfl | simp [F.val],?_,?_⟩
  · have gradient:=F.second.neg.div (F.first.pow 2) (pow_ne_zero 2 nz)
    have GG : HasDerivAt (fun x=> -(deriv f x)/(f x)^2) (2*a^2-b) 1 := by
      convert! gradient using 1 <;> first | rfl | (simp [F.val,F.first.deriv] <;> ring)
    apply GG.congr_of_eventuallyEq
    filter_upwards [F.near,near] with x hf hx using (hf.hasDerivAt.inv hx).deriv
  · filter_upwards [F.near,near] with x hf hx using hf.inv hx

/-- Sum over vertices of (twice the subtree order minus one) squared. -/
def energy : Forest→ℕ
  | .nil=>0
  | .cons k s => (2*count k+1)^2+energy k+energy s

private lemma forestJet (f : Forest) : Jet (branchSum f) (width f:ℝ)
    (2*(count f:ℝ)-width f) (2*(energy f:ℝ)-4*(count f:ℝ)+2*(width f:ℝ)) := by
  induction f with
  | nil => simpa [branchSum,width,count,energy] using jc 0
  | cons k s K S =>
    have den:=ja (jc ((width k:ℝ)+1)) (jm (jc (-1)) (jm jx K))
    have D : Jet (fun z:ℝ=>(width k:ℝ)+1+(-1)*(z*branchSum k z)) 1
        (-2*(count k:ℝ)) (-2*(energy k:ℝ)) := by
      convert den using 1 <;> ring
    have result:=ja (jm jx (ji D)) S
    convert result using 1 <;> simp only [branchSum,width,count,energy,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_two,Nat.cast_one] <;> ring

theorem exact_moment (f : Forest) (hf : 0<width f) :
    (width f:ℝ)*secondMoment f=2*(count f:ℝ)+2*(energy f:ℝ) := by
  have nz : (width f:ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt hf
  have J:=jm (jc (1/(width f:ℝ))) (jm jx (forestJet f))
  unfold secondMoment returnGen
  rw [J.second.deriv,J.first.deriv]
  field_simp <;> ring

private lemma bound (f : Forest) :
    3*(energy f:ℝ) ≤ 4*(count f:ℝ)^3-(count f:ℝ) := by
  induction f with
  | nil => simp [energy,count]
  | cons k s K S =>
    simp only [count,energy,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_one,Nat.cast_two]
    nlinarith [show 0≤12*((count k:ℝ)+1)*(count s:ℝ)*((count k:ℝ)+1+count s) by positivity]

private lemma path_count (m : ℕ) : count (path m)=m := by induction m <;> simp_all [path,count]
private lemma path_energy (m : ℕ) : 3*(energy (path m):ℝ)=4*(m:ℝ)^3-m := by
  induction m with
  | zero => simp [path,energy]
  | succ m ih =>
    simp only [path,energy,path_count,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_zero,Nat.cast_one,Nat.cast_two]
    linarith only [ih,show 3*(2*(m:ℝ)+1)^2+4*(m:ℝ)^3-m=4*((m:ℝ)+1)^3-((m:ℝ)+1) by ring]

private def extra : Forest → ℕ
  | .nil => 0
  | .cons k s => count k + extra s
private lemma count_split (f : Forest) : count f = width f + extra f := by
  induction f with
  | nil => rfl
  | cons k s K S => simp only [count,width,extra];omega

/-- A forest with q non-root vertices beyond the first level has at most this
much energy in excess of the unit contribution of each first-level vertex. -/
private lemma degree_energy (f : Forest) :
    3*(energy f:ℝ) ≤ 3*(width f:ℝ)+4*(extra f:ℝ)^3+12*(extra f:ℝ)^2+11*(extra f:ℝ) := by
  induction f with
  | nil => simp [energy,extra,width]
  | cons k s K S =>
    simp only [energy,extra,width,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_one,Nat.cast_two]
    have positive : 0 ≤ 12*(count k:ℝ)*(extra s:ℝ)*((count k:ℝ)+(extra s:ℝ)+2) := by positivity
    nlinarith [bound k]

/-- Sharp upper bound for fixed edge count and fixed starting degree. -/
theorem fixed_degree (f : Forest) (hf : 0 < width f) :
    let q : ℝ := (count f:ℝ) - (width f:ℝ)
    (width f:ℝ)*secondMoment f ≤ 2*(count f:ℝ)+2*(width f:ℝ)+(2/3)*(4*q^3+12*q^2+11*q) := by
  dsimp only
  have q : (count f:ℝ)-(width f:ℝ)=(extra f:ℝ) := by
    have h:=count_split f
    exact_mod_cast (show (count f:ℤ)-(width f:ℤ)=(extra f:ℤ) by omega)
  rw [q,exact_moment f hf]
  linarith only [degree_energy f]

def leaves : ℕ → Forest
  | 0 => .nil
  | n+1 => .cons .nil (leaves n)
def broom (q l : ℕ) : Forest := .cons (path q) (leaves l)
private lemma leaf_data (l : ℕ) : width (leaves l)=l ∧ count (leaves l)=l ∧ energy (leaves l)=l := by
  induction l with
  | zero => decide
  | succ l ih => simp [leaves,width,count,energy,ih.1,ih.2.1,ih.2.2];omega

/-- A path and l additional leaves attain the bound at degree l+1, for every q. -/
theorem broom_attains (q l : ℕ) : width (broom q l)=l+1 ∧ count (broom q l)=q+l+1 ∧
    (width (broom q l):ℝ)*secondMoment (broom q l) =
      2*(count (broom q l):ℝ)+2*(width (broom q l):ℝ)+(2/3)*(4*(q:ℝ)^3+12*(q:ℝ)^2+11*(q:ℝ)) := by
  have L:=leaf_data l
  have W : width (broom q l)=l+1 := by simp [broom,width,L.1,Nat.add_comm]
  have C : count (broom q l)=q+l+1 := by simp [broom,count,L.2.1,path_count];omega
  refine ⟨W,C,?_⟩
  rw [exact_moment _ (by omega),W]
  simp only [broom,energy,path_count,L.2.2,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_two,Nat.cast_one]
  linarith only [path_energy q,show 3*(2*(q:ℝ)+1)^2+4*(q:ℝ)^3-q=3+4*(q:ℝ)^3+12*(q:ℝ)^2+11*(q:ℝ) by ring]

theorem solved : type_of% @OMA.S_mo_435603.main := by
  constructor
  · intro f hf;rw [exact_moment f hf];linarith [bound f]
  · intro m hm
    have wid : width (path m)=1 := by obtain ⟨m,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm);rfl
    have H:=exact_moment (path m) (by omega)
    rw [wid,path_count] at H;push_cast at H
    linarith [path_energy m]
end TreeReturn
theorem OMA.solution : type_of% @OMA.S_mo_435603.main := TreeReturn.solved
