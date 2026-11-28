import OMAStatements.S_oeis_a342235
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Intervals

/-! # Distances in the tetrastix graph

The first coordinate is relative to the base vertex (1,0,0). Among the
vertices on its first coordinate axis only the even displacements are
allowed, and reaching any nonzero one requires a detour of two edges.
-/

namespace Conjectures.Tetrastix
abbrev Point := ℤ × ℤ × ℤ

def allowed (p : Point) : Prop :=
  ¬ ((p.1+1)%2=p.2.1%2 ∧ p.2.1%2=p.2.2%2)

abbrev Vertex := {p : Point // allowed p}

def unitStep (x y : ℤ) : Prop := x+1=y ∨ y+1=x

def near (p q : Point) : Prop :=
  (unitStep p.1 q.1 ∧ p.2.1=q.2.1 ∧ p.2.2=q.2.2) ∨
  (p.1=q.1 ∧ unitStep p.2.1 q.2.1 ∧ p.2.2=q.2.2) ∨
  (p.1=q.1 ∧ p.2.1=q.2.1 ∧ unitStep p.2.2 q.2.2)

def graph : SimpleGraph Vertex where
  Adj p q := near p.val q.val
  symm := by constructor; intro p q h; unfold near unitStep at *; omega
  loopless := by constructor; intro p; unfold near unitStep; omega

def origin : Vertex := ⟨(0,0,0),by unfold allowed; decide⟩

def norm (p : Point) := p.1.natAbs+p.2.1.natAbs+p.2.2.natAbs

def onAxis (p : Point) : Prop := p.1≠0 ∧ p.2.1=0 ∧ p.2.2=0

instance (p : Point) : Decidable (onAxis p) := by unfold onAxis; infer_instance

def length (p : Point) := norm p + if onAxis p then 2 else 0

theorem lipschitz (u v : Vertex) (h : graph.Adj u v) : length u.val ≤ length v.val+1 := by
  rcases u with ⟨⟨a,b,c⟩,hu⟩
  rcases v with ⟨⟨x,y,z⟩,hv⟩
  change near _ _ at h
  dsimp only [near,unitStep] at h
  dsimp only [allowed] at hu hv
  by_cases h₁ : onAxis (a,b,c) <;> by_cases h₂ : onAxis (x,y,z) <;>
    simp only [length,h₁,h₂,if_true,if_false] <;>
    dsimp only [norm,onAxis] at * <;>
    rcases h with ⟨h,rfl,rfl⟩ | ⟨rfl,h,rfl⟩ | ⟨rfl,rfl,h⟩ <;>
    rcases h with h|h <;> omega

def toward (s : ℤ) := if 0 < s then s-1 else s+1

theorem toward_step (s : ℤ) : unitStep s (toward s) := by
  unfold toward unitStep
  split <;> omega

theorem toward_norm {s : ℤ} (hs : s≠0) : (toward s).natAbs+1=s.natAbs := by
  unfold toward
  split <;> omega

theorem toward_zero {s : ℤ} (hz : toward s=0) : s%2=1 := by
  unfold toward at hz
  split at hz <;> omega

theorem precursor {a b c : ℤ} (hv : allowed (a,b,c)) (hne : (a,b,c) ≠ ((0,0,0) : Point)) :
    ∃ q : Point, allowed q ∧ near (a,b,c) q ∧ length q+1=length (a,b,c) := by
  dsimp only [allowed] at hv
  have nz : a≠0 ∨ b≠0 ∨ c≠0 := by
    by_contra! h
    exact hne (by simp [h])
  by_cases ax : b=0 ∧ c=0
  · obtain ⟨rfl,rfl⟩ := ax
    have ha : a≠0 := by omega
    refine ⟨(a,1,0),by dsimp only [allowed]; omega,Or.inr (Or.inl ⟨rfl,Or.inl rfl,rfl⟩),?_⟩
    simp [length,norm,onAxis,ha]
  have vOff : ¬onAxis (a,b,c) := fun h => ax h.2
  by_cases hx : a≠0 ∧ b%2≠c%2
  · refine ⟨(toward a,b,c),by dsimp only [allowed]; omega,
      Or.inl ⟨toward_step a,rfl,rfl⟩,?_⟩
    have h := toward_norm hx.1
    have off : ¬onAxis (toward a,b,c) := fun hh => ax hh.2
    simp only [length,if_neg vOff,if_neg off,add_zero,norm]
    omega
  by_cases hy : b≠0 ∧ (a+1)%2≠c%2
  · refine ⟨(a,toward b,c),by dsimp only [allowed]; omega,
      Or.inr (Or.inl ⟨rfl,toward_step b,rfl⟩),?_⟩
    have h := toward_norm hy.1
    have ht := @toward_zero b
    have off : ¬onAxis (a,toward b,c) := by
      rintro ⟨ha,hb,hc⟩
      have := ht hb
      dsimp at ha hc
      omega
    simp only [length,if_neg vOff,if_neg off,add_zero,norm]
    omega
  have hc : c≠0 ∧ (a+1)%2≠b%2 := by omega
  refine ⟨(a,b,toward c),by dsimp only [allowed]; omega,
    Or.inr (Or.inr ⟨rfl,rfl,toward_step c⟩),?_⟩
  have h := toward_norm hc.1
  have ht := @toward_zero c
  have off : ¬onAxis (a,b,toward c) := by
    rintro ⟨ha,hb,hc⟩
    have := ht hc
    dsimp at ha hb
    omega
  simp only [length,if_neg vOff,if_neg off,add_zero,norm]
  omega

theorem walking (v : Vertex) : ∃ w : graph.Walk v origin, w.length=length v.val := by
  generalize he : length v.val=n
  induction n using Nat.strong_induction_on generalizing v with
  | h n ih =>
    by_cases hv : v=origin
    · subst v
      exact ⟨.nil,he⟩
    rcases v with ⟨⟨a,b,c⟩,hv'⟩
    have hn : (a,b,c) ≠ ((0,0,0) : Point) := fun e => hv (Subtype.ext e)
    obtain ⟨q,hq,ha,hl⟩ := precursor hv' hn
    change length (a,b,c)=n at he
    have adj : graph.Adj (⟨(a,b,c),hv'⟩ : Vertex) ⟨q,hq⟩ := ha
    have hlt : length q < n := by omega
    obtain ⟨w,hw⟩ := ih _ hlt (⟨q,hq⟩ : Vertex) rfl
    exact ⟨.cons adj w,by simp only [SimpleGraph.Walk.length_cons,hw]; exact hl.trans he⟩

theorem walk_bound {u v : Vertex} (w : graph.Walk u v) :
    length u.val ≤ w.length+length v.val := by
  induction w with
  | nil => simp
  | cons ha w ih =>
    have h := lipschitz _ _ ha
    simp only [SimpleGraph.Walk.length_cons]
    omega

theorem distance (v : Vertex) : graph.dist origin v=length v.val := by
  rw [SimpleGraph.dist_comm]
  obtain ⟨w,hw⟩ := walking v
  apply le_antisymm (hw ▸ graph.dist_le w)
  obtain ⟨u,hu⟩ := SimpleGraph.Reachable.exists_walk_length_eq_dist
    (show graph.Reachable v origin from ⟨w⟩)
  simpa only [hu,show length origin.val=0 from rfl,add_zero] using walk_bound u

end Conjectures.Tetrastix

/-! # Signed parity classes in the tetrastix lattice

Each integer admits a unique representation as one of 2t, 2t+1,
−(2t+1), −(2t+2), with t nonnegative. In a fixed triple of such
classes an ordinary Manhattan sphere becomes a stars-and-bars count.
-/

namespace Conjectures.Tetrastix
open Finset
noncomputable section

abbrev Triple := ℕ × ℕ × ℕ
abbrev Box := Fin 4 × Fin 4 × Fin 4

def total (u : Triple) := u.1+u.2.1+u.2.2

def coord : Fin 4 → ℕ → ℤ
  | 0,t => 2*(t : ℤ)
  | 1,t => 2*(t : ℤ)+1
  | 2,t => -(2*(t : ℤ)+1)
  | 3,t => -(2*(t : ℤ)+2)

def offset : Fin 4 → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 2

theorem coord_inj (i j : Fin 4) (t u : ℕ) (h : coord i t=coord j u) :
    i=j ∧ t=u := by
  fin_cases i <;> fin_cases j <;> simp [coord] at * <;> omega

theorem coord_surj (x : ℤ) : ∃ (i : Fin 4) (t : ℕ), coord i t=x := by
  by_cases h : 0 ≤ x
  · by_cases e : x%2=0
    · exact ⟨0,(x/2).toNat,by simp [coord]; omega⟩
    · exact ⟨1,(x/2).toNat,by simp [coord]; omega⟩
  · by_cases e : x%2=1
    · exact ⟨2,((-x)/2).toNat,by simp [coord]; omega⟩
    · exact ⟨3,((-x-2)/2).toNat,by simp [coord]; omega⟩

theorem coord_abs (i : Fin 4) (t : ℕ) : (coord i t).natAbs=2*t+offset i := by
  fin_cases i <;> simp [coord,offset] <;> omega

theorem coord_mod (i : Fin 4) (t : ℕ) : coord i t%2=(offset i : ℤ)%2 := by
  fin_cases i <;> simp [coord,offset]

def encode (B : Box) (u : Triple) : Point :=
  (coord B.1 u.1, coord B.2.1 u.2.1, coord B.2.2 u.2.2)

def boxes : (Box × Triple) ≃ Point := Equiv.ofBijective (fun x => encode x.1 x.2) <| by
  constructor
  · rintro ⟨⟨i,j,k⟩,a,b,c⟩ ⟨⟨l,m,n⟩,x,y,z⟩ h
    change (coord i a,coord j b,coord k c)=(coord l x,coord m y,coord n z) at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h₁,h₂,h₃⟩ := h
    obtain ⟨rfl,rfl⟩ := coord_inj _ _ _ _ h₁
    obtain ⟨rfl,rfl⟩ := coord_inj _ _ _ _ h₂
    obtain ⟨rfl,rfl⟩ := coord_inj _ _ _ _ h₃
    rfl
  · rintro ⟨a,b,c⟩
    obtain ⟨i,x,rfl⟩ := coord_surj a
    obtain ⟨j,y,rfl⟩ := coord_surj b
    obtain ⟨k,z,rfl⟩ := coord_surj c
    exact ⟨⟨(i,j,k),(x,y,z)⟩,rfl⟩

def valid (B : Box) : Prop := ¬((offset B.1+1)%2=offset B.2.1%2 ∧
    offset B.2.1%2=offset B.2.2%2)

def base (B : Box) := offset B.1+offset B.2.1+offset B.2.2

theorem encode_valid (B : Box) (u : Triple) : allowed (encode B u) ↔ valid B := by
  dsimp only [allowed,encode,valid]
  have h₁ := coord_mod B.1 u.1
  have h₂ := coord_mod B.2.1 u.2.1
  have h₃ := coord_mod B.2.2 u.2.2
  omega

theorem encode_norm (B : Box) (u : Triple) : norm (encode B u)=2*total u+base B := by
  simp only [norm,encode,coord_abs,total,base]
  omega

def Cell (n : ℕ) (B : Box) := {u : Triple // valid B ∧ 2*total u+base B=n}

instance cellFinite (n : ℕ) (B : Box) : Finite (Cell n B) := by
  let f (x : Cell n B) : Fin (n+1) × Fin (n+1) × Fin (n+1) :=
    let h := x.property.2
    (⟨x.val.1,by dsimp [total] at h; omega⟩,
     ⟨x.val.2.1,by dsimp [total] at h; omega⟩,
     ⟨x.val.2.2,by dsimp [total] at h; omega⟩)
  apply Finite.of_injective f
  intro a b h
  apply Subtype.ext
  exact Prod.ext (congrArg (fun p => (p.1 : ℕ)) h)
    (Prod.ext (congrArg (fun p => (p.2.1 : ℕ)) h) (congrArg (fun p => (p.2.2 : ℕ)) h))

def manhattan (n : ℕ) := {v : Vertex // norm v.val=n}

def shellEquiv (n : ℕ) : (Σ B : Box, Cell n B) ≃ manhattan n := by
  let f (p : Σ B : Box, Cell n B) : manhattan n :=
    ⟨⟨encode p.1 p.2.val,(encode_valid _ _).mpr p.2.property.1⟩,
      (encode_norm _ _).trans p.2.property.2⟩
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨b,⟨x,hx⟩⟩ ⟨d,⟨y,hy⟩⟩ h
    have e : boxes (b,x)=boxes (d,y) := congrArg (fun v : manhattan n => v.val.val) h
    have ep := boxes.injective e
    obtain ⟨rfl,rfl⟩ : b=d ∧ x=y := by simpa only [Prod.mk.injEq] using ep
    rfl
  · rintro ⟨⟨v,hv⟩,hn⟩
    obtain ⟨⟨b,x⟩,h⟩ := boxes.surjective v
    change encode b x=v at h
    subst v
    exact ⟨⟨b,⟨x,(encode_valid _ _).mp hv,(encode_norm _ _).symm.trans hn⟩⟩,rfl⟩

instance (n : ℕ) : Finite (manhattan n) := Finite.of_equiv _ (shellEquiv n)

theorem manhattan_count (n : ℕ) : Nat.card (manhattan n)=∑ B : Box, Nat.card (Cell n B) := by
  rw [← Nat.card_congr (shellEquiv n),Nat.card_sigma]

end
end Conjectures.Tetrastix

/-! # Enumeration of the Manhattan spheres in the admissible parity classes -/

namespace Conjectures.Tetrastix
open Finset
noncomputable section

def simplex (n : ℕ) := {u : Triple // total u=n}

def simplexEquiv (n : ℕ) : simplex n ≃ (Σ i : Fin (n+1), Fin (n-i.val+1)) where
  toFun u := by
    rcases u with ⟨⟨a,b,c⟩,h⟩
    change a+b+c=n at h
    exact ⟨⟨a,by omega⟩,⟨b,by dsimp; omega⟩⟩
  invFun p := ⟨(p.1.val,p.2.val,n-p.1.val-p.2.val),by
    have h₁ := p.1.isLt
    have h₂ := p.2.isLt
    dsimp only [total]
    omega⟩
  left_inv := by
    rintro ⟨⟨a,b,c⟩,h⟩
    apply Subtype.ext
    change (a,b,n-a-b)=(a,b,c)
    change a+b+c=n at h
    simp only [Prod.mk.injEq,true_and]
    omega
  right_inv := by rintro ⟨⟨i,hi⟩,⟨j,hj⟩⟩; rfl

theorem simplex_count (n : ℕ) : 2*Nat.card (simplex n)=(n+1)*(n+2) := by
  rw [Nat.card_congr (simplexEquiv n),Nat.card_sigma]
  simp only [Nat.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => n-i+1)]
  have hr := sum_range_reflect (fun i => i+1) (n+1)
  simp only [Nat.add_sub_cancel] at hr
  rw [hr,sum_add_distrib]
  simp only [sum_const,card_range,nsmul_eq_mul,mul_one]
  have h := sum_range_id_mul_two (n+1)
  simp only [Nat.add_sub_cancel] at h
  nlinarith

instance (B : Box) : Decidable (valid B) := by unfold valid; infer_instance

def weight (n r : ℕ) := if r ≤ n ∧ (n-r)%2=0 then ((n-r)/2+1)*((n-r)/2+2) else 0

theorem cell_count (n : ℕ) (B : Box) : 2*Nat.card (Cell n B)=
    if valid B then weight n (base B) else 0 := by
  classical
  by_cases hv : valid B
  · rw [if_pos hv]
    unfold weight
    by_cases h : base B ≤ n ∧ (n-base B)%2=0
    · rw [if_pos h]
      let e : Cell n B ≃ simplex ((n-base B)/2) :=
        Equiv.subtypeEquivProp (funext fun x => propext (by
          simp only [hv,true_and]
          omega))
      rw [Nat.card_congr e,simplex_count]
    · rw [if_neg h]
      have : IsEmpty (Cell n B) := ⟨fun x => by have := x.property.2; omega⟩
      simp
  · rw [if_neg hv]
    have : IsEmpty (Cell n B) := ⟨fun x => hv x.property.1⟩
    simp

theorem sum_weights (f : ℕ → ℕ) :
    (∑ B : Box, if valid B then f (base B) else 0)=
      f 0+4*f 1+11*f 2+16*f 3+11*f 4+4*f 5+f 6 := by
  classical
  simp [Fintype.sum_prod_type,Fin.sum_univ_four,valid,base,offset]
  ring

theorem count_twice (n : ℕ) : 2*Nat.card (manhattan n)=
    weight n 0+4*weight n 1+11*weight n 2+16*weight n 3+
    11*weight n 4+4*weight n 5+weight n 6 := by
  classical
  rw [manhattan_count,mul_sum]
  simp_rw [cell_count]
  exact sum_weights (weight n)

theorem manhattan_even (m : ℕ) : Nat.card (manhattan (2*m+6))=3*(2*m+6)^2+2 := by
  have h := count_twice (2*m+6)
  have h0 : weight (2*m+6) 0=(m+3+1)*(m+3+2) := by
    unfold weight
    rw [if_pos (by omega),show (2*m+6-0)/2=m+3 by omega]
  have h1 : weight (2*m+6) 1=0 := if_neg (by omega)
  have h2 : weight (2*m+6) 2=(m+2+1)*(m+2+2) := by
    unfold weight
    rw [if_pos (by omega),show (2*m+6-2)/2=m+2 by omega]
  have h3 : weight (2*m+6) 3=0 := if_neg (by omega)
  have h4 : weight (2*m+6) 4=(m+1+1)*(m+1+2) := by
    unfold weight
    rw [if_pos (by omega),show (2*m+6-4)/2=m+1 by omega]
  have h5 : weight (2*m+6) 5=0 := if_neg (by omega)
  have h6 : weight (2*m+6) 6=(m+0+1)*(m+0+2) := by
    unfold weight
    rw [if_pos (by omega),show (2*m+6-6)/2=m+0 by omega]
  rw [h0,h1,h2,h3,h4,h5,h6] at h
  nlinarith

theorem manhattan_odd (m : ℕ) : Nat.card (manhattan (2*m+7))=3*(2*m+7)^2+1 := by
  have h := count_twice (2*m+7)
  have h0 : weight (2*m+7) 0=0 := if_neg (by omega)
  have h1 : weight (2*m+7) 1=(m+3+1)*(m+3+2) := by
    unfold weight
    rw [if_pos (by omega),show (2*m+7-1)/2=m+3 by omega]
  have h2 : weight (2*m+7) 2=0 := if_neg (by omega)
  have h3 : weight (2*m+7) 3=(m+2+1)*(m+2+2) := by
    unfold weight
    rw [if_pos (by omega),show (2*m+7-3)/2=m+2 by omega]
  have h4 : weight (2*m+7) 4=0 := if_neg (by omega)
  have h5 : weight (2*m+7) 5=(m+1+1)*(m+1+2) := by
    unfold weight
    rw [if_pos (by omega),show (2*m+7-5)/2=m+1 by omega]
  have h6 : weight (2*m+7) 6=0 := if_neg (by omega)
  rw [h0,h1,h2,h3,h4,h5,h6] at h
  nlinarith

theorem manhattan_formula (n : ℕ) : Nat.card (manhattan n)=
    if n=0 then 1 else if n%2=0 then 3*n^2+2 else 3*n^2+1 := by
  by_cases h : n < 6
  · have h₁ := count_twice n
    interval_cases n <;> norm_num [weight] at * <;> omega
  · by_cases e : n%2=0
    · rw [if_neg (by omega),if_pos e]
      obtain ⟨m,hm⟩ : ∃ m, n=2*m+6 := ⟨(n-6)/2,by omega⟩
      simpa only [hm] using manhattan_even m
    · rw [if_neg (by omega),if_neg e]
      obtain ⟨m,hm⟩ : ∃ m, n=2*m+7 := ⟨(n-7)/2,by omega⟩
      simpa only [hm] using manhattan_odd m

end
end Conjectures.Tetrastix

/-! # The tetrastix coordination sequence (OEIS A342235)

The two nonzero axial vertices on each even Manhattan sphere move to
the next even graph sphere. All such transfers cancel from radius four
onwards. Radius two loses its two axial vertices.
-/

namespace Conjectures.Tetrastix
noncomputable section

def Away (n : ℕ) := {v : Vertex // ¬onAxis v.val ∧ norm v.val=n}
def Axial (d n : ℕ) := {v : Vertex // onAxis v.val ∧ norm v.val+d=n}
def shell (d n : ℕ) := {v : Vertex // (if onAxis v.val then norm v.val+d else norm v.val)=n}

instance awayFinite (n : ℕ) : Finite (Away n) := by
  let f (v : Away n) : manhattan n := ⟨v.val,v.property.2⟩
  exact Finite.of_injective f (fun _ _ h => Subtype.ext (congrArg (fun v : manhattan n => v.val) h))

theorem axis_info (d n : ℕ) : Finite (Axial d n) ∧
    Nat.card (Axial d n) = if d < n ∧ (n-d)%2=0 then 2 else 0 := by
  by_cases h : d < n ∧ (n-d)%2=0
  · rw [if_pos h]
    let t := n-d
    have ht : 0 < t := by dsimp [t]; omega
    have he : t%2=0 := h.2
    let pt (b : Bool) : Point := (if b then (t : ℤ) else -(t : ℤ),0,0)
    have va (b : Bool) : allowed (pt b) := by
      cases b <;> dsimp [pt,allowed] <;> omega
    have ax (b : Bool) : onAxis (pt b) := by
      cases b <;> dsimp [pt,onAxis] <;> omega
    have nu (b : Bool) : norm (pt b)+d=n := by
      cases b <;> simp [pt,norm,t] <;> omega
    let f (b : Bool) : Axial d n := ⟨⟨pt b,va b⟩,ax b,nu b⟩
    have inj : Function.Injective f := by
      intro b c eq
      have e := congrArg (fun v : Axial d n => v.val.val.1) eq
      cases b <;> cases c <;> simp [f,pt] at * <;> omega
    have sur : Function.Surjective f := by
      rintro ⟨⟨⟨x,y,z⟩,hv⟩,ha,hn⟩
      have hx : x≠0 := ha.1
      have hy : y=0 := ha.2.1
      have hz : z=0 := ha.2.2
      subst y
      subst z
      change x.natAbs+0+0+d=n at hn
      by_cases pos : 0 < x
      · refine ⟨true,Subtype.ext (Subtype.ext ?_)⟩
        change ((t : ℤ),0,0)=(x,0,0)
        have e : (t : ℤ)=x := by dsimp [t]; omega
        rw [e]
      · refine ⟨false,Subtype.ext (Subtype.ext ?_)⟩
        change (-(t : ℤ),0,0)=(x,0,0)
        have e : -(t : ℤ)=x := by dsimp [t]; omega
        rw [e]
    let e := Equiv.ofBijective f ⟨inj,sur⟩
    exact ⟨Finite.of_equiv Bool e,(Nat.card_congr e).symm.trans (by simp [Nat.card_eq_fintype_card])⟩
  · rw [if_neg h]
    have emp : IsEmpty (Axial d n) := by
      constructor
      rintro ⟨⟨⟨x,y,z⟩,hv⟩,ha,hn⟩
      have hx : x≠0 := ha.1
      have hy : y=0 := ha.2.1
      have hz : z=0 := ha.2.2
      subst y
      subst z
      change x.natAbs+0+0+d=n at hn
      dsimp only [allowed] at hv
      omega
    exact ⟨inferInstance,by simp⟩

def splitShell (d n : ℕ) : Away n ⊕ Axial d n ≃ shell d n where
  toFun
    | .inl v => ⟨v.val,by simpa only [if_neg v.property.1] using v.property.2⟩
    | .inr v => ⟨v.val,by simpa only [if_pos v.property.1] using v.property.2⟩
  invFun v := if h : onAxis v.val.val then
    .inr ⟨v.val,h,by simpa only [if_pos h] using v.property⟩ else
    .inl ⟨v.val,h,by simpa only [if_neg h] using v.property⟩
  left_inv := by
    rintro (v|v)
    · simp only [dif_neg v.property.1]
      rfl
    · simp only [dif_pos v.property.1]
      rfl
  right_inv := by
    intro v
    by_cases h : onAxis v.val.val
    · simp only [dif_pos h]; rfl
    · simp only [dif_neg h]; rfl

theorem shell_count (d n : ℕ) : Nat.card (shell d n)=
    Nat.card (Away n) + if d < n ∧ (n-d)%2=0 then 2 else 0 := by
  obtain ⟨hf,h⟩ := axis_info d n
  rw [← Nat.card_congr (splitShell d n),Nat.card_sum,h]

def sequence (n : ℕ) := Nat.card {v : Vertex // graph.dist origin v=n}

theorem remove_axis (n : ℕ) :
    sequence n + (if 0 < n ∧ n%2=0 then 2 else 0) =
    Nat.card (manhattan n) + (if 2 < n ∧ (n-2)%2=0 then 2 else 0) := by
  let zero : shell 0 n ≃ manhattan n := Equiv.subtypeEquivRight fun _ => by
    simp only [Nat.add_zero,ite_self]
  let two : shell 2 n ≃ {v : Vertex // graph.dist origin v=n} :=
    Equiv.subtypeEquivRight fun v => by
      rw [distance,length]
      by_cases h : onAxis v.val <;> simp only [h,if_true,if_false,add_zero]
  rw [sequence,← Nat.card_congr two,← Nat.card_congr zero,shell_count,shell_count,Nat.sub_zero]
  omega

theorem sphere_formula (n : ℕ) : sequence n=
    if n=0 then 1 else if n=2 then 12 else if n%2=0 then 3*n^2+2 else 3*n^2+1 := by
  have h := remove_axis n
  rw [manhattan_formula] at h
  by_cases h₀ : n=0
  · subst n
    norm_num at *
    assumption
  by_cases h₂ : n=2
  · subst n
    norm_num at *
    omega
  by_cases even : n%2=0
  · have hi : 2 < n := by omega
    have hp : (n-2)%2=0 := by omega
    simp [h₀,h₂,even,hi,hp,Nat.pos_of_ne_zero h₀] at *
    omega
  · have hp : ¬(2 < n ∧ (n-2)%2=0) := by omega
    simpa [h₀,h₂,even,hp] using h

def second (i : ℕ) : ℤ := (sequence (i+2) : ℤ)-2*(sequence (i+1) : ℤ)+sequence i

theorem wechsler (i : ℕ) : second i=
    if i=0 then 5 else if i=1 then 8 else if i=2 then 6 else if i%2=1 then 4 else 8 := by
  by_cases hi : i < 3
  · interval_cases i <;> norm_num [second,sphere_formula]
  have nz (j : ℕ) (hj : i ≤ j) : j≠0 ∧ j≠1 ∧ j≠2 := by omega
  have h₀ := nz i (by omega)
  have h₁ := nz (i+1) (by omega)
  by_cases even : i%2=0
  · have e₁ : (i+1)%2≠0 := by omega
    have e₂ : (i+2)%2=0 := by omega
    simp [second,sphere_formula,h₀,h₁,even,e₁,e₂]
    ring
  · have e : i%2=1 := by omega
    have e₁ : (i+1)%2=0 := by omega
    simp [second,sphere_formula,h₀,h₁,e,e₁]
    ring

end
end Conjectures.Tetrastix

/-! # The original unshifted lattice description of the tetrastix graph -/

namespace Conjectures.Tetrastix
noncomputable section

def admissible (v : Point) := ¬(v.1%2=v.2.1%2 ∧ v.2.1%2=v.2.2%2)
abbrev Lattice := {p : Point // admissible p}

def tetragraph : SimpleGraph Lattice where
  Adj u v := near u.val v.val
  symm := by constructor; intro p q h; unfold near unitStep at *; omega
  loopless := by constructor; intro p; unfold near unitStep; omega

def center : Lattice := ⟨(1,0,0),by unfold admissible; decide⟩

def translation : SimpleGraph.Iso graph tetragraph where
  toFun p := ⟨(p.val.1+1,p.val.2),p.property⟩
  invFun p := ⟨(p.val.1-1,p.val.2),by
    have h := p.property
    simpa only [admissible,allowed,sub_add_cancel] using h⟩
  left_inv p := Subtype.ext (by simp)
  right_inv p := Subtype.ext (by simp)
  map_rel_iff' := by
    intro p q
    change near (p.val.1+1,p.val.2) (q.val.1+1,q.val.2) ↔ near p.val q.val
    dsimp only [near,unitStep]
    omega

theorem original_distance (v : Vertex) :
    tetragraph.dist center (translation v)=graph.dist origin v := by
  obtain ⟨w,hw⟩ := walking v
  have reach : graph.Reachable origin v := ⟨w.reverse⟩
  obtain ⟨p,hp⟩ := reach.exists_walk_length_eq_dist
  let mapped := p.map translation.toHom
  have reach' : tetragraph.Reachable center (translation v) := ⟨mapped⟩
  obtain ⟨q,hq⟩ := reach'.exists_walk_length_eq_dist
  apply le_antisymm
  · exact (tetragraph.dist_le mapped).trans_eq ((SimpleGraph.Walk.length_map ..).trans hp)
  · have h := graph.dist_le (q.map translation.symm.toHom)
    change graph.dist (translation.symm (translation origin)) (translation.symm (translation v)) ≤ _ at h
    simpa only [RelIso.symm_apply_apply,SimpleGraph.Walk.length_map,hq] using h

def coordination (n : ℕ) := Nat.card {p : Lattice // tetragraph.dist center p=n}

theorem coordination_eq (n : ℕ) : coordination n=sequence n := by
  let e : {v : Vertex // graph.dist origin v=n} ≃ {v : Lattice // tetragraph.dist center v=n} :=
    translation.toEquiv.subtypeEquiv fun x => (original_distance x).symm.congr_left
  exact (Nat.card_congr e).symm

theorem coordination_second (i : ℕ) : (coordination (i+2) : ℤ)-2*(coordination (i+1) : ℤ)+coordination i=
    if i=0 then 5 else if i=1 then 8 else if i=2 then 6 else if i%2=1 then 4 else 8 := by
  simpa only [coordination_eq,second] using wechsler i

end
end Conjectures.Tetrastix

theorem OMA.solution : type_of% @OMA.S_oeis_a342235.main :=
  Conjectures.Tetrastix.coordination_second
