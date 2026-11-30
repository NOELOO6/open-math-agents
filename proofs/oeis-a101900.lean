import OMAStatements.S_oeis_a101900
import Mathlib


namespace Conjectures.DottedEmbedding
open Function Set
noncomputable section
open Classical
variable {X Y X' Y' : Type*} [LinearOrder X] [LinearOrder Y] [LinearOrder X'] [LinearOrder Y']

def Valid (p : Y ↪ X) : Prop := ∀ a b, p a < p b → b < a →
    (∃ x, x ∉ range p ∧ p a < x ∧ x < p b) ∨
    (∃ z, b < z ∧ z < a ∧ p z < p a) ∨
    (∃ z, a < z ∧ p a < p z ∧ p z < p b)

abbrev Draw (X Y : Type*) [LinearOrder X] [LinearOrder Y] := {p : Y ↪ X // Valid p}

def move (u : X ≃o X') (v : Y ≃o Y') (p : Y ↪ X) : Y' ↪ X' :=
  (v.symm.toOrderEmbedding.toEmbedding.trans p).trans u.toOrderEmbedding.toEmbedding

theorem move_valid (u : X ≃o X') (v : Y ≃o Y') (p : Y ↪ X) (h : Valid p) : Valid (move u v p) := by
  intro a b hx hy
  have hfun : ∀ z, move u v p z = u (p (v.symm z)) := fun _ => rfl
  simp only [hfun,u.lt_iff_lt] at hx
  rcases h _ _ hx (v.symm.strictMono hy) with ⟨x,hx,h₁,h₂⟩|⟨z,h₁,h₂,h₃⟩|⟨z,h₁,h₂,h₃⟩
  · refine Or.inl ⟨u x,?_,u.strictMono h₁,u.strictMono h₂⟩
    rintro ⟨z,hz⟩
    exact hx ⟨_,u.injective hz⟩
  · exact Or.inr <| Or.inl ⟨v z,by simpa using v.strictMono h₁,by simpa using v.strictMono h₂,by simpa [hfun] using h₃⟩
  · exact Or.inr <| Or.inr ⟨v z,by simpa using v.strictMono h₁,by simpa [hfun] using h₂,by simpa [hfun] using h₃⟩

def moveEquiv (u : X ≃o X') (v : Y ≃o Y') : Draw X Y ≃ Draw X' Y' where
  toFun p := ⟨_,move_valid u v p.1 p.2⟩
  invFun p := ⟨_,move_valid u.symm v.symm p.1 p.2⟩
  left_inv p := by ext z; simp [move]
  right_inv p := by ext z; simp [move]

abbrev Left (c : X) := {x : X // x < c}
abbrev Right (c : X) := {x : X // c < x}
abbrev Free {A B : Type*} (r : A ↪ B) := {y : B // y ∉ range r}

def join {c : X} (r : Right c ↪ Y) (l : Free r ↪ Left c) : Y ↪ X where
  toFun y := if h : ∃ t, r t = y then (Classical.choose h).1 else (l ⟨y,h⟩).1
  inj' := by
    intro a b h
    dsimp only at h
    split_ifs at h with ha hb hb
    · have e : Classical.choose ha = Classical.choose hb := Subtype.ext h
      exact (Classical.choose_spec ha).symm.trans ((congrArg r e).trans (Classical.choose_spec hb))
    · have h₁ := (Classical.choose ha).2
      have h₂ := (l ⟨b,hb⟩).2
      exact False.elim ((h ▸ h₁).asymm h₂)
    · have h₁ := (Classical.choose hb).2
      have h₂ := (l ⟨a,ha⟩).2
      exact False.elim ((h ▸ h₂).asymm h₁)
    · exact congrArg Subtype.val (l.injective (Subtype.ext h))

@[simp] theorem join_r {c : X} (r : Right c ↪ Y) (l : Free r ↪ Left c) (t : Right c) :
    join r l (r t) = t.val := by
  change dite _ _ _ = _
  rw [dif_pos (show ∃ z, r z = r t from ⟨t,rfl⟩)]
  apply congrArg Subtype.val
  apply r.injective
  exact Classical.choose_spec (show ∃ z, r z = r t from ⟨t,rfl⟩)

@[simp] theorem join_l {c : X} (r : Right c ↪ Y) (l : Free r ↪ Left c) (y : Free r) :
    join r l y.val = (l y).val := by
  change dite _ _ _ = _
  rw [dif_neg (show ¬ ∃ t, r t = y.val from y.2)]

theorem split_rank {c : X} (r : Right c ↪ Y) (y : Y) :
    (∃ a : Free r, a.val=y) ∨ ∃ b, r b=y := by
  by_cases h : y ∈ range r
  · exact Or.inr h
  · exact Or.inl ⟨⟨y,h⟩,rfl⟩

theorem split_slot {c : X} (x : X) : (∃ z : Left c, z.val=x) ∨ x=c ∨ ∃ z : Right c, z.val=x := by
  rcases lt_trichotomy x c with h|h|h
  · exact Or.inl ⟨⟨x,h⟩,rfl⟩
  · exact Or.inr <| Or.inl h
  · exact Or.inr <| Or.inr ⟨⟨x,h⟩,rfl⟩

theorem join_gap {c : X} (r : Right c ↪ Y) (l : Free r ↪ Left c) (x : X) :
    x ∉ range (join r l) ↔ x = c ∨ ∃ u : Left c, u.val=x ∧ u ∉ range l := by
  constructor
  · intro hn
    rcases split_slot (c:=c) x with ⟨u,rfl⟩|rfl|⟨u,rfl⟩
    · refine Or.inr ⟨u,rfl,?_⟩
      rintro ⟨a,rfl⟩
      exact hn ⟨_,join_l r l a⟩
    · exact Or.inl rfl
    · exact False.elim (hn ⟨_,join_r r l u⟩)
  · rintro (rfl|⟨u,rfl,hu⟩) ⟨y,hy⟩
    · rcases split_rank r y with ⟨a,rfl⟩|⟨a,rfl⟩
      · rw [join_l] at hy; exact (l a).2.ne hy
      · rw [join_r] at hy; exact a.2.ne' hy
    · rcases split_rank r y with ⟨a,rfl⟩|⟨a,rfl⟩
      · rw [join_l] at hy; exact hu ⟨a,Subtype.ext hy⟩
      · rw [join_r] at hy; exact ((hy ▸ a.2).asymm u.2)

end
end Conjectures.DottedEmbedding


namespace Conjectures.DottedEmbedding
open Set
noncomputable section
open Classical
variable {X Y : Type*} [LinearOrder X] [LinearOrder Y]

def reflected {c : X} (r : Right c ↪ Y) : (Right c)ᵒᵈ ↪ Yᵒᵈ := r

theorem reflected_iff {c : X} (r : Right c ↪ Y) :
    Valid (reflected r) ↔ ∀ a b : Right c, r b < r a → a < b →
    (∃ x : Y, x ∉ range r ∧ x < r a ∧ r b < x) ∨
    (∃ z : Right c, z < b ∧ a < z ∧ r a < r z) ∨
    (∃ z : Right c, z < a ∧ r z < r a ∧ r b < r z) := Iff.rfl

theorem join_valid {c : X} (r : Right c ↪ Y) (l : Free r ↪ Left c) :
    Valid (join r l) ↔ Valid l ∧ Valid (reflected r) := by
  rw [reflected_iff]
  constructor
  · intro h
    constructor
    · intro a b hx hy
      have H := h a.val b.val (by simp only [join_l]; exact hx : join r l a.val < join r l b.val) hy
      rcases H with ⟨x,hg,h₁,h₂⟩|⟨z,h₁,h₂,h₃⟩|⟨z,h₁,h₂,h₃⟩
      · rw [join_l] at h₁ h₂
        rcases (join_gap r l x).mp hg with rfl|⟨u,rfl,hu⟩
        · exact False.elim ((l b).2.asymm h₂)
        · exact Or.inl ⟨u,hu,h₁,h₂⟩
      · rcases split_rank r z with ⟨w,rfl⟩|⟨w,rfl⟩
        · rw [join_l,join_l] at h₃
          exact Or.inr <| Or.inl ⟨w,h₁,h₂,h₃⟩
        · rw [join_r,join_l] at h₃
          exact False.elim (w.2.asymm (h₃.trans (l a).2))
      · rcases split_rank r z with ⟨w,rfl⟩|⟨w,rfl⟩
        · rw [join_l,join_l] at h₂ h₃
          exact Or.inr <| Or.inr ⟨w,h₁,h₂,h₃⟩
        · rw [join_r,join_l] at h₃
          exact False.elim (w.2.asymm (h₃.trans (l b).2))
    · intro a b hx hy
      change r b < r a at hx
      change a.val < b.val at hy
      have H := h (r a) (r b) (by simpa only [join_r] using hy) hx
      rcases H with ⟨x,hg,h₁,h₂⟩|⟨z,h₁,h₂,h₃⟩|⟨z,h₁,h₂,h₃⟩
      · rw [join_r] at h₁
        rcases (join_gap r l x).mp hg with rfl|⟨w,rfl,_⟩
        · exact False.elim (a.2.asymm h₁)
        · exact False.elim (w.2.asymm (a.2.trans h₁))
      · rcases split_rank r z with ⟨w,rfl⟩|⟨w,rfl⟩
        · exact Or.inl ⟨w.val,w.property,h₂,h₁⟩
        · rw [join_r,join_r] at h₃
          exact Or.inr <| Or.inr ⟨w,h₃,h₂,h₁⟩
      · rcases split_rank r z with ⟨w,rfl⟩|⟨w,rfl⟩
        · rw [join_r,join_l] at h₂
          exact False.elim ((l w).2.asymm (a.2.trans h₂))
        · rw [join_r,join_r] at h₂ h₃
          exact Or.inr <| Or.inl ⟨w,h₃,h₂,h₁⟩
  · rintro ⟨hl,hr⟩ a b hx hy
    rcases split_rank r a with ⟨a,rfl⟩|⟨a,rfl⟩ <;> rcases split_rank r b with ⟨b,rfl⟩|⟨b,rfl⟩
    · simp only [join_l] at hx ⊢
      rcases hl a b hx hy with ⟨x,hg,h₁,h₂⟩|⟨z,h₁,h₂,h₃⟩|⟨z,h₁,h₂,h₃⟩
      · exact Or.inl ⟨x.val,(join_gap ..).mpr (Or.inr ⟨x,rfl,hg⟩),h₁,h₂⟩
      · exact Or.inr <| Or.inl ⟨z.val,h₁,h₂,by simp only [join_l]; exact h₃⟩
      · exact Or.inr <| Or.inr ⟨z.val,h₁,by simp only [join_l]; exact h₂,by simp only [join_l]; exact h₃⟩
    · exact Or.inl ⟨c,(join_gap ..).mpr (Or.inl rfl),by simpa only [join_l] using (l a).2,by simpa only [join_r] using b.2⟩
    · simp only [join_l,join_r] at hx
      exact False.elim (a.2.asymm (hx.trans (l b).2))
    · simp only [join_r] at hx ⊢
      rcases hr a b hy hx with ⟨z,hg,h₁,h₂⟩|⟨z,h₁,h₂,h₃⟩|⟨z,h₁,h₂,h₃⟩
      · refine Or.inr <| Or.inl ⟨z,h₂,h₁,?_⟩
        have hh := (join_l r l (⟨z,hg⟩ : Free r))
        exact hh.le.trans_lt ((l ⟨z,hg⟩).2.trans a.2)
      · exact Or.inr <| Or.inr ⟨r z,h₃,by simp only [join_r]; exact h₂,by simp only [join_r]; exact h₁⟩
      · exact Or.inr <| Or.inl ⟨r z,h₃,h₂,by simp only [join_r]; exact h₁⟩

end
end Conjectures.DottedEmbedding


namespace Conjectures.DottedEmbedding
open Function Set Finset
noncomputable section
open Classical
variable {X Y : Type*} [LinearOrder X] [LinearOrder Y]

def Last (p : Y ↪ X) (c : X) : Prop := c ∉ Set.range p ∧ ∀ x, c < x → x ∈ Set.range p

theorem Last.unique {p : Y ↪ X} {c d : X} (h : Last p c) (g : Last p d) : c = d := by
  apply le_antisymm <;> apply le_of_not_gt
  · exact fun t => h.1 (g.2 _ t)
  · exact fun t => g.1 (h.2 _ t)

theorem last_join {c : X} (r : Right c ↪ Y) (l : Free r ↪ Left c) : Last (join r l) c :=
  ⟨(join_gap ..).mpr (Or.inl rfl),fun x hx => ⟨_,join_r r l ⟨x,hx⟩⟩⟩

def rightOf (p : Y ↪ X) {c} (h : Last p c) : Right c ↪ Y where
  toFun t := (h.2 _ t.2).choose
  inj' := by
    intro x y e
    apply Subtype.ext
    exact (h.2 _ x.2).choose_spec.symm.trans ((congrArg p e).trans (h.2 _ y.2).choose_spec)

@[simp] theorem rightOf_pos (p : Y ↪ X) {c} (h : Last p c) (t : Right c) :
    p (rightOf p h t)=t.val := (h.2 _ t.2).choose_spec

def leftOf (p : Y ↪ X) {c} (h : Last p c) : Free (rightOf p h) ↪ Left c where
  toFun y := ⟨p y.val,by
    rcases lt_trichotomy (p y.val) c with hl|he|hr
    · exact hl
    · exact False.elim (h.1 ⟨_,he⟩)
    · exact False.elim (y.2 ⟨⟨_,hr⟩,p.injective (rightOf_pos p h ⟨_,hr⟩)⟩)⟩
  inj' := fun _ _ e => Subtype.ext (p.injective (congrArg Subtype.val e))

theorem reassemble (p : Y ↪ X) {c} (h : Last p c) :
    join (rightOf p h) (leftOf p h) = p := by
  ext y
  rcases split_rank (rightOf p h) y with ⟨a,rfl⟩|⟨b,rfl⟩
  · rw [join_l]; rfl
  · rw [join_r,rightOf_pos]

abbrev Packs (X Y : Type*) [LinearOrder X] [LinearOrder Y] :=
  Σ c : X, Σ r : Draw Yᵒᵈ (Right c)ᵒᵈ, Draw (Left c) (Free (B:=Y) r.1)

def glue (w : Packs X Y) : Draw X Y :=
  ⟨join w.2.1.val w.2.2.val,(join_valid ..).mpr ⟨w.2.2.2,w.2.1.2⟩⟩

theorem glue_inj : Injective (glue (X:=X) (Y:=Y)) := by
  rintro ⟨c,⟨r,hr⟩,⟨l,hl⟩⟩ ⟨d,⟨s,hs⟩,⟨k,hk⟩⟩ e
  have eq : join r l=join s k := congrArg Subtype.val e
  obtain rfl : c=d := Last.unique (p:=join s k) (eq ▸ last_join r l) (last_join s k)
  obtain rfl : r=s := by
    ext x
    apply (join s k).injective
    exact ((congrArg (fun q : Y ↪ X => q (r x)) eq).symm.trans (join_r r l x)).trans (join_r s k x).symm
  obtain rfl : l=k := by
    ext x
    exact ((join_l r l x).symm.trans (congrArg (fun (p : Y ↪ X) => p x.val) eq)).trans (join_l r k x)
  rfl

theorem exists_last [Fintype X] [Fintype Y] (p : Y ↪ X) (hlt : Fintype.card Y < Fintype.card X) :
    ∃ c, Last p c := by
  have nh : ∃ x, x ∉ Set.range p := by
    by_contra! he
    exact (not_le.mpr hlt) (Fintype.card_le_of_surjective _ he)
  let f := univ.filter fun x => x ∉ Set.range p
  have hf : f.Nonempty := by
    obtain ⟨x,hx⟩ := nh
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  refine ⟨f.max' hf, (mem_filter.mp (f.max'_mem hf)).2,?_⟩
  intro x hx
  by_contra h
  exact (not_le.mpr hx) (le_max' f x (mem_filter.mpr ⟨mem_univ _,h⟩))

theorem glue_surj [Fintype X] [Fintype Y] (hlt : Fintype.card Y < Fintype.card X) :
    Surjective (glue (X:=X) (Y:=Y)) := by
  rintro ⟨p,hp⟩
  obtain ⟨c,hc⟩ := exists_last p hlt
  have vv := (join_valid (rightOf p hc) (leftOf p hc)).mp (by simpa only [reassemble] using hp)
  exact ⟨⟨c,⟨rightOf p hc,vv.2⟩,⟨leftOf p hc,vv.1⟩⟩,Subtype.ext (reassemble p hc)⟩

end
end Conjectures.DottedEmbedding


namespace Conjectures.DottedEmbedding
open Function Set Finset
noncomputable section
open Classical

def total (N m : ℕ) : ℕ := Fintype.card (Draw (Fin N) (Fin m))
def count (m k : ℕ) : ℕ := total (m+k) m

end
end Conjectures.DottedEmbedding

namespace Conjectures.DottedEmbedding
open Function Set Finset
noncomputable section
open Classical

theorem draw_card (X Y : Type*) [LinearOrder X] [LinearOrder Y] [Fintype X] [Fintype Y] :
    Fintype.card (Draw X Y) = total (Fintype.card X) (Fintype.card Y) := by
  exact Fintype.card_congr (moveEquiv (Fintype.orderIsoFinOfCardEq X rfl).symm
    (Fintype.orderIsoFinOfCardEq Y rfl).symm)

theorem left_card {N : ℕ} (c : Fin N) : Fintype.card (Left c) = c.val := by
  rw [Fintype.card_of_subtype (Finset.Iio c) (by simp)]
  exact Fin.card_Iio _

theorem right_card {N : ℕ} (c : Fin N) : Fintype.card (Right c) = N-1-c.val := by
  rw [Fintype.card_of_subtype (Finset.Ioi c) (by simp)]
  exact Fin.card_Ioi _

theorem free_card {A B : Type*} [Fintype A] [Fintype B] (r : A ↪ B) :
    Fintype.card (Free r) = Fintype.card B - Fintype.card A := by
  change Fintype.card {y : B // y ∉ Set.range r}=_
  rw [Fintype.card_subtype_compl,Fintype.card_range]

theorem nat_free_card {A B : Type*} [Fintype A] [Fintype B] (r : A ↪ B) :
    Nat.card (Free r) = Fintype.card B - Fintype.card A := by
  rw [Nat.card_eq_fintype_card]
  exact free_card r

set_option maxHeartbeats 1900000 in
theorem sum_cut (N m : ℕ) (h : m < N) :
    total N m = ∑ c : Fin N, total m (N-1-c.val) * total c.val (m-(N-1-c.val)) := by
  have eq := Fintype.card_congr (Equiv.ofBijective (glue (X:=Fin N) (Y:=Fin m))
    ⟨glue_inj,glue_surj (by simpa using h)⟩)
  change Fintype.card (Packs (Fin N) (Fin m)) = total N m at eq
  rw [←eq]
  unfold Packs
  rw [Fintype.card_sigma]
  apply sum_congr rfl
  intro c _
  rw [Fintype.card_sigma]
  have a (r : Draw (Fin m)ᵒᵈ (Right c)ᵒᵈ) :
      Fintype.card (Draw (Left c) (Free (B:=Fin m) r.val)) = total c.val (m-(N-1-c.val)) := by
    rw [draw_card,left_card]
    congr 1
    let rr : Right c ↪ Fin m := r.val
    calc
      _ = Nat.card (Free rr) := (Nat.card_eq_fintype_card (α:=Free rr)).symm
      _ = Fintype.card (Fin m) - Fintype.card (Right c) := nat_free_card rr
      _ = _ := congrArg₂ Nat.sub (Fintype.card_fin m) (right_card c)
  simp_rw [a]
  simp only [sum_const,card_univ,nsmul_eq_mul]
  congr 1
  rw [draw_card,Fintype.card_orderDual,Fintype.card_orderDual,Fintype.card_fin,right_card]
  rfl

theorem total_impossible {N m : ℕ} (h : N < m) : total N m = 0 := by
  classical
  have : IsEmpty (Draw (Fin N) (Fin m)) :=
    ⟨fun q => by have := Fintype.card_le_of_embedding q.val; simp only [Fintype.card_fin] at this; omega⟩
  exact Fintype.card_eq_zero

theorem convolution (m k : ℕ) :
    count m (k+1) = ∑ j ∈ range (m+1), count (m-j) j * count j k := by
  unfold count
  rw [sum_cut _ _ (by omega)]
  rw [Fin.sum_univ_eq_sum_range (fun c => total m (m+(k+1)-1-c) * total c (m-(m+(k+1)-1-c)))]
  rw [show m+(k+1)=k+(m+1) by omega,Finset.sum_range_add]
  have zero : ∑ x ∈ range k, total m (k+(m+1)-1-x) * total x (m-(k+(m+1)-1-x)) = 0 := by
    apply sum_eq_zero
    intro x hx
    rw [total_impossible (by have := mem_range.mp hx; omega),zero_mul]
  rw [zero,zero_add]
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  simp only [show k+(m+1)-1-(k+j)=m-j by omega,show m-(m-j)=j by omega,
    show m-j+j=m by omega,Nat.add_comm j k]

end
end Conjectures.DottedEmbedding


/-! # Hanna's signed triangle and Baril's dotted permutation pattern

The first column of A101897 is A101900. The recurrence is the one printed for
A101897. A permutation is indexed by rank, with p(a) the position of rank a.
A decreasing pair is allowed when it is contained in a 231 occurrence.
-/
namespace Conjectures.DottedEmbedding
open Finset
noncomputable section

def triangle : ℕ → ℕ → ℤ
  | 0,k => if k=0 then 1 else 0
  | n+1,0 => -∑ j : Fin (n+1), triangle (n+1) (j.val+1)
  | n+1,k+1 => if k ≤ n then ∑ j : Fin (n-k+1), triangle (n-k) j * triangle (j.val+k) k else 0
termination_by n k => 2*n + (if k=0 then 1 else 0)
decreasing_by all_goals simp_wf <;> split_ifs <;> omega

def Avoiding {n : ℕ} (p : Equiv.Perm (Fin n)) : Prop :=
  ∀ a b : Fin n, p a < p b → b < a →
    (∃ z : Fin n, b < z ∧ z < a ∧ p z < p a) ∨
    (∃ z : Fin n, a < z ∧ p a < p z ∧ p z < p b)

end
end Conjectures.DottedEmbedding


namespace Conjectures.DottedEmbedding
open Function Set
noncomputable section
open Classical
variable {X : Type*} [LinearOrder X] {m : ℕ}

def add (p : Fin m ↪ X) (c : X) (hc : c ∉ range p) : Fin (m+1) ↪ X where
  toFun := Fin.snoc p c
  inj' a b h := by
    induction a using Fin.lastCases <;> induction b using Fin.lastCases
    · rfl
    · rename_i j; simp only [Fin.snoc_last,Fin.snoc_castSucc] at h; exact False.elim (hc ⟨j,h.symm⟩)
    · rename_i i; simp only [Fin.snoc_last,Fin.snoc_castSucc] at h; exact False.elim (hc ⟨i,h⟩)
    · simp only [Fin.snoc_castSucc] at h; exact congrArg Fin.castSucc (p.injective h)

@[simp] theorem add_old (p : Fin m ↪ X) {c hc} (i : Fin m) :
    add p c hc i.castSucc=p i := by change Fin.snoc (α:=fun _ => X) p c i.castSucc = _; rw [Fin.snoc_castSucc]
@[simp] theorem add_top (p : Fin m ↪ X) {c hc} : add p c hc (Fin.last m)=c := by change Fin.snoc (α:=fun _ => X) p c (Fin.last m) = _; rw [Fin.snoc_last]

theorem gap_add (p : Fin m ↪ X) {c hc} (x : X) :
    x ∉ range (add p c hc) ↔ x ∉ range p ∧ x≠c := by
  constructor
  · intro h
    constructor
    · rintro ⟨i,rfl⟩; exact h ⟨_,add_old p i⟩
    · rintro rfl; exact h ⟨_,add_top p⟩
  · rintro ⟨h,hn⟩ ⟨i,rfl⟩
    induction i using Fin.lastCases with
    | last => exact hn (add_top p)
    | cast i => exact h ⟨i,(add_old p i).symm⟩

def Covered (p : Fin m ↪ X) (c : X) : Prop :=
  ∀ y : Fin m, c < p y → ∃ z : Fin m, p z < c ∧ y < z

theorem valid_add (p : Fin m ↪ X) {c} (h : Last p c) :
    Valid (add p c h.1) ↔ Valid p ∧ Covered p c := by
  constructor
  · intro v
    constructor
    · intro a b hx hy
      have w := v a.castSucc b.castSucc (by simpa only [add_old] using hx) (Fin.castSucc_lt_castSucc_iff.mpr hy)
      rcases w with ⟨x,hx,h₁,h₂⟩|⟨z,h₁,h₂,h₃⟩|⟨z,h₁,h₂,h₃⟩
      · exact Or.inl ⟨x,((gap_add p x).mp hx).1,by simpa using h₁,by simpa using h₂⟩
      · induction z using Fin.lastCases with
        | last => exact False.elim (by have := Fin.castSucc_lt_last a; omega)
        | cast z => exact Or.inr <| Or.inl ⟨z,by simpa using h₁,by simpa using h₂,by simpa using h₃⟩
      · induction z using Fin.lastCases with
        | last => exact Or.inl ⟨c,h.1,by simpa using h₂,by simpa using h₃⟩
        | cast z => exact Or.inr <| Or.inr ⟨z,by simpa using h₁,by simpa using h₂,by simpa using h₃⟩
    · intro y hy
      have w := v (Fin.last m) y.castSucc (by simpa only [add_top,add_old] using hy) (Fin.castSucc_lt_last y)
      rcases w with ⟨x,hx,h₁,h₂⟩|⟨z,h₁,h₂,h₃⟩|⟨z,h₁,_,_⟩
      · exact False.elim (((gap_add p x).mp hx).1 (h.2 _ (by simpa using h₁)))
      · induction z using Fin.lastCases with
        | last => exact False.elim (lt_irrefl _ h₂)
        | cast z => exact ⟨z,by simpa using h₃,by simpa using h₁⟩
      · exact False.elim ((not_lt_of_ge (Fin.le_last _)) h₁)
  · rintro ⟨v,cv⟩ a b
    induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last => intro hx; exact False.elim (lt_irrefl _ hx)
      | cast b =>
        intro hx _
        obtain ⟨z,hz,hr⟩ := cv b (by simpa using hx)
        exact Or.inr <| Or.inl ⟨z.castSucc,by simpa using hr,Fin.castSucc_lt_last _,by simpa using hz⟩
    | cast a =>
      induction b using Fin.lastCases with
      | last => intro _ hy; exact False.elim ((not_lt_of_ge (Fin.le_last _)) hy)
      | cast b =>
        intro hx hy
        rcases v a b (by simpa using hx) (by simpa using hy) with ⟨x,hx,h₁,h₂⟩|⟨z,h₁,h₂,h₃⟩|⟨z,h₁,h₂,h₃⟩
        · by_cases e : x=c
          · subst x
            exact Or.inr <| Or.inr ⟨Fin.last m,Fin.castSucc_lt_last _,by simpa using h₁,by simpa using h₂⟩
          · exact Or.inl ⟨x,(gap_add p x).mpr ⟨hx,e⟩,by simpa using h₁,by simpa using h₂⟩
        · exact Or.inr <| Or.inl ⟨z.castSucc,by simpa using h₁,by simpa using h₂,by simpa using h₃⟩
        · exact Or.inr <| Or.inr ⟨z.castSucc,by simpa using h₁,by simpa using h₂,by simpa using h₃⟩

def drop (q : Fin (m+1) ↪ X) : Fin m ↪ X := Fin.castSuccEmb.trans q

@[simp] theorem drop_pos (q : Fin (m+1) ↪ X) (i : Fin m) : drop q i=q i.castSucc := rfl

def Back (q : Fin (m+1) ↪ X) : Prop := ∀ x, q (Fin.last m) < x → x ∈ range q

def Front : {m : ℕ} → (Fin m ↪ X) → Prop
  | 0, _ => True
  | _+1, p => ¬Back p

theorem top_gap (q : Fin (m+1) ↪ X) : q (Fin.last m) ∉ range (drop q) := by
  rintro ⟨y,h⟩
  exact (Fin.castSucc_lt_last y).ne (q.injective h)

theorem add_drop (q : Fin (m+1) ↪ X) : add (drop q) _ (top_gap q) = q := by
  ext i
  induction i using Fin.lastCases <;> simp

theorem drop_add (p : Fin m ↪ X) {c hc} : drop (add p c hc) = p := by ext i; simp

theorem back_last (q : Fin (m+1) ↪ X) (b : Back q) : Last (drop q) (q (Fin.last m)) := by
  refine ⟨top_gap q,?_⟩
  intro x hx
  obtain ⟨i,rfl⟩ := b _ hx
  induction i using Fin.lastCases with
  | last => exact False.elim (lt_irrefl _ hx)
  | cast j => exact ⟨j,rfl⟩

theorem front_covered (p : Fin m ↪ X) {c} (h : Last p c) :
    Front p ↔ Covered p c := by
  cases m with
  | zero => exact ⟨fun _ y => Fin.elim0 y,fun _ => True.intro⟩
  | succ n =>
    change (¬∀ x, p (Fin.last n) < x → x ∈ range p) ↔ _
    constructor
    · intro hn
      push_neg at hn
      obtain ⟨x,hx,hg⟩ := hn
      have xc : x ≤ c := le_of_not_gt fun hc => hg (h.2 _ hc)
      have hc := hx.trans_le xc
      intro y hy
      refine ⟨Fin.last n,hc,lt_of_le_of_ne (Fin.le_last _) ?_⟩
      rintro rfl; exact hy.asymm hc
    · intro cov hall
      have hc : p (Fin.last n) < c := by
        rcases lt_trichotomy (p (Fin.last n)) c with t|e|t
        · exact t
        · exact False.elim (h.1 ⟨_,e⟩)
        · obtain ⟨z,_,hz⟩ := cov _ t
          exact False.elim ((not_lt_of_ge (Fin.le_last _)) hz)
      exact h.1 (hall c hc)

end
end Conjectures.DottedEmbedding


namespace Conjectures.DottedEmbedding
open Set Function Finset
noncomputable section
open Classical

abbrev F (N m : ℕ) := {p : Draw (Fin N) (Fin m) // Front p.val}
abbrev B (N m : ℕ) := {p : Draw (Fin N) (Fin (m+1)) // Back p.val}

def erase (N m : ℕ) (q : B N m) : F N m := by
  let e := q.val.val
  have h := back_last e q.property
  have ve : Valid e := q.val.property
  have v := (toggle_valid e h ve)
  exact ⟨⟨drop e,v.1⟩,(front_covered _ h).mpr v.2⟩
where
  toggle_valid (e : Fin (m+1) ↪ Fin N) (h : Last (drop e) (e (Fin.last m))) (he : Valid e) :
      Valid (drop e) ∧ Covered (drop e) (e (Fin.last m)) :=
    (valid_add (drop e) h).mp (by rw [add_drop]; exact he)

theorem erase_inj (N m : ℕ) : Injective (erase N m) := by
  rintro ⟨⟨e,ve⟩,be⟩ ⟨⟨f,vf⟩,bf⟩ eq
  have h : drop e=drop f := congrArg (fun p : F N m => p.val.val) eq
  have pos : e (Fin.last m)=f (Fin.last m) :=
    Last.unique (p:=drop f) (h ▸ back_last e be) (back_last f bf)
  apply Subtype.ext; apply Subtype.ext
  change e = f
  apply DFunLike.ext
  intro i
  induction i using Fin.lastCases with
  | last => exact pos
  | cast i => exact congrArg (fun p : Fin m ↪ Fin N => p i) h

theorem erase_surj (N m : ℕ) (h : m < N) : Surjective (erase N m) := by
  rintro ⟨⟨p,v⟩,f⟩
  obtain ⟨c,hc⟩ := exists_last p (by simpa using h)
  let q := add p c hc.1
  have vq : Valid q := (valid_add p hc).mpr ⟨v,(front_covered p hc).mp f⟩
  have bq : Back q := by
    intro x hx
    obtain ⟨i,rfl⟩ := hc.2 x (by simpa [q] using hx)
    exact ⟨_,add_old p i⟩
  refine ⟨⟨⟨q,vq⟩,bq⟩,?_⟩
  apply Subtype.ext; apply Subtype.ext
  change drop (add p c hc.1) = p
  exact drop_add p (hc:=hc.1)

def frontCount (N m : ℕ) := Fintype.card (F N m)

theorem successive (N m : ℕ) (hm : m < N) :
    total N (m+1) = frontCount N (m+1) + frontCount N m := by
  let halves : Draw (Fin N) (Fin (m+1)) ≃ B N m ⊕ F N (m+1) :=
    (Equiv.sumCompl (fun p : Draw (Fin N) (Fin (m+1)) => Back p.val)).symm
  have eq : Fintype.card (B N m) = frontCount N m :=
    Fintype.card_congr (Equiv.ofBijective (erase N m) ⟨erase_inj N m,erase_surj N m hm⟩)
  calc
    _ = Fintype.card (B N m ⊕ F N (m+1)) := Fintype.card_congr halves
    _ = Fintype.card (B N m) + Fintype.card (F N (m+1)) := by rw [Fintype.card_sum]
    _ = _ := by rw [eq,Nat.add_comm]; rfl

theorem front_start (N : ℕ) : total N 0=frontCount N 0 := by
  apply Fintype.card_congr
  exact { toFun := fun p => ⟨p,True.intro⟩,invFun:=Subtype.val,left_inv:=fun _=>rfl,right_inv:=fun _=>rfl }

theorem front_finish (n : ℕ) : frontCount (n+1) (n+1) = 0 := by
  have : IsEmpty (F (n+1) (n+1)) := ⟨fun p => p.property
    (fun x _ => Finite.surjective_of_injective p.val.val.injective x)⟩
  exact Fintype.card_eq_zero

theorem partial_alt (N t : ℕ) (ht : t ≤ N) :
    ∑ m ∈ range (t+1), (-1:ℤ)^m * total N m = (-1:ℤ)^t * frontCount N t := by
  induction t with
  | zero => simp [front_start]
  | succ t ih =>
    rw [sum_range_succ,ih (by omega),successive _ _ (by omega),Nat.cast_add,pow_succ]
    ring

theorem boundary (n : ℕ) :
    ∑ j ∈ range (n+2), (-1:ℤ)^(n+1-j) * count (n+1-j) j = 0 := by
  calc
    _ = ∑ j ∈ range (n+2), (-1:ℤ)^(n+1-j) * total (n+1) (n+1-j) := by
      apply sum_congr rfl
      intro j hj
      unfold count
      rw [Nat.sub_add_cancel (by have := mem_range.mp hj; omega)]
    _ = ∑ j ∈ range (n+2), (-1:ℤ)^j * total (n+1) j := by
      exact sum_range_reflect (fun j => (-1:ℤ)^j * total (n+1) j) (n+2)
    _ = 0 := by rw [partial_alt _ _ le_rfl,front_finish]; simp

end
end Conjectures.DottedEmbedding


/-! # A uniqueness argument for Hanna's signed matrix

Array indices are expressed as (row minus column, column). The convolution is
the coefficient recurrence in A101897. Its zeroth column is A101900.
-/
namespace Conjectures.DottedPermutation
open Finset

structure HannaRules (T : ℕ → ℕ → ℤ) : Prop where
  initial : T 0 0 = 1
  row : ∀ n, ∑ j ∈ range (n+2), T (n+1-j) j = 0
  column : ∀ m k, T m (k+1) =
    ∑ j ∈ range (m+1), T (m-j) j * T j k

theorem hanna_unique {T U : ℕ → ℕ → ℤ} (hT : HannaRules T) (hU : HannaRules U) :
    ∀ n k, T n k = U n k := by
  have rows : ∀ t, ∀ m k, m+k=t → T m k=U m k := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      have positive : ∀ m k, m+(k+1)=t → T m (k+1)=U m (k+1) := by
        intro m k ht
        rw [hT.column,hU.column]
        apply sum_congr rfl
        intro j hj
        have hj' := mem_range.mp hj
        rw [ih m (by omega) (m-j) j (by omega), ih (j+k) (by omega) j k rfl]
      intro m k ht
      cases k with
      | succ k => exact positive m k ht
      | zero =>
        cases m with
        | zero => exact hT.initial.trans hU.initial.symm
        | succ n =>
          have a := hT.row n
          have b := hU.row n
          rw [Finset.sum_range_succ' _ (n+1)] at a b
          simp only [Nat.sub_zero] at a b
          have tails : ∑ j ∈ range (n+1), T (n+1-(j+1)) (j+1) =
            ∑ j ∈ range (n+1), U (n+1-(j+1)) (j+1) := by
            apply sum_congr rfl
            intro j hj
            exact positive _ _ (by have := mem_range.mp hj; omega)
          rw [tails] at a
          linarith
  exact fun n k => rows _ n k rfl

theorem hanna_from_counts (P T : ℕ → ℕ → ℤ) (hT : HannaRules T)
    (one : P 0 0 = 1)
    (boundary : ∀ n, ∑ j ∈ range (n+2), (-1:ℤ)^(n+1-j)*P (n+1-j) j=0)
    (separate : ∀ m k, P m (k+1) = ∑ j ∈ range (m+1), P (m-j) j * P j k) :
    ∀ m k, T m k = (-1:ℤ)^m * P m k := by
  apply hanna_unique hT (U := fun m k => (-1:ℤ)^m * P m k)
  refine ⟨by simp [one],boundary,?_⟩
  intro m k
  rw [separate m k,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have split : m-j+j=m := Nat.sub_add_cancel (by simpa using (mem_range.mp hj))
  calc
    _ = ((-1:ℤ)^(m-j)*(-1:ℤ)^j)*(P (m-j) j * P j k) := by rw [←pow_add,split]
    _ = _ := by ring

end Conjectures.DottedPermutation


namespace Conjectures.DottedEmbedding
open Finset
noncomputable section
open Classical

theorem actualTriangle : Conjectures.DottedPermutation.HannaRules (fun m k => triangle (m+k) k) := by
  constructor
  · simp [triangle]
  · intro n
    calc
      _ = ∑ j ∈ range (n+2), triangle (n+1) j := by
        apply sum_congr rfl
        intro j hj
        congr 1
        have := mem_range.mp hj
        omega
      _ = 0 := by
        rw [sum_range_succ' _ (n+1),triangle]
        rw [Fin.sum_univ_eq_sum_range (fun j => triangle (n+1) (j+1))]
        ring
  · intro m k
    change triangle ((m+k)+1) (k+1) = _
    rw [triangle,if_pos (by omega),show m+k-k=m by omega]
    rw [Fin.sum_univ_eq_sum_range (fun j => triangle m j * triangle (j+k) k)]
    apply sum_congr rfl
    intro j hj
    rw [Nat.sub_add_cancel (by have := mem_range.mp hj; omega)]

theorem perm_valid {n : ℕ} (p : Equiv.Perm (Fin n)) : Valid p.toEmbedding ↔ Avoiding p := by
  constructor
  · intro h a b hx hy
    rcases h a b hx hy with ⟨x,hg,_,_⟩|w|w
    · exact False.elim (hg (p.surjective x))
    · exact Or.inl w
    · exact Or.inr w
  · intro h a b hx hy
    exact Or.inr (h a b hx hy)

theorem original_count (n : ℕ) : count n 0 = Nat.card {p : Equiv.Perm (Fin n) // Avoiding p} := by
  rw [Nat.card_eq_fintype_card]
  apply Fintype.card_congr
  let e (p : Fin n ↪ Fin n) := Equiv.ofBijective p ⟨p.injective,Finite.surjective_of_injective p.injective⟩
  have back (p : Fin n ↪ Fin n) : (e p).toEmbedding=p := by ext i; rfl
  exact {
    toFun := fun p => ⟨e p.val,(perm_valid _).mp (by simpa only [back] using p.property)⟩
    invFun := fun p => ⟨p.val.toEmbedding,(perm_valid _).mpr p.property⟩
    left_inv := fun p => by apply Subtype.ext; exact back _
    right_inv := fun p => by apply Subtype.ext; ext; rfl }

theorem start_count : count 0 0 = 1 := by
  classical
  let p : Fin 0 ↪ Fin 0 := Function.Embedding.refl _
  have vp : Valid p := fun a => Fin.elim0 a
  unfold count total
  rw [Fintype.card_eq_one_iff]
  refine ⟨⟨p,vp⟩,?_⟩
  intro q
  apply Subtype.ext
  apply DFunLike.ext
  intro a
  exact Fin.elim0 a

theorem hanna_dotted (n : ℕ) :
    (triangle n 0).natAbs = Nat.card {p : Equiv.Perm (Fin n) // Avoiding p} := by
  have h := Conjectures.DottedPermutation.hanna_from_counts
    (P:=fun m k => (count m k:ℤ)) (T:=fun m k => triangle (m+k) k) actualTriangle
    (by exact_mod_cast start_count) boundary
    (by intro m k; exact_mod_cast convolution m k) n 0
  change triangle n 0 = _ at h
  rw [h,Int.natAbs_mul,Int.natAbs_pow]
  simpa using original_count n

end
end Conjectures.DottedEmbedding

namespace DottedLists
open OMA.S_oeis_a101900 Conjectures.DottedEmbedding
private def value (l : List ℕ) (i : ℕ) := l[i]?.getD 0
private def indexed (w : List ℕ) : Prop :=
  ∀ i j, i < j → j < w.length → value w j < value w i →
    (∃ k, k < i ∧ value w j < value w k ∧ value w k < value w i) ∨
    ∃ k, i < k ∧ k < j ∧ value w i < value w k

private theorem val_get (w : List ℕ) (i : ℕ) (hi : i < w.length) : value w i = w[i] := by
  simp [value, List.getElem?_eq_getElem hi]

private theorem in_before (l t : List ℕ) (P : ℕ → Prop) :
    (∃ k, k<l.length ∧ P (value (l++t) k)) ↔ ∃ z∈l,P z := by
  constructor
  · rintro ⟨k,hk,q⟩
    refine ⟨l[k], List.getElem_mem .., ?_⟩
    simpa only [value,List.getElem?_append_left hk,List.getElem?_eq_getElem hk,Option.getD_some] using q
  · rintro ⟨z,hz,q⟩
    obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp hz
    exact ⟨k,hk,by simpa [value,List.getElem?_append_left hk,List.getElem?_eq_getElem hk] using q⟩

private theorem in_middle (l : List ℕ) (x : ℕ) (m t : List ℕ) (P : ℕ → Prop) :
    (∃ k, l.length < k ∧ k < (l++x::m).length ∧ P (value ((l++x::m)++t) k)) ↔
    ∃ z∈m,P z := by
  have at_k (k : ℕ) (lo : l.length < k) (hi : k < (l++x::m).length) :
      value ((l++x::m)++t) k = value m (k-l.length-1) := by
    obtain ⟨j,eq⟩ : ∃ j, k-l.length=j+1 := ⟨k-l.length-1,by omega⟩
    have hj : j < m.length := by simp at hi; omega
    simp [value,List.getElem?_append_left hi,List.getElem?_append_right lo.le,eq,List.getElem?_append_left hj]
  constructor
  · rintro ⟨k,lo,hi,q⟩
    rw [at_k k lo hi] at q
    have hk : k-l.length-1 < m.length := by simp at hi; omega
    exact ⟨_,by rw [val_get m _ hk]; exact List.getElem_mem ..,q⟩
  · rintro ⟨z,hz,q⟩
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hz
    let k := l.length+1+j
    have lo : l.length<k := by dsimp [k];omega
    have hi : k<(l++x::m).length := by simp [k];omega
    refine ⟨k,lo,hi,?_⟩
    rwa [at_k k lo hi,show k-l.length-1=j by dsimp [k]; omega,val_get m j hj]

private theorem endpoints (l : List ℕ) (x : ℕ) (m : List ℕ) (y : ℕ) (t : List ℕ) :
    value ((l++x::m)++y::t) l.length=x ∧
    value ((l++x::m)++y::t) (l++x::m).length=y := by
  constructor
  · rw [List.append_assoc]
    simp [value,List.getElem?_append_right (le_refl l.length)]
  · simp [value,List.getElem?_append_right (le_refl (l++x::m).length)]

private theorem cut (w : List ℕ) (i : ℕ) (hi : i<w.length) :
    ∃ l x t, w=l++x::t ∧ l.length=i := by
  refine ⟨w.take i,w[i],w.drop (i+1),?_,by simp [hi.le]⟩
  rw [←List.drop_eq_getElem_cons hi, List.take_append_drop]

private theorem compare_cuts (l : List ℕ) (x : ℕ) (m : List ℕ) (y : ℕ) (t : List ℕ) :
    ((∃ k, k<l.length ∧ y<value ((l++x::m)++y::t) k ∧ value ((l++x::m)++y::t) k<x) ∨
      (∃ k, l.length<k ∧ k<(l++x::m).length ∧ x<value ((l++x::m)++y::t) k)) ↔
    ((∃ z∈l,y<z ∧ z<x) ∨ ∃ z∈m,x<z) := by
  apply or_congr
  · rw [List.append_assoc]; exact in_before l ((x::m)++y::t) (fun z => y<z ∧ z<x)
  · exact in_middle _ _ _ _ _

private theorem indexed_iff (w : List ℕ) : indexed w ↔ avoids w := by
  constructor
  · intro h pre y t hw l x m hp inv
    subst pre; subst w
    obtain ⟨a,b⟩ := endpoints l x m y t
    have q:=h l.length (l++x::m).length (by simp <;> omega) (by simp <;> omega) (by rw [a,b]; exact inv)
    rw [a,b] at q
    exact (compare_cuts ..).mp q
  · intro h i j ij jw inv
    obtain ⟨pre,y,t,hw,hj⟩:=cut w j jw
    obtain ⟨l,x,m,hp,hi⟩:=cut pre i (by omega)
    subst w; subst pre; subst i; subst j
    obtain ⟨a,b⟩:=endpoints l x m y t
    rw [a,b] at inv ⊢
    exact (compare_cuts ..).mpr (h _ _ _ rfl _ _ _ rfl inv)

private def word {n : ℕ} (p : Equiv.Perm (Fin n)) : List ℕ := List.ofFn fun i => (p.symm i).val
private theorem position {n : ℕ} (p : Equiv.Perm (Fin n)) (i : Fin n) :
    value (word p) i = (p.symm i).val := by
  rw [val_get _ _ (by simpa [word] using i.isLt)]
  simp [word]

private theorem preserved {n : ℕ} (p : Equiv.Perm (Fin n)) : avoids (word p) ↔ Avoiding p := by
  rw [←indexed_iff]
  constructor
  · intro h a b ab ba
    have ne : (p b).val<(word p).length := by simpa [word] using (p b).isLt
    have inv : value (word p) (p b).val < value (word p) (p a).val := by
      simpa only [position,Equiv.symm_apply_apply,Fin.lt_def] using ba
    rcases h _ _ ab ne inv with ⟨k,hk,hb,ha⟩|⟨k,ha,hb,hz⟩
    · let z : Fin n := ⟨k,lt_trans hk (p a).isLt⟩
      have kv : value (word p) k=(p.symm z).val := position p z
      simp only [kv,position,Equiv.symm_apply_apply] at hb ha
      exact Or.inl ⟨p.symm z,by simpa only [Fin.lt_def] using hb,
        by simpa only [Fin.lt_def] using ha,by simpa [Fin.lt_def,z] using hk⟩
    · let z : Fin n := ⟨k,lt_trans hb (p b).isLt⟩
      have kv : value (word p) k=(p.symm z).val := position p z
      simp only [kv,position,Equiv.symm_apply_apply] at hz
      exact Or.inr ⟨p.symm z,by simpa only [Fin.lt_def] using hz,
        by simpa [Fin.lt_def,z] using ha,by simpa [Fin.lt_def,z] using hb⟩
  · intro h i j ij jw inv
    let y : Fin n := ⟨j,by simpa [word] using jw⟩
    let x : Fin n := ⟨i,lt_trans ij y.isLt⟩
    have hx := position p x
    have hy := position p y
    change value (word p) i = _ at hx
    change value (word p) j = _ at hy
    rw [hx,hy] at inv ⊢
    rcases h (p.symm x) (p.symm y) (by simpa [Fin.lt_def,x,y] using ij) inv with
      ⟨z,byz,bzx,before⟩|⟨z,axz,after,before⟩
    · exact Or.inl ⟨(p z).val,by simpa [Fin.lt_def,x] using before,by rw [position,Equiv.symm_apply_apply];exact byz,by rw [position,Equiv.symm_apply_apply];exact bzx⟩
    · exact Or.inr ⟨(p z).val,by simpa [Fin.lt_def,x] using after,by simpa [Fin.lt_def,y] using before,by rw [position,Equiv.symm_apply_apply];exact axz⟩

private abbrev Words (n : ℕ) := {l : List ℕ // l ∈ (List.range n).permutations}
private theorem word_valid {n : ℕ} (p : Equiv.Perm (Fin n)) : word p ∈ (List.range n).permutations := by
  apply List.mem_permutations.mpr
  apply (List.perm_ext_iff_of_nodup (List.nodup_ofFn_ofInjective (Fin.val_injective.comp p.symm.injective)) List.nodup_range).mpr
  intro z
  simp only [word,List.mem_ofFn,List.mem_range]
  constructor
  · rintro ⟨i,rfl⟩; exact (p.symm i).isLt
  · intro hz; exact ⟨p ⟨z,hz⟩,by simp⟩

private noncomputable def wordEquiv (n : ℕ) : Equiv.Perm (Fin n) ≃ Words n := by
  classical
  apply Equiv.ofBijective (fun p => (⟨word p,word_valid p⟩ : Words n))
  constructor
  · intro p q eq
    have v := congrArg Subtype.val eq
    have f := List.ofFn_injective v
    have sy : p.symm = q.symm := by ext i; exact congrFun f i
    simpa using congrArg (fun e : Equiv.Perm (Fin n) => e.symm) sy
  · rintro ⟨l,hl⟩
    have perm := List.mem_permutations.mp hl
    have len : l.length=n := by simpa using perm.length_eq
    have nodup := perm.nodup_iff.mpr List.nodup_range
    let f : Fin n → Fin n := fun i => ⟨l[i.val]'(by rw [len];exact i.isLt),
      List.mem_range.mp (perm.mem_iff.mp (List.getElem_mem ..))⟩
    have inject : Function.Injective f := by
      intro i j e
      apply Fin.ext
      apply nodup.getElem_inj_iff.mp
      exact congrArg Fin.val e
    let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inject)
    refine ⟨e.symm,Subtype.ext ?_⟩
    apply List.ext_getElem (by simp [word,len])
    intro k hk hkl
    simp [word,e,f]

private theorem count_eq (n : ℕ) : avoiders n = Nat.card {p : Equiv.Perm (Fin n) // Avoiding p} := by
  classical
  let all := (List.range n).permutations
  let selected := all.filter (fun l => decide (avoids l))
  have nodup : selected.Nodup := (List.nodup_permutations _ List.nodup_range).filter _
  let e : {p : Equiv.Perm (Fin n) // Avoiding p} ≃ {w : Words n // avoids w.val} :=
    (wordEquiv n).subtypeEquiv (fun p => (preserved p).symm)
  let f : {w : Words n // avoids w.val} ≃ ↥selected.toFinset := {
    toFun := fun w => ⟨w.val.val,by simpa [selected,all] using And.intro w.val.property w.property⟩
    invFun := fun w => ⟨⟨w.val, (show w.val∈all ∧ avoids w.val by simpa [selected] using w.property).1⟩,
      (show w.val∈all ∧ avoids w.val by simpa [selected] using w.property).2⟩
    left_inv := by intro w; rfl
    right_inv := by intro w; rfl }
  change selected.length=_
  rw [←List.toFinset_card_of_nodup nodup,Nat.card_congr (e.trans f),Nat.card_eq_fintype_card,Fintype.card_coe]

private theorem triangles (n : ℕ) : ∀ k, hanna n k=triangle n k := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => intro k; rw [hanna,triangle];simp
    | succ n =>
      have pos (k : ℕ) : hanna (n+1) (k+1)=triangle (n+1) (k+1) := by
        rw [hanna,triangle]
        simp only [Nat.succ_ne_zero, dite_false, ite_false, Nat.succ_le_succ_iff,Nat.succ_sub_succ_eq_sub,Nat.add_sub_cancel]
        split_ifs with h
        · simp only [Nat.sub_zero]
          rw [Fin.sum_univ_eq_sum_range (fun j => hanna (n-k) j * hanna (j+k) k),
              Fin.sum_univ_eq_sum_range (fun j => triangle (n-k) j * triangle (j+k) k)]
          simp only [Nat.succ_sub_succ_eq_sub, Nat.add_sub_add_right]
          apply Finset.sum_congr rfl
          intro j hj
          have hj' := Finset.mem_range.mp hj
          rw [ih (n-k) (by omega), ih (j+k) (by omega)]
        · rfl
      intro k
      cases k with
      | succ k => exact pos k
      | zero =>
        rw [hanna,triangle]
        simp only [Nat.succ_ne_zero, dite_false, dite_true]
        congr 1
        apply Finset.sum_congr rfl; intro j _;exact pos j.val

end DottedLists

theorem OMA.solution : type_of% @OMA.S_oeis_a101900.main := by
  intro n
  rw [DottedLists.triangles, DottedLists.count_eq, Conjectures.DottedEmbedding.hanna_dotted]
