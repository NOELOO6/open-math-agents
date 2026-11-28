import OMAStatements.S_oeis_a001752
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Spezia’s coefficient is the sum of all principal minors of order two.
A pair of indices at distance d contributes floor(d²/4). -/

namespace SpeziaCoefficient
open Finset Matrix OMA.S_oeis_a001752

private def weight (d : ℕ) := d^2 / 2 / 2

private theorem weight_eq (d : ℕ) :
    (weight d : ℤ) = -(((d:ℤ)+1)/2)*((1-(d:ℤ))/2) := by
  rcases Nat.even_or_odd d with ⟨j,rfl⟩ | ⟨j,rfl⟩
  · have hq : (j+j)^2 = 4*(j*j) := by ring
    have hw : weight (j+j) = j*j := by unfold weight; rw [hq]; omega
    rw [hw]
    push_cast
    have h₁ : ((j:ℤ)+j+1)/2=j := by omega
    have h₂ : (1-((j:ℤ)+j))/2= -j := by omega
    rw [h₁,h₂]
    ring
  · have hq : (2*j+1)^2 = 4*(j*(j+1))+1 := by ring
    have hw : weight (2*j+1) = j*(j+1) := by unfold weight; rw [hq]; omega
    rw [hw]
    push_cast
    have h₁ : (2*(j:ℤ)+1+1)/2=j+1 := by omega
    have h₂ : (1-(2*(j:ℤ)+1))/2= -j := by omega
    rw [h₁,h₂]
    ring

private def minor {n : ℕ} (s : Finset (Fin n)) : ℤ :=
  ((speziaMatrix n).submatrix (Subtype.val : s → Fin n) Subtype.val).det

private theorem minor_pair {n : ℕ} {i j : Fin n} (hij : i < j) :
    minor {i,j} = (weight (j.val-i.val) : ℤ) := by
  classical
  let f : Fin 2 → ({i,j} : Finset (Fin n)) :=
    ![⟨i,by simp⟩,⟨j,by simp⟩]
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      fin_cases x <;> fin_cases y <;> simp [f,Ne.symm hij.ne,hij.ne] at *
    · rintro ⟨x,hx⟩
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
  let e := Equiv.ofBijective f hf
  rw [minor, ← Matrix.det_submatrix_equiv_self e, Matrix.det_fin_two]
  change speziaMatrix n i i * speziaMatrix n j j -
    speziaMatrix n i j * speziaMatrix n j i = _
  rw [weight_eq, Nat.cast_sub (Fin.le_iff_val_le_val.mp hij.le)]
  simp only [speziaMatrix,sub_self,zero_add]
  have hz : (1:ℤ)/2 = 0 := by decide
  rw [hz,zero_mul,zero_sub]
  have h : (i.val:ℤ)-j.val+1 = 1-((j.val:ℤ)-i.val) := by ring
  rw [h]; ring

/-- First choose the distance, then the left index. Distances run from 1 to n−1. -/
private def indices (n : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (range n).sigma (fun k => range (n-(k+1)))

private theorem bounds {n : ℕ} {p : Σ _ : ℕ, ℕ} (hp : p ∈ indices n) :
    p.2+p.1+1 < n := by
  have h := mem_range.mp (mem_sigma.mp hp).2
  omega

private def left {n : ℕ} {p : Σ _ : ℕ, ℕ} (hp : p ∈ indices n) : Fin n :=
  ⟨p.2,by have := bounds hp; omega⟩

private def right {n : ℕ} {p : Σ _ : ℕ, ℕ} (hp : p ∈ indices n) : Fin n :=
  ⟨p.2+p.1+1,bounds hp⟩

private theorem ordered {n : ℕ} {p : Σ _ : ℕ, ℕ} (hp : p ∈ indices n) : left hp < right hp := by
  change p.2 < p.2+p.1+1
  omega

private theorem sum_minors (n : ℕ) :
    ∑ s ∈ (univ : Finset (Fin n)).powersetCard 2, minor s =
    ∑ k ∈ range n, (n-(k+1) : ℕ)*(weight (k+1) : ℤ) := by
  classical
  have hsum : ∑ p ∈ indices n, (weight (p.1+1) : ℤ) =
      ∑ s ∈ (univ : Finset (Fin n)).powersetCard 2, minor s := by
    apply sum_bij (fun p hp => {left hp,right hp})
    · intro p hp
      simp [mem_powersetCard,(ordered hp).ne]
    · intro p hp q hq he
      have hl : left hp = left hq ∨ left hp = right hq := by
        have h : left hp ∈ ({left hq,right hq} : Finset (Fin n)) := he ▸ by simp
        simpa using h
      have hr : right hp = left hq ∨ right hp = right hq := by
        have h : right hp ∈ ({left hq,right hq} : Finset (Fin n)) := he ▸ by simp
        simpa using h
      have h₁ := ordered hp
      have h₂ := ordered hq
      have hL : left hp = left hq := by rcases hl with h|h; exact h; rcases hr with g|g <;> order
      have hR : right hp = right hq := by rcases hr with h|h; exfalso; order; exact h
      have el := congrArg Fin.val hL
      have er := congrArg Fin.val hR
      simp only [left,right] at el er
      obtain ⟨a,b⟩ := p
      obtain ⟨c,d⟩ := q
      change b=d at el
      change b+a+1=d+c+1 at er
      have ef : a=c := by omega
      subst c; subst d; rfl
    · intro b hb₀
      obtain ⟨i,j,hne,hb⟩ := card_eq_two.mp (mem_powersetCard.mp hb₀).2
      wlog hij : i < j generalizing i j b
      · apply this b hb₀ j i hne.symm (by rw [hb,pair_comm]) (lt_of_le_of_ne (le_of_not_gt hij) hne.symm)
      let k := j.val-i.val-1
      have hk : k < n := by dsimp [k]; omega
      have hp : (⟨k,i.val⟩ : Σ _ : ℕ, ℕ) ∈ indices n := by
        simp only [indices,mem_sigma,mem_range]
        constructor <;> dsimp [k] <;> omega
      refine ⟨⟨k,i.val⟩,hp,?_⟩
      have hr : right hp = j := Fin.ext (by dsimp [right,k]; omega)
      rw [hr,hb]; rfl
    · intro p hp
      rw [minor_pair (ordered hp)]
      congr 2
      dsimp [left,right]; omega
  rw [← hsum,indices,sum_sigma]
  simp [nsmul_eq_mul]

theorem coefficient (n : ℕ) (hn : 2<n) :
    |(speziaMatrix n).charpoly.coeff (n-2)| = (a (n-3) : ℤ) := by
  have hm := Matrix.charpoly_coeff_eq_sum_minors (speziaMatrix n) 2 (by simpa using hn.le)
  simp only [Fintype.card_fin, neg_one_sq,one_mul] at hm
  change _ = ∑ s ∈ (univ : Finset (Fin n)).powersetCard 2, minor s at hm
  have hpos : 0 ≤ ∑ k ∈ range n, (n-(k+1) : ℕ)*(weight (k+1) : ℤ) :=
    sum_nonneg fun k _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rw [hm,sum_minors,abs_of_nonneg hpos]
  simp only [a,show n-3+4=n+1 by omega,show n-3+3=n by omega,
    Nat.cast_sum,Nat.cast_mul,weight]
  rw [sum_range_succ']
  simp

end SpeziaCoefficient

theorem OMA.solution : type_of% @OMA.S_oeis_a001752.main := SpeziaCoefficient.coefficient
