import OMAStatements.S_oeis_a072893
import Mathlib

/-! Exact membership and asymptotic growth for Cloitre’s first conjecture.
Author: NOELOO6. License: Apache-2.0. Registered statement: @koolkao. -/

namespace OMA.S_oeis_a072893
open Function
def Good (z : ℤ) := z%7=3 ∨ z%7=5 ∨ z%7=6
def energy (a b : ℤ) := 3*a*a-2*a*b+5*b*b
def Reaches (a b : ℤ) := ∃ n : ℕ, step^[n] (a,b) = (1,1)
def Primitive (a b : ℤ) := ∀ d : ℤ, d ∣ a → d ∣ b → d ∣ 1

theorem energy_nonneg (a b : ℤ) : 0 ≤ energy a b := by
  unfold energy
  nlinarith [sq_nonneg (a-b),sq_nonneg a,sq_nonneg b]

theorem shift {a b c d : ℤ} {k : ℕ} (s : step^[k] (a,b)=(c,d)) :
    Reaches a b ↔ Reaches c d := by
  have fixed : step (1,1)=(1,1) := by decide
  constructor
  · rintro ⟨n,h⟩
    refine ⟨n,?_⟩
    rw [←s,←iterate_add_apply,Nat.add_comm,iterate_add_apply,h,iterate_fixed fixed]
  · rintro ⟨n,h⟩
    exact ⟨n+k,by rw [iterate_add_apply,s,h]⟩

theorem double_good (z : ℤ) : Good (2*z) ↔ Good z := by
  unfold Good
  have h := Int.emod_nonneg z (by decide : (7:ℤ)≠0)
  have t := Int.emod_lt_of_pos z (by decide : (0:ℤ)<7)
  rw [Int.mul_emod]
  omega

theorem congr_good {a b d : ℤ} (eq : 2*a=b+7*d) : Good a ↔ Good b := by
  rw [←double_good a,eq]
  unfold Good
  simp [Int.add_emod,Int.mul_emod]

theorem not_reaches_cycle {a b : ℤ} (cy : step^[6] (a,b)=(a,b)) (ne : (a,b)≠(1,1)) :
    ¬ Reaches a b := by
  rintro ⟨n,h⟩
  have fix : step (1,1)=(1,1) := by decide
  have long : step^[6*n] (a,b)=(a,b) := by rw [iterate_mul]; exact iterate_fixed cy n
  have endpt : step^[6*n] (a,b)=(1,1) := by
    rw [show 6*n=5*n+n by omega,iterate_add_apply,h,iterate_fixed fix]
  exact ne (long.symm.trans endpt)

theorem unit_sign {a : ℤ} (h : a ∣ 1) : a=1 ∨ a= -1 := by
  obtain ⟨b,e⟩ := h
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp e.symm with t|t
  · exact Or.inl t.1
  · exact Or.inr t.1

theorem basin_odd (a b : ℤ) (ha : a%2=1) (hb : b%2=1) (hp : Primitive a b) :
    Reaches a b ↔ Good (a+2*b) := by
  by_cases eq : a=b
  · subst b
    have t := hp a dvd_rfl dvd_rfl
    have pm := unit_sign t
    rcases pm with rfl|rfl
    · exact ⟨fun _ => by norm_num [Good],fun _ => ⟨0,rfl⟩⟩
    · have fix : step (-1,-1)=(-1,-1) := by decide
      constructor
      · rintro ⟨n,h⟩; rw [iterate_fixed fix] at h; norm_num at h
      · intro bad; norm_num [Good] at bad
  by_cases cycle : b=3*a
  · subst b
    have t := hp a dvd_rfl (Int.dvd_mul_left 3 a)
    rcases unit_sign t with h|h <;> subst a
    all_goals
      constructor
      · exact fun reaches => False.elim (not_reaches_cycle (by decide) (by decide) reaches)
      · intro bad; norm_num [Good] at bad
  let t := (a+b)/2
  have ht : 2*t=a+b := by dsimp [t]; omega
  have firstStep : step (a,b)=(b,t) := by simp [step,t,show (a-b)%2=0 by omega]
  by_cases odd : t%2=1
  · have pr : Primitive b t := by
      intro d db dt
      exact hp d (by rw [show a=2*t-b by omega]; exact dvd_sub (dvd_mul_of_dvd_right dt 2) db) db
    have hE : (energy b t).toNat < (energy a b).toNat := by
      have hd : 4*(energy a b-energy b t)=7*(a-b)^2 := by rw [show a=2*t-b by omega]; unfold energy; ring
      have hpos : 0 < (a-b)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr eq)
      have := energy_nonneg b t
      omega
    rw [shift (k:=1) firstStep,basin_odd b t hb odd pr,show b+2*t=a+2*b by omega]
  · let u := t-b
    have e : t%2=0 := by omega
    have hu : u%2=1 := by dsimp [u]; omega
    have st : step^[3] (a,b)=(u,-b) := by
      change step (step (step (a,b)))=_
      rw [firstStep]
      simp [step,u,show (b-t)%2≠0 by omega,show (t-(t-b))%2≠0 by omega] <;> omega
    have au : a=2*u+b := by dsimp [u]; omega
    have pr : Primitive u (-b) := by
      intro d du dv
      have db : d ∣ b := dvd_neg.mp dv
      exact hp d (by rw [au];exact dvd_add (dvd_mul_of_dvd_right du 2) db) db
    have hE : (energy u (-b)).toNat < (energy a b).toNat := by
      have hd : 4*(energy a b-energy u (-b))=(3*a-b)^2 := by rw [au]; unfold energy; ring
      have hpos : 0 < (3*a-b)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm cycle))
      have := energy_nonneg u (-b)
      omega
    rw [shift st,basin_odd u (-b) hu (by omega) pr]
    exact congr_good (d:= -b) (by omega)
termination_by (energy a b).toNat
decreasing_by all_goals assumption

end OMA.S_oeis_a072893

namespace OMA.S_oeis_a072893
open Function Filter Topology

theorem inSeq_reaches (x : ℤ) : InSeq x ↔ 1≤x ∧ Reaches 1 x := by
  constructor
  · rintro ⟨hx,ev⟩
    obtain ⟨k,hk⟩ := eventually_atTop.mp ev
    refine ⟨hx,k,?_⟩
    have f := hk (k+1) (by omega)
    have s := hk (k+2) (by omega)
    simp only [c,Nat.add_sub_cancel] at f
    change (step^[(k+2)-1] (1,x)).1=1 at s
    rw [show k+2-1=k+1 by omega,iterate_succ_apply'] at s
    have helper (p : ℤ×ℤ) : (step p).1=p.2 := by unfold step; split <;> rfl
    rw [helper] at s
    exact Prod.ext f s
  · rintro ⟨hx,k,hk⟩
    refine ⟨hx,eventually_atTop.mpr ⟨k+1,?_⟩⟩
    intro n hn
    unfold c
    rw [show n-1=(n-1-k)+k by omega,iterate_add_apply,hk,
      iterate_fixed (show step (1,1)=(1,1) by decide)]
    
theorem residue_basin (x : ℤ) : Reaches 1 x ↔ Good (1+2*x) := by
  by_cases odd : x%2=1
  · exact basin_odd 1 x (by decide) odd (fun _ h _ => h)
  · have hx : x%2=0 := by omega
    have st : step^[2] (1,x)=(x-1,-1) := by
      change step (step (1,x))=_
      simp [step,show (1-x)%2≠0 by omega,show (x-(x-1))%2≠0 by omega]
    have pr : Primitive (x-1) (-1) := fun d _ hd => dvd_neg.mp hd
    rw [shift st,basin_odd (x-1) (-1) (by omega) (by decide) pr]
    exact congr_good (d:= -1) (by omega)

def residue (n : ℕ) : Prop := n%7=1 ∨ n%7=2 ∨ n%7=6

theorem seeds (n : ℕ) : InSeq (n : ℤ) ↔ residue n := by
  rw [inSeq_reaches,residue_basin]
  unfold Good residue
  omega

instance : DecidablePred residue := fun n => by unfold residue; infer_instance

theorem count_shift (q k : ℕ) : Nat.count residue (7*q+k)=Nat.count residue (7*q)+Nat.count residue k := by
  rw [Nat.count_add]
  congr 2
  funext i
  unfold residue
  simp [Nat.add_mod]

theorem count_blocks (q : ℕ) : Nat.count residue (7*q)=3*q := by
  induction q with
  | zero => decide
  | succ q ih =>
    rw [Nat.mul_succ,count_shift,ih,show Nat.count residue 7=3 by decide]
    omega

def term (k : ℕ) := 7*(k/3) + (if k%3=0 then 1 else if k%3=1 then 2 else 6)

theorem index_term (k : ℕ) : Nat.count residue (term k)=k := by
  unfold term
  split
  · rw [count_shift,count_blocks,show Nat.count residue 1=0 by decide]; omega
  · split
    · rw [count_shift,count_blocks,show Nat.count residue 2=1 by decide]; omega
    · rw [count_shift,count_blocks,show Nat.count residue 6=2 by decide]; omega

theorem exact_term (k : ℕ) : a (k+1)=term k := by
  have e : (fun m : ℕ => InSeq (m:ℤ))=residue := funext fun n => propext (seeds n)
  have r : residue (term k) := by unfold residue term; split_ifs <;> omega
  unfold a
  rw [e,Nat.add_sub_cancel]
  exact (congrArg (Nat.nth residue) (index_term k).symm).trans (Nat.nth_count r)

theorem limit : Tendsto (fun n : ℕ => (a n : ℝ)/n) atTop (𝓝 (7/3:ℝ)) := by
  have lo : Tendsto (fun n : ℕ => (7/3:ℝ)-3/n) atTop (𝓝 (7/3:ℝ)) := by
    simpa using (tendsto_const_nhds (x:=(7/3:ℝ))).sub (tendsto_const_div_atTop_nhds_zero_nat (3:ℝ))
  have hi : Tendsto (fun n : ℕ => (7/3:ℝ)+3/n) atTop (𝓝 (7/3:ℝ)) := by
    simpa using (tendsto_const_nhds (x:=(7/3:ℝ))).add (tendsto_const_div_atTop_nhds_zero_nat (3:ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
  all_goals
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
    rw [exact_term]
    have b₁ : 7*(k+1) ≤ 3*term k+9 := by unfold term; split_ifs <;> omega
    have b₂ : 3*term k ≤ 7*(k+1)+9 := by unfold term; split_ifs <;> omega
    have c₁ : 7*((k:ℝ)+1) ≤ 3*(term k:ℝ)+9 := by exact_mod_cast b₁
    have c₂ : 3*(term k:ℝ) ≤ 7*((k:ℝ)+1)+9 := by exact_mod_cast b₂
    push_cast
    have hp : 0<(k:ℝ)+1 := by positivity
    field_simp <;> linarith

theorem disprove_first :
    ¬ ∃ C : ℝ, (35:ℝ)/10 ≤ C ∧ C < 36/10 ∧
      Tendsto (fun n : ℕ => (a n : ℝ)/n) atTop (𝓝 C) := by
  rintro ⟨C,h,_,t⟩
  have eq := tendsto_nhds_unique t limit
  linarith

end OMA.S_oeis_a072893

namespace OMA.S_oeis_a072893
open Function Filter Topology

theorem disprove_second :
    ¬ ∀ n : ℕ, 2<n → a (n+1)-a n ∈ ({2,3,5,7,8,10}:Finset ℕ) := by
  intro h
  have gap := h 4 (by decide)
  have t4 : a 4=8 := exact_term 3
  have t5 : a 5=9 := exact_term 4
  rw [t4,t5] at gap
  norm_num at gap

theorem recurring (k : ℕ) : c 3 (6*k+5) = -3 := by
  have cy : step^[6] (1,3)=(1,3) := by decide
  unfold c
  rw [show 6*k+5-1=4+6*k by omega,iterate_add_apply,iterate_mul,iterate_fixed cy]
  decide

theorem disprove_third :
    ¬ ∀ x : ℤ, 1≤x → ¬ InSeq x → ∃ K : ℕ,
      (∀ k, K≤k → c x k = -1) ∨
      (∀ j : ℕ, c x (K+j) = [3,1,2,-1][j%4]'(Nat.mod_lt _ (by decide))) ∨
      (∀ j : ℕ, c x (K+j) = [0,-1,1,0,1,-1][j%6]'(Nat.mod_lt _ (by decide))) := by
  intro h
  have non : ¬ InSeq (3:ℤ) := fun g => (by decide : ¬ residue 3) ((seeds 3).mp g)
  obtain ⟨K,hh⟩ := h 3 (by decide) non
  have e : K+(5*K+5)=6*K+5 := by omega
  obtain neg|short|long := hh
  · have g := neg (6*K+5) (by omega)
    rw [recurring] at g
    norm_num at g
  · have g := short (5*K+5)
    rw [e,recurring] at g
    have mem := List.getElem_mem (l:=([3,1,2,-1]:List ℤ)) (n:=(5*K+5)%4) (Nat.mod_lt _ (by decide))
    rw [←g] at mem
    norm_num at mem
  · have g := long (5*K+5)
    rw [e,recurring] at g
    have mem := List.getElem_mem (l:=([0,-1,1,0,1,-1]:List ℤ)) (n:=(5*K+5)%6) (Nat.mod_lt _ (by decide))
    rw [←g] at mem
    norm_num at mem

end OMA.S_oeis_a072893

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a072893.main) :=
  fun h => OMA.S_oeis_a072893.disprove_first h.1
