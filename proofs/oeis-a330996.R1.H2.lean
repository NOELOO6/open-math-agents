import OMAReductions.R_oeis_a330996_R1

/-! Splitting the even and odd parts in an ordinary partition, followed by
Euler's odd-parts/distinct-parts theorem, gives the convolution for A330996. -/
namespace PartitionRatio

def ordinary (n : ℕ) := Fintype.card (Nat.Partition n)
def distinct (n : ℕ) := (Nat.Partition.distincts n).card

private def evens (s : Multiset ℕ) := (s.filter Even).map (· / 2)
private def odds (s : Multiset ℕ) := s.filter (fun x => ¬Even x)
private def double (s : Multiset ℕ) := s.map (2*·)

private theorem split_parts (s : Multiset ℕ) : odds s + double (evens s) = s := by
  induction s using Multiset.induction_on with
  | empty => simp [odds,evens,double]
  | cons a s ih =>
    by_cases h : Even a
    · have ha : 2*(a/2)=a := by obtain ⟨j,hj⟩ := h; omega
      simpa [odds,evens,double,h,ha] using congrArg (a ::ₘ ·) ih
    · simp only [odds,evens,double,Multiset.filter_cons_of_pos (p:=fun x => ¬Even x) s h,
        Multiset.filter_cons_of_neg (p:=Even) s h,Multiset.cons_add]
      exact congrArg (a ::ₘ ·) ih

private theorem sum_double (s : Multiset ℕ) : (double s).sum = 2*s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp [double]
  | cons a s ih =>
    simp only [double,Multiset.map_cons,Multiset.sum_cons] at ih ⊢
    omega

private theorem decode (o e : Multiset ℕ) (ho : ∀ x∈o, ¬Even x) :
    odds (o+double e)=o ∧ evens (o+double e)=e := by
  have odd_o : odds o=o := Multiset.filter_eq_self.mpr ho
  have even_o : o.filter Even=0 := Multiset.filter_eq_nil.mpr ho
  have even_e : (double e).filter Even=double e := by
    apply Multiset.filter_eq_self.mpr
    rintro x hx
    obtain ⟨y,_,rfl⟩ := Multiset.mem_map.mp hx
    exact even_two_mul y
  have odd_e : odds (double e)=0 := by
    apply Multiset.filter_eq_nil.mpr
    rintro x hx hn
    obtain ⟨y,_,rfl⟩ := Multiset.mem_map.mp hx
    exact hn (even_two_mul y)
  constructor
  · simpa only [odds,Multiset.filter_add,show o.filter (fun x => ¬Even x)=o from odd_o,
      show (double e).filter (fun x => ¬Even x)=0 from odd_e,add_zero]
  · change ((o+double e).filter Even).map (·/2) = e
    rw [Multiset.filter_add,even_o,zero_add,even_e]
    simp [double,Multiset.map_map,Function.comp_def]

private abbrev Choices (n : ℕ) :=
  Σ j : Fin (n/2+1), (↥(Nat.Partition.odds (n-2*j.val)) × Nat.Partition j.val)

private def join {n : ℕ} (z : Choices n) : Nat.Partition n where
  parts := z.2.1.val.parts + double z.2.2.parts
  parts_pos := by
    intro x hx
    obtain h | h := Multiset.mem_add.mp hx
    · exact z.2.1.val.parts_pos h
    · obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp h
      have := z.2.2.parts_pos hy
      omega
  parts_sum := by
    rw [Multiset.sum_add,sum_double,z.2.1.val.parts_sum,z.2.2.parts_sum]
    have := z.1.isLt
    omega

private theorem restored {n : ℕ} (z : Choices n) :
    odds (join z).parts=z.2.1.val.parts ∧ evens (join z).parts=z.2.2.parts :=
  decode _ _ (Finset.mem_filter.mp z.2.1.property).2

private theorem join_inj (n : ℕ) : Function.Injective (@join n) := by
  rintro ⟨j,⟨o,e⟩⟩ ⟨k,⟨b,c⟩⟩ eq
  have same_even : e.parts=c.parts :=
    (restored ⟨j,o,e⟩).2.symm.trans ((congrArg (fun p => evens p.parts) eq).trans (restored ⟨k,b,c⟩).2)
  have tag : j=k := Fin.ext (e.parts_sum.symm.trans ((congrArg Multiset.sum same_even).trans c.parts_sum))
  subst k
  have same_odd : o.val.parts=b.val.parts :=
    (restored ⟨j,o,e⟩).1.symm.trans ((congrArg (fun p => odds p.parts) eq).trans (restored ⟨j,b,c⟩).1)
  have h₁ : o=b := Subtype.ext (Nat.Partition.ext same_odd)
  have h₂ : e=c := Nat.Partition.ext same_even
  cases h₁; cases h₂; rfl

private theorem join_surj (n : ℕ) : Function.Surjective (@join n) := by
  intro s
  let e := evens s.parts
  let o := odds s.parts
  have size : o.sum + 2*e.sum = n := by
    have h := congrArg Multiset.sum (split_parts s.parts)
    simpa only [Multiset.sum_add,sum_double,s.parts_sum,e,o] using h
  let tag : Fin (n/2+1) := ⟨e.sum,by omega⟩
  let p : Nat.Partition tag.val := {
    parts := e
    parts_sum := rfl
    parts_pos := by
      rintro z hz
      obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp hz
      obtain ⟨hy,even⟩ := Multiset.mem_filter.mp hy
      obtain ⟨t,ht⟩ := even
      have := s.parts_pos hy
      omega }
  let q : Nat.Partition (n-2*tag.val) := {
    parts := o
    parts_sum := by change o.sum=n-2*e.sum; omega
    parts_pos := fun hx => s.parts_pos (Multiset.mem_filter.mp hx).1 }
  have member : q ∈ Nat.Partition.odds _ := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    fun _ hx => (Multiset.mem_filter.mp hx).2⟩
  exact ⟨⟨tag,⟨q,member⟩,p⟩,Nat.Partition.ext (split_parts _)⟩

/-- Euler's odd-partition theorem turns parity splitting into the
ordinary/distinct convolution used in the ratio argument. -/
theorem ordinary_convolution (n : ℕ) :
    ordinary n = ∑ j ∈ Finset.range (n/2+1), ordinary j*distinct (n-2*j) := by
  classical
  have eq := Fintype.card_congr (Equiv.ofBijective (@join n) ⟨join_inj n,join_surj n⟩)
  change Fintype.card (Sigma _) = _ at eq
  rw [Fintype.card_sigma] at eq
  rw [←Fin.sum_univ_eq_sum_range]
  simpa only [ordinary,distinct,Fintype.card_prod,Fintype.card_coe,
    Nat.Partition.card_odds_eq_card_distincts,Nat.mul_comm] using eq.symm

end PartitionRatio

namespace PartitionRatio

private def Lowers {n : ℕ} (a : Nat.Partition (n+1)) (b : Nat.Partition n) (rise : Bool) : Prop :=
  if rise then ∃ k s, b.parts=k ::ₘ s ∧ a.parts=(k+1) ::ₘ s ∧ ∀ x∈b.parts,k≤x
  else a.parts=1 ::ₘ b.parts

private theorem lower_exists {n : ℕ} (a : Nat.Partition (n+1)) :
    ∃ b : Nat.Partition n, ∃ t : Bool, Lowers a b t := by
  classical
  have ne : a.parts.toFinset.Nonempty := by
    by_contra! empty
    have h : a.parts=0 := by
      apply Multiset.eq_zero_iff_forall_notMem.mpr
      intro x hx
      have member := Multiset.mem_toFinset.mpr hx
      rw [empty] at member
      exact Finset.notMem_empty _ member
    have hsum := a.parts_sum
    simp [h] at hsum
  let m := a.parts.toFinset.min' ne
  have mem : m ∈ a.parts := Multiset.mem_toFinset.mp (Finset.min'_mem _ _)
  have least (x : ℕ) (hx : x∈a.parts) : m≤x := Finset.min'_le _ x (Multiset.mem_toFinset.mpr hx)
  let s := a.parts.erase m
  have old : m ::ₘ s=a.parts := Multiset.cons_erase mem
  have size := congrArg Multiset.sum old
  rw [Multiset.sum_cons,a.parts_sum] at size
  have positive (x : ℕ) (hx : x∈s) : 0<x := a.parts_pos (Multiset.mem_of_mem_erase hx)
  by_cases one : m=1
  · let b : Nat.Partition n := ⟨s,fun hx => positive _ hx,by omega⟩
    exact ⟨b,false,by simpa only [Lowers,Bool.false_eq_true,if_false,one] using old.symm⟩
  · have mp := a.parts_pos mem
    let k := m-1
    have km : k+1=m := by dsimp [k]; omega
    let b : Nat.Partition n := {
      parts := k ::ₘ s
      parts_pos := by
        intro x hx
        obtain h | h := Multiset.mem_cons.mp hx
        · subst x; omega
        · exact positive _ h
      parts_sum := by rw [Multiset.sum_cons]; omega }
    refine ⟨b,true,k,s,rfl,?_,?_⟩
    · rw [km,old]
    · intro x hx
      obtain h | h := Multiset.mem_cons.mp hx
      · omega
      · exact (by omega : k ≤ m).trans (least _ (Multiset.mem_of_mem_erase h))

private theorem lower_unique {n : ℕ} {a c : Nat.Partition (n+1)} {b : Nat.Partition n}
    {t : Bool} (ha : Lowers a b t) (hc : Lowers c b t) : a=c := by
  apply Nat.Partition.ext
  cases t with
  | false => exact ha.trans hc.symm
  | true =>
    obtain ⟨i,s,bi,ai,hi⟩ := ha
    obtain ⟨j,u,bj,cj,hj⟩ := hc
    have ij : i=j := le_antisymm (hi j (bj ▸ Multiset.mem_cons_self ..)) (hj i (bi ▸ Multiset.mem_cons_self ..))
    subst j
    have same : s=u := (Multiset.cons_inj_right i).mp (bi.symm.trans bj)
    simpa only [ai,cj,same]

theorem ordinary_doubling (n : ℕ) : ordinary (n+1) ≤ 2*ordinary n := by
  classical
  choose lower flag good using (@lower_exists n)
  let f (a : Nat.Partition (n+1)) : Bool × Nat.Partition n := (flag a,lower a)
  have inj : Function.Injective f := by
    intro a c eq
    have tags : flag a=flag c := congrArg Prod.fst eq
    have parts : lower a=lower c := congrArg Prod.snd eq
    exact lower_unique (show Lowers a (lower c) (flag c) by simpa only [←parts,←tags] using good a) (good c)
  simpa [ordinary,Fintype.card_prod] using Fintype.card_le_of_injective f inj

theorem distinct_positive (n : ℕ) : 0 < distinct n := by
  apply Finset.card_pos.mpr
  refine ⟨Nat.Partition.indiscrete n,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
  cases n with
  | zero => decide
  | succ k => simp [Nat.Partition.indiscrete_parts]

end PartitionRatio

theorem OMA.solution : OMA.R_oeis_a330996_R1.H2 :=
  ⟨PartitionRatio.ordinary_convolution, PartitionRatio.ordinary_doubling, PartitionRatio.distinct_positive⟩
