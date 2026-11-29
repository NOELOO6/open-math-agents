import OMAStatements.S_oeis_a081278

namespace OMA.S_oeis_a081278

open Finset

private lemma valid_cons (b : Bool) (x : Digit) (t : List Digit) :
    Valid b (x::t) ↔ (b=true → x≠1) ∧ Valid (b || x==0) t := by
  simp only [Valid,List.pairwise_cons,List.mem_cons,Bool.or_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨⟨hh,ht⟩,hb⟩
    refine ⟨fun h hi => hb h (Or.inl hi.symm),ht,?_⟩
    rintro (h|h) he
    · exact hb h (Or.inr he)
    · exact hh 1 he h rfl
  · rintro ⟨hx,⟨ht,hh⟩⟩
    refine ⟨⟨?_,ht⟩,?_⟩
    · rintro y hy he rfl;exact hh (Or.inr he) hy
    · rintro hb (he|he)
      · exact hx hb he.symm
      · exact hh (Or.inl hb) he

private theorem allowed : ∀ q (c : Col),c∈letters q ↔
    c.1 ≤ c.2 ∧ (blockedL q=true → c.1≠1) ∧ (blockedR q=true → c.2≠1) := by decide

private theorem phase_update : ∀ q (c : Col),c∈letters q →
    blockedL (next q c)=(blockedL q || c.1==0) ∧ blockedR (next q c)=(blockedR q || c.2==0) := by decide

private lemma comparable_cons (q : Phase) (c : Col) (t : List Col) :
    Comparable q (c::t) ↔ c∈letters q ∧ Comparable (next q c) t := by
  simp only [Comparable,List.forall_mem_cons,List.map_cons,valid_cons]
  constructor
  · rintro ⟨⟨he,hs⟩,⟨hl,hL⟩,⟨hr,hR⟩⟩
    have hc := (allowed q c).mpr ⟨he,hl,hr⟩
    obtain ⟨l,r⟩ := phase_update q c hc
    exact ⟨hc,hs,l.symm ▸ hL,r.symm ▸ hR⟩
  · rintro ⟨hc,hs,hL,hR⟩
    obtain ⟨he,hl,hr⟩ := (allowed q c).mp hc
    obtain ⟨l,r⟩ := phase_update q c hc
    exact ⟨⟨he,hs⟩,⟨hl,l ▸ hL⟩,hr,r ▸ hR⟩

theorem mem_intervals (n : ℕ) (q : Phase) (w : List Col) :
    w∈intervals n q ↔ w.length=n ∧ Comparable q w := by
  induction n generalizing q w with
  | zero => cases w <;> simp [intervals,Comparable,Valid]
  | succ n ih =>
    cases w with
    | nil => simp [intervals,List.mem_flatMap]
    | cons c t =>
      simp only [intervals,List.mem_flatMap,List.mem_map,List.cons.injEq,List.length_cons,
        Nat.succ.injEq,comparable_cons]
      constructor
      · rintro ⟨a,ha,u,hu,rfl,rfl⟩;obtain ⟨hl,hc⟩ := (ih _ _).mp hu;exact ⟨hl,ha,hc⟩
      · rintro ⟨hl,ha,hc⟩;exact ⟨c,ha,t,(ih _ _).mpr ⟨hl,hc⟩,rfl,rfl⟩

theorem nodup_intervals (n : ℕ) (q : Phase) : (intervals n q).Nodup := by
  induction n generalizing q with
  | zero => simp [intervals]
  | succ n ih =>
    rw [intervals,List.nodup_flatMap];constructor
    · intro c _;exact (ih _).map (fun _ _ h => (List.cons.inj h).2)
    · have nodup : ∀ q : Phase,(letters q).Nodup := by decide
      apply (nodup q).imp
      intro c d ne;apply List.disjoint_left.mpr
      rintro v hv he
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp hv
      obtain ⟨u,_,eq⟩ := List.mem_map.mp he
      exact ne (List.cons.inj eq).1.symm

private lemma count_step (n : ℕ) :
    count (n+1) 0=3*count n 0+2*count n 1+count n 2 ∧
    count (n+1) 1=3*count n 1+count n 2 ∧ count (n+1) 2=3*count n 2 := by
  simp [count,intervals,letters,next,blockedL,blockedR] <;> push_cast <;> ring <;> simp

theorem closed_form (n : ℕ) :
    9*count n 0=((n:ℤ)^2+8*n+9)*3^n ∧ 3*count n 1=((n:ℤ)+3)*3^n ∧ count n 2=3^n := by
  induction n with
  | zero => norm_num [count,intervals]
  | succ n ih =>
    rcases ih with ⟨h0,h1,h2⟩
    obtain ⟨e0,e1,e2⟩ := count_step n
    rw [e0,e1,e2,pow_succ,Nat.cast_succ]
    refine ⟨?_,?_,?_⟩
    · linear_combination 3*h0+6*h1+9*h2
    · linear_combination 3*h1+3*h2
    · linear_combination 3*h2

private theorem cheb_scale (k : ℕ) : 4*cheb k=((k:ℤ)^2+5*k+4)*2^k := by
  cases k with
  | zero => decide
  | succ k => cases k with
    | zero => decide
    | succ k => simp [cheb,pow_succ];ring

private lemma bin_next (n : ℕ) (f : ℕ → ℤ) :
    bin (n+1) f=bin n (fun i => f (i+1)+f i) := by
  unfold bin
  have h := Finset.sum_choose_succ_mul (fun i _ => f i) n
  rw [h,←sum_add_distrib]
  apply sum_congr rfl;intro i _;ring

private def moments (j n : ℕ) := bin n (fun i => (i:ℤ)^j*2^i)

private theorem moment_step (n : ℕ) :
    moments 0 (n+1)=3*moments 0 n ∧
    moments 1 (n+1)=3*moments 1 n+2*moments 0 n ∧
    moments 2 (n+1)=3*moments 2 n+4*moments 1 n+2*moments 0 n := by
  simp only [moments,bin_next]
  unfold bin
  simp only [mul_sum,←sum_add_distrib]
  refine ⟨?_,?_,?_⟩ <;> apply sum_congr rfl <;> intro k hk <;> push_cast <;> rw [pow_succ (2:ℤ)] <;> ring

private theorem moment_form (n : ℕ) :
    moments 0 n=3^n ∧ 3*moments 1 n=2*n*3^n ∧
    9*moments 2 n=(4*(n:ℤ)^2+2*n)*3^n := by
  induction n with
  | zero => norm_num [moments,bin]
  | succ n ih =>
    obtain ⟨h0,h1,h2⟩ := ih
    obtain ⟨e0,e1,e2⟩ := moment_step n
    rw [e0,e1,e2,pow_succ,Nat.cast_succ]
    refine ⟨?_,?_,?_⟩
    · linear_combination 3*h0
    · linear_combination 3*h1+6*h0
    · linear_combination 3*h2+12*h1+18*h0

theorem binomial_transform (n : ℕ) : bin n cheb=count n 0 := by
  have h : 4*bin n cheb=moments 2 n+5*moments 1 n+4*moments 0 n := by
    unfold moments bin
    simp only [mul_sum,←sum_add_distrib]
    apply sum_congr rfl;intro k hk
    linear_combination (n.choose k:ℤ)*cheb_scale k
  obtain ⟨h0,h1,h2⟩ := moment_form n
  have hn := (closed_form n).1
  have e : 36*(bin n cheb-count n 0)=0 := by
    linear_combination 9*h+h2+15*h1+36*h0-4*hn
  omega

theorem mem_words (n : ℕ) (b : Bool) (w : List Digit) :
    w∈words n b ↔ w.length=n ∧ Valid b w := by
  have digit : ∀ (b : Bool) (x : Digit),x∈digits b ↔ (b=true → x≠1) := by decide
  induction n generalizing b w with
  | zero => cases w <;> simp [words,Valid]
  | succ n ih =>
    cases w with
    | nil => simp [words,List.mem_flatMap]
    | cons x t =>
      simp only [words,List.mem_flatMap,List.mem_map,List.cons.injEq,List.length_cons,
        Nat.succ.injEq,valid_cons]
      constructor
      · rintro ⟨a,ha,u,hu,rfl,rfl⟩;obtain ⟨hl,hc⟩ := (ih _ _).mp hu;exact ⟨hl,(digit _ _).mp ha,hc⟩
      · rintro ⟨hl,ha,hc⟩;exact ⟨x,(digit _ _).mpr ha,t,(ih _ _).mpr ⟨hl,hc⟩,rfl,rfl⟩

theorem nodup_words (n : ℕ) (b : Bool) : (words n b).Nodup := by
  induction n generalizing b with
  | zero => simp [words]
  | succ n ih =>
    rw [words,List.nodup_flatMap];constructor
    · intro _ _;exact (ih _).map (fun _ _ h => (List.cons.inj h).2)
    · have hh : ∀ c,(digits c).Nodup := by decide
      apply (hh b).imp;intro a d ne;apply List.disjoint_left.mpr
      rintro t ht hu
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp ht;obtain ⟨w,_,e⟩ := List.mem_map.mp hu
      exact ne (List.cons.inj e).1.symm

theorem cardinality (n : ℕ) :
    2*((words n false).length:ℤ)=((n:ℤ)+2)*2^n ∧ ((words n true).length:ℤ)=2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨h₁,h₂⟩ := ih
    simp [words,digits,List.length_flatMap,pow_succ]
    constructor
    · linear_combination 2*h₁+2*h₂
    · linear_combination 2*h₂

private lemma bounds_word (w : List Digit) :
    Below (List.replicate w.length 0) w ∧ Below w (List.replicate w.length 2) := by
  induction w with
  | nil => exact ⟨.nil,.nil⟩
  | cons x w ih =>
    simp only [List.length_cons,List.replicate_succ]
    have hh : ∀ x : Digit,(0:Digit) ≤ x ∧ x ≤ 2 := by decide
    exact ⟨.cons (hh x).1 ih.1,.cons (hh x).2 ih.2⟩

theorem hochschild_slice (n : ℕ) (w : List Digit) :
    (Hochschild (n+1) w ∧ Below (1::List.replicate n 0) w ∧ Below w (1::List.replicate n 2)) ↔
      ∃ t,w=1::t ∧ t.length=n ∧ Valid false t := by
  constructor
  · rintro ⟨⟨hl,_,hv⟩,lo,hi⟩
    cases w with
    | nil => simp at hl
    | cons x r =>
      obtain ⟨l,_⟩ := List.forall₂_cons.mp lo
      obtain ⟨h,_⟩ := List.forall₂_cons.mp hi
      have e : x=1 := le_antisymm h l;subst x
      exact ⟨r,rfl,by simpa using hl,by simpa [valid_cons] using hv⟩
  · rintro ⟨t,rfl,rfl,hv⟩
    refine ⟨⟨rfl,by change some (1:Digit)≠some 2;decide,?_⟩,.cons le_rfl (bounds_word t).1,.cons le_rfl (bounds_word t).2⟩
    simpa [valid_cons] using hv

theorem projected_order (w : List Col) :
    Below (1::w.map Prod.fst) (1::w.map Prod.snd) ↔ ∀ c∈w,c.1 ≤ c.2 := by
  have h (t : List Col) : Below (t.map Prod.fst) (t.map Prod.snd) ↔ ∀ c∈t,c.1 ≤ c.2 := by
    induction t with
    | nil => simp [Below]
    | cons c t ih => simpa only [Below,List.map_cons,List.forall₂_cons,List.forall_mem_cons,and_congr_right_iff] using
        (and_congr_right fun _ : c.1 ≤ c.2 => ih)
  simpa only [Below,List.forall₂_cons,le_refl,true_and] using h w

end OMA.S_oeis_a081278

open OMA.S_oeis_a081278 in
theorem OMA.solution : type_of% @OMA.S_oeis_a081278.main :=
  ⟨binomial_transform,fun n => mem_intervals n 0,fun n => ⟨nodup_intervals n 0,nodup_words n false⟩,fun n => mem_words n false,fun n => (cardinality n).1,hochschild_slice,projected_order⟩
