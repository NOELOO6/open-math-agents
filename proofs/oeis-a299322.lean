import OMAStatements.S_oeis_a299322
namespace OMA.S_oeis_a299322
/-- The first twelve ranks, together with a sentinel for the empty tower. -/
def start : ℕ → List ℕ
  | 1 => [2]
  | 2 => [3]
  | 3 => [2,2]
  | 4 => [2,3]
  | 5 => [3,2]
  | 6 => [2,2,2]
  | 7 => [3,3]
  | 8 => [3,2,2]
  | 9 => [2,2,3]
  | 10 => [2,3,2]
  | 11 => [3,2,3]
  | 12 => [3,3,2]
  | _ => []

def tower (n : ℕ) : List ℕ := if h : n<13 then start n else
  (if n%2=1 then 2 else 3) :: tower ((n-1)/2)
termination_by n
decreasing_by omega

private lemma small {n : ℕ} (h : n<13) : tower n=start n := by rw [tower,dif_pos h]
private lemma known0 : tower 0=start 0 := small (by decide)
private lemma known1 : tower 1=start 1 := small (by decide)
private lemma known2 : tower 2=start 2 := small (by decide)
private lemma known3 : tower 3=start 3 := small (by decide)
private lemma known4 : tower 4=start 4 := small (by decide)
private lemma known5 : tower 5=start 5 := small (by decide)
private lemma known6 : tower 6=start 6 := small (by decide)
private lemma known7 : tower 7=start 7 := small (by decide)
private lemma known8 : tower 8=start 8 := small (by decide)
private lemma known9 : tower 9=start 9 := small (by decide)
private lemma known10 : tower 10=start 10 := small (by decide)
private lemma known11 : tower 11=start 11 := small (by decide)
private lemma known12 : tower 12=start 12 := small (by decide)

private lemma even_child (j : ℕ) (h : 6≤j) : tower (2*j+2)=3 :: tower j := by
  rw [tower,dif_neg (by omega),if_neg (by omega),show (2*j+2-1)/2=j by omega]
private lemma odd_child (j : ℕ) (h : 6≤j) : tower (2*j+1)=2 :: tower j := by
  rw [tower,dif_neg (by omega),if_pos (by omega),show (2*j+1-1)/2=j by omega]

private lemma val_cons (x : ℕ) (s : List ℕ) : val (x::s)=x^val s := by
  cases s <;> simp [val]

def value (n : ℕ) := val (tower n)

private lemma bounded (n : ℕ) (hn : 6≤n) : 16≤value n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hi : n<13
    · interval_cases n <;> norm_num [value,known0,known1,known2,known3,known4,known5,known6,known7,known8,known9,known10,known11,known12,start,val]
    · let j := (n-1)/2
      have hj : 6≤j := by dsimp [j];omega
      have hv := ih j (by dsimp [j];omega) hj
      have alt : n=2*j+1 ∨ n=2*j+2 := by dsimp [j];omega
      rcases alt with h|h
      · rw [h,value,odd_child j hj,val_cons];exact (by decide : 16 ≤ 2^4).trans (Nat.pow_le_pow_right (by decide) (by change 4≤value j;omega))
      · rw [h,value,even_child j hj,val_cons];exact (by decide : 16 ≤ 3^3).trans (Nat.pow_le_pow_right (by decide) (by change 3≤value j;omega))

private lemma same_parent (x : ℕ) (hx : 2≤x) : 5*2^x≤3*3^x := by
  induction x,hx using Nat.le_induction with
  | base => decide
  | succ x h ih => rw [pow_succ,pow_succ];omega

/-- The ratio 5/3 propagates across neighboring parents because 2^5 > 3^3. -/
private lemma separated_parents (x y : ℕ) (hx : 16≤x) (hxy : 5*x≤3*y) : 5*3^x≤3*2^y := by
  have bound : 125*27^x ≤ 27*32^x := by
    induction x,hx using Nat.le_induction with
    | base => decide
    | succ x h ih => rw [pow_succ,pow_succ];omega
  have powers : (5*3^x)^3 ≤ (3*2^y)^3 := by
    calc (5*3^x)^3 = 125*27^x := by rw [mul_pow,←pow_mul,pow_mul'] ;norm_num
         _ ≤ 27*32^x := bound
         _ = 27*2^(5*x) := by rw [pow_mul];norm_num
         _ ≤ 27*2^(3*y) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hxy)
         _ = (3*2^y)^3 := by rw [mul_pow,←pow_mul,Nat.mul_comm y 3];norm_num
  by_contra! h;exact (not_lt_of_ge powers) (Nat.pow_lt_pow_left h (by decide))

private lemma gap (n : ℕ) (hn : 6≤n) : 5*value n≤3*value (n+1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hi : n<12
    · interval_cases n <;> norm_num [value,known0,known1,known2,known3,known4,known5,known6,known7,known8,known9,known10,known11,known12,start,val]
    · by_cases h12 : n=12
      · subst n;rw [show 12+1=2*6+1 by decide,value,value,odd_child 6 le_rfl,val_cons,
          small (by decide : 12<13),small (by decide : 6<13)];decide
      · let j := (n-1)/2
        have hj : 6≤j := by dsimp [j];omega
        have alt : n=2*j+1 ∨ n=2*j+2 := by dsimp [j];omega
        rcases alt with h|h
        · rw [h,show 2*j+1+1=2*j+2 by omega,value,value,odd_child j hj,even_child j hj,val_cons,val_cons]
          exact same_parent _ ((by decide : 2≤16).trans (bounded j hj))
        · rw [h,show 2*j+2+1=2*(j+1)+1 by omega,value,value,even_child j hj,
            odd_child (j+1) (by omega),val_cons,val_cons]
          exact separated_parents _ _ (bounded j hj) (ih j (by dsimp [j];omega) hj)

theorem sorted_values : StrictMono value := by
  apply strictMono_nat_of_lt_succ;intro n
  by_cases h : 6≤n
  · have := bounded n h;have := gap n h;omega
  · interval_cases n <;> norm_num [value,known0,known1,known2,known3,known4,known5,known6,known7,known8,known9,known10,known11,known12,start,val]

private lemma digits (n : ℕ) : ∀ x ∈ tower n,x=2 ∨ x=3 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n<13
    · rw [small hn];interval_cases n <;> simp [start] <;> aesop
    · rw [tower,dif_neg hn]
      intro x hx;rcases List.mem_cons.mp hx with hh|hh
      · rw [hh];split <;> simp
      · exact ih _ (by omega) x hh

private lemma valid {n : ℕ} (hn : 0<n) : IsTower (tower n) := by
  refine ⟨?_,digits n⟩;intro he
  have h := sorted_values hn
  change val (tower 0)<val (tower n) at h
  rw [known0,he] at h;exact (lt_irrefl 1) h

private lemma children (j : ℕ) : (∃ n,tower n=2::tower j) ∧ (∃ n,tower n=3::tower j) := by
  by_cases h : 6≤j
  · exact ⟨⟨_,odd_child j h⟩,⟨_,even_child j h⟩⟩
  · interval_cases j
    · exact ⟨⟨1,by rw [known1,known0];rfl⟩,⟨2,by rw [known2,known0];rfl⟩⟩
    · exact ⟨⟨3,by rw [known3,known1];rfl⟩,⟨5,by rw [known5,known1];rfl⟩⟩
    · exact ⟨⟨4,by rw [known4,known2];rfl⟩,⟨7,by rw [known7,known2];rfl⟩⟩
    · exact ⟨⟨6,by rw [known6,known3];rfl⟩,⟨8,by rw [known8,known3];rfl⟩⟩
    · exact ⟨⟨9,by rw [known9,known4];rfl⟩,⟨11,by rw [known11,known4];rfl⟩⟩
    · exact ⟨⟨10,by rw [known10,known5];rfl⟩,⟨12,by rw [known12,known5];rfl⟩⟩


private lemma enumerate (s : List ℕ) (h : ∀ x∈s,x=2 ∨ x=3) : ∃ n,tower n=s := by
  induction s with
  | nil => exact ⟨0,known0⟩
  | cons d s ih =>
    obtain ⟨j,rfl⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    obtain rfl|rfl := h d (List.mem_cons_self ..)
    · exact (children j).1
    · exact (children j).2

theorem rank_index (n : ℕ) : rank (tower n)=n := by
  have inj : Function.Injective tower := fun i j h => sorted_values.injective (congrArg val h)
  have he : {s : List ℕ | IsTower s ∧ val s≤val (tower n)}=tower '' Set.Icc 1 n := by
    ext s;constructor
    · rintro ⟨v,h⟩;obtain ⟨j,rfl⟩ := enumerate s v.2
      have hj : 0<j := by cases j with
        | zero => exact (v.1 known0).elim
        | succ k => exact Nat.succ_pos _
      exact ⟨j,⟨hj,sorted_values.le_iff_le.mp h⟩,rfl⟩
    · rintro ⟨j,⟨hj,hn⟩,rfl⟩;exact ⟨valid hj,sorted_values.monotone hn⟩
  rw [rank,he,Set.ncard_image_of_injective _ inj,Set.ncard_Icc_nat];omega

def digit (b : Bool) : ℕ := if b then 3 else 2

def word (b : Bool) : ℕ → List ℕ
  | 0 => [digit b]
  | h+1 => digit b :: word (!b) h

private lemma word_first (b : Bool) (h : ℕ) : ∃ s,word b h=digit b::s := by cases h <;> exact ⟨_,rfl⟩

private lemma alt_cons (a b : ℕ) (s : List ℕ) :
    Alternating (a::b::s) ↔ a≠b ∧ Alternating (b::s) := by
  constructor
  · intro h;constructor
    · exact h 0 (by simp)
    · intro i hi;exact h (i+1) (by simp at hi ⊢;omega)
  · rintro ⟨ab,h⟩ i hi;cases i with
    | zero => exact ab
    | succ i => exact h i (by simp at hi ⊢;omega)

private lemma word_alt (b : Bool) (h : ℕ) : Alternating (word b h) := by
  induction h generalizing b with
  | zero => intro i hi;simp [word] at hi
  | succ h ih =>
    obtain ⟨s,hs⟩ := word_first (!b) h
    rw [word,hs,alt_cons,←hs]
    exact ⟨by cases b <;> decide,ih _⟩

private lemma all_words (s : List ℕ) (hs : IsTower s) (h : Alternating s) :
    ∃ b i, s=word b i := by
  induction s with
  | nil => exact (hs.1 rfl).elim
  | cons x s ih =>
    obtain hx|hx := hs.2 x (List.mem_cons_self ..)
    all_goals subst x
    all_goals cases s with
    | nil => first | exact ⟨false,0,rfl⟩ | exact ⟨true,0,rfl⟩
    | cons y s =>
      obtain ⟨ne,rest⟩ := (alt_cons _ y s).mp h
      obtain ⟨b,i,e⟩ := ih ⟨by simp,fun j hj => hs.2 j (List.mem_cons_of_mem _ hj)⟩ rest
      obtain ⟨w,hw⟩ := word_first b i
      have ey : y=digit b := (List.cons.inj (e.trans hw)).1
      cases b <;> simp [digit] at ey <;> subst y
      all_goals first | contradiction | exact ⟨false,i+1,by rw [word];exact congrArg (List.cons _) e⟩ | exact ⟨true,i+1,by rw [word];exact congrArg (List.cons _) e⟩

def lower : ℕ → ℕ
  | 0 => 10
  | j+1 => 2*lower j + if j%2=0 then 2 else 1

def upper : ℕ → ℕ
  | 0 => 11
  | j+1 => 2*upper j + if j%2=0 then 1 else 2

private lemma order_pair (j : ℕ) : 10≤lower j ∧ lower j<upper j ∧ upper j<2*lower j := by
  induction j with
  | zero => decide
  | succ j ih => rw [upper,lower];split <;> omega

private lemma ranked_words (j : ℕ) :
    tower (lower j)=word (decide (j%2=1)) (j+2) ∧
    tower (upper j)=word (decide (j%2=0)) (j+2) := by
  induction j with
  | zero => rw [lower,upper,known10,known11];decide
  | succ j ih =>
    obtain ⟨hl,hu,_⟩ := order_pair j
    rw [lower,upper]
    by_cases e : j%2=0
    · simp only [e,if_pos rfl,decide_true,show (j+1)%2=1 by omega] at ih ⊢
      simp at ih ⊢
      rw [even_child _ (by omega),odd_child _ (by omega),ih.1,ih.2];exact ⟨rfl,rfl⟩
    · have u : j%2=1 := by omega
      simp only [u,if_neg (by decide : ¬(1:ℕ)=0),decide_true,show (j+1)%2=0 by omega] at ih ⊢
      simp at ih ⊢
      rw [odd_child _ (by omega),even_child _ (by omega),ih.1,ih.2];exact ⟨rfl,rfl⟩

/-- The ascending rank list, with the first valid rank at index zero. -/
def listRank (m : ℕ) : ℕ := if m<4 then ![1,2,4,5] ⟨m%4,by omega⟩ else
  if m%2=0 then lower ((m-4)/2) else upper ((m-4)/2)

private lemma low_at (j : ℕ) : listRank (2*j+4)=lower j := by
  rw [listRank,if_neg (by omega),if_pos (by omega),show (2*j+4-4)/2=j by omega]
private lemma high_at (j : ℕ) : listRank (2*j+5)=upper j := by
  rw [listRank,if_neg (by omega),if_neg (by omega),show (2*j+5-4)/2=j by omega]

private lemma list_sorted : StrictMono listRank := by
  apply strictMono_nat_of_lt_succ;intro m
  by_cases h : m<4
  · interval_cases m <;> decide
  · let j := (m-4)/2
    obtain ⟨hl,hu,hb⟩ := order_pair j
    have alt : m=2*j+4 ∨ m=2*j+5 := by dsimp [j];omega
    rcases alt with e|e
    · rw [e,low_at,show 2*j+4+1=2*j+5 by omega,high_at];exact hu
    · rw [e,high_at,show 2*j+5+1=2*(j+1)+4 by omega,low_at,lower];split <;> omega

private def Ranked (r : ℕ) := ∃ t, IsTower t ∧ Alternating t ∧ rank t=r

private lemma list_ranked (m : ℕ) : Ranked (listRank m) := by
  refine ⟨tower (listRank m),valid ?_,?_,rank_index _⟩
  · have eq : listRank 0=1 := rfl;have := list_sorted.monotone (Nat.zero_le m);omega
  · by_cases h : m<4
    · interval_cases m
      all_goals first
        | exact (show Alternating (tower 1) from known1 ▸ word_alt false 0)
        | exact (show Alternating (tower 2) from known2 ▸ word_alt true 0)
        | exact (show Alternating (tower 4) from known4 ▸ word_alt false 1)
        | exact (show Alternating (tower 5) from known5 ▸ word_alt true 1)
    · let j := (m-4)/2
      have alt : m=2*j+4 ∨ m=2*j+5 := by dsimp [j];omega
      rcases alt with e|e
      · rw [e,low_at,(ranked_words j).1];exact word_alt _ _ 
      · rw [e,high_at,(ranked_words j).2];exact word_alt _ _

private lemma ranked_list {r : ℕ} (hr : Ranked r) : ∃ m,listRank m=r := by
  obtain ⟨t,v,ha,eq⟩ := hr
  obtain ⟨b,h,rfl⟩ := all_words t v ha
  subst r
  cases h with
  | zero =>
    cases b with
    | false => exact ⟨0,by rw [show word false 0=tower 1 from known1.symm,rank_index];rfl⟩
    | true => exact ⟨1,by rw [show word true 0=tower 2 from known2.symm,rank_index];rfl⟩
  | succ h =>
    cases h with
    | zero =>
      cases b with
      | false => exact ⟨2,by rw [show word false 1=tower 4 from known4.symm,rank_index];rfl⟩
      | true => exact ⟨3,by rw [show word true 1=tower 5 from known5.symm,rank_index];rfl⟩
    | succ j =>
      have alt : b=decide (j%2=1) ∨ b=decide (j%2=0) := by
        by_cases hj : j%2=0
        · cases b <;> simp [hj]
        · have hu : j%2=1 := by omega
          cases b <;> simp [hu]
      rcases alt with rfl|rfl
      · exact ⟨2*j+4,by rw [low_at,←(ranked_words j).1,rank_index]⟩
      · exact ⟨2*j+5,by rw [high_at,←(ranked_words j).2,rank_index]⟩

theorem rank_sequence (n : ℕ) : a (n+1)=listRank n := by
  have seteq : Set.ofPred Ranked=Set.range listRank := Set.ext fun _ => ⟨ranked_list,fun ⟨m,e⟩ => e ▸ list_ranked m⟩
  have inf : (Set.ofPred Ranked).Infinite := seteq ▸ Set.infinite_range_of_injective list_sorted.injective
  have allidx (j : ℕ) : ∀ hf : (Set.ofPred Ranked).Finite,j<hf.toFinset.card := fun h => (inf h).elim
  have eq := Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn (p:=Ranked) listRank
    (fun _ h => by obtain ⟨j,e⟩ := ranked_list h;exact ⟨j,allidx j,e⟩)
    (fun i _ => list_ranked i) (list_sorted.strictMonoOn _)
  exact (eq (allidx n)).symm

private lemma rank_low (j : ℕ) : a (2*j+5)=lower j := (rank_sequence (2*j+4)).trans (low_at _)
private lemma rank_high (j : ℕ) : a (2*j+6)=upper j := (rank_sequence (2*j+5)).trans (high_at _)

theorem recurrence (n : ℕ) (hn : 10≤n) :
    (a n:ℤ)=a (n-1)+a (n-2)-a (n-3)+2*(a (n-4):ℤ)-2*(a (n-5):ℤ) := by
  let j := (n-10)/2
  have hh : n=2*j+10 ∨ n=2*j+11 := by dsimp [j];omega
  rcases hh with e|e
  · rw [e,show 2*j+10=2*(j+2)+6 by omega,rank_high]
    rw [show 2*(j+2)+6-1=2*(j+2)+5 by omega,rank_low]
    rw [show 2*(j+2)+6-2=2*(j+1)+6 by omega,rank_high]
    rw [show 2*(j+2)+6-3=2*(j+1)+5 by omega,rank_low]
    rw [show 2*(j+2)+6-4=2*j+6 by omega,rank_high]
    rw [show 2*(j+2)+6-5=2*j+5 by omega,rank_low]
    simp only [upper,lower]
    split_ifs <;> omega
  · rw [e,show 2*j+11=2*(j+3)+5 by omega,rank_low]
    rw [show 2*(j+3)+5-1=2*(j+2)+6 by omega,rank_high]
    rw [show 2*(j+3)+5-2=2*(j+2)+5 by omega,rank_low]
    rw [show 2*(j+3)+5-3=2*(j+1)+6 by omega,rank_high]
    rw [show 2*(j+3)+5-4=2*(j+1)+5 by omega,rank_low]
    rw [show 2*(j+3)+5-5=2*j+6 by omega,rank_high]
    simp only [upper,lower]
    split_ifs <;> omega

open PowerSeries
abbrev Series := PowerSeries ℤ
noncomputable def series : Series := PowerSeries.mk fun n => if n=0 then 0 else (a n:ℤ)

theorem generating_function :
    series*((1-X)*(1+X^2)*(1-2*X^2))=
      X*(1+X+X^2+X^4-2*X^5+2*X^6-2*X^7+X^8) := by
  have den : series*((1-X)*(1+X^2)*(1-2*X^2))=
      series-series*X^1-series*X^2+series*X^3-(series*X^4+series*X^4)+(series*X^5+series*X^5) := by ring
  have num : (X*(1+X+X^2+X^4-2*X^5+2*X^6-2*X^7+X^8):Series)=
      X^1+X^2+X^3+X^5-(X^6+X^6)+(X^7+X^7)-(X^8+X^8)+X^9 := by ring
  rw [den,num];ext n
  simp only [map_add,map_sub,coeff_mul_X_pow',series,coeff_mk,coeff_X_pow]
  by_cases hn : 10≤n
  · have hr := recurrence n hn
    simp [show n≠0 by omega,show 1≤n by omega,show 2≤n by omega,show 3≤n by omega,
      show 4≤n by omega,show 5≤n by omega,show n-1≠0 by omega,show n-2≠0 by omega,
      show n-3≠0 by omega,show n-4≠0 by omega,show n-5≠0 by omega,
      show 1≠n by omega,show 2≠n by omega,show 3≠n by omega,show 5≠n by omega,
      show 6≠n by omega,show 7≠n by omega,show 8≠n by omega,show 9≠n by omega,
      show n≠1 by omega,show n≠2 by omega,show n≠3 by omega,show n≠5 by omega,
      show n≠6 by omega,show n≠7 by omega,show n≠8 by omega,show n≠9 by omega];linarith
  · have a1 : a 1=1 := (rank_sequence 0).trans (by decide)
    have a2 : a 2=2 := (rank_sequence 1).trans (by decide)
    have a3 : a 3=4 := (rank_sequence 2).trans (by decide)
    have a4 : a 4=5 := (rank_sequence 3).trans (by decide)
    have a5 : a 5=10 := (rank_sequence 4).trans (by decide)
    have a6 : a 6=11 := (rank_sequence 5).trans (by decide)
    have a7 : a 7=22 := (rank_sequence 6).trans (by decide)
    have a8 : a 8=23 := (rank_sequence 7).trans (by decide)
    have a9 : a 9=45 := (rank_sequence 8).trans (by decide)
    interval_cases n <;> norm_num [a1,a2,a3,a4,a5,a6,a7,a8,a9]


end OMA.S_oeis_a299322

open OMA.S_oeis_a299322 in
theorem OMA.solution : type_of% @OMA.S_oeis_a299322.main :=
  ⟨generating_function,recurrence⟩
