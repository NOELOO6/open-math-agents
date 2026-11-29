import OMAStatements.S_oeis_a286429

namespace OMA.S_oeis_a286429

open Finset

open scoped Pointwise

noncomputable abbrev core (n : ℕ) := square 2 ((n:ℤ)-2)

noncomputable def frame (n : ℕ) := inside n \ core n

def volume (h : Cell → ℕ) (H : ℕ) (W : Finset Cell) := ∑ p ∈ W, (H-h p)

lemma mem_square {a b : ℤ} {p : Cell} :
    p ∈ square a b ↔ (a ≤ p.1 ∧ p.1 ≤ b) ∧ a ≤ p.2 ∧ p.2 ≤ b := by
  simp [square]

private lemma square_sub {a b c d : ℤ} (hac : c ≤ a) (hbd : b ≤ d) :
    square a b ⊆ square c d := by
  intro p hp; rw [mem_square] at hp ⊢; omega

lemma inside_board (n : ℕ) : inside n ⊆ board n := square_sub (by omega) (by omega)

private lemma card_square (a b : ℤ) : (square a b).card = (b+1-a).toNat^2 := by
  simp [square, Finset.card_product, Int.card_Icc, pow_two]

lemma board_card (n : ℕ) : (board n).card = (n+1)^2 := by
  rw [card_square]; congr 1 <;> omega

lemma core_card (n : ℕ) : (core n).card = (n-3)^2 := by
  rw [card_square]; congr 1 <;> omega

lemma frame_card (n : ℕ) (hn : 4 ≤ n) : (frame n).card = 4*(n-2) := by
  rw [frame, card_sdiff_of_subset (square_sub (by omega) (by omega)), core_card, card_square]
  have a : ((n:ℤ)-1+1-1).toNat = n-1 := by omega
  rw [a]; obtain ⟨r, rfl⟩ : ∃ r, n = r+4 := ⟨n-4, by omega⟩
  simp only [Nat.add_sub_cancel_right, show ∀ t, t+4-3=t+1 by omega,
    show ∀ t, t+4-1=t+3 by omega, show ∀ t, t+4-2=t+2 by omega]
  exact Nat.sub_eq_of_eq_add (by ring)

private lemma mem_halo {S : Finset Cell} {p : Cell} :
    p ∈ halo S ↔ ∃ q ∈ S, Near q p := by
  rw [halo, Finset.mem_add]
  constructor
  · rintro ⟨q,hq,d,hd,rfl⟩
    refine ⟨q,hq,?_⟩
    rw [mem_square] at hd
    change _ ≤ q.1 ∧ q.1 ≤ q.1+d.1+1 ∧ _ ≤ q.2 ∧ q.2 ≤ q.2+d.2+1
    change q.1+d.1-1 ≤ _ ∧ _ ∧ q.2+d.2-1 ≤ _ ∧ _; omega
  · rintro ⟨q,hq,h⟩
    refine ⟨q,hq,p-q,?_,by abel⟩
    rw [mem_square]
    change (-1 ≤ p.1-q.1 ∧ p.1-q.1 ≤ 1) ∧ -1 ≤ p.2-q.2 ∧ p.2-q.2 ≤ 1
    unfold Near at h; omega

private lemma subset_halo (S : Finset Cell) : S ⊆ halo S := by
  intro p hp; exact mem_halo.mpr ⟨p,hp,by unfold Near;omega⟩

lemma water_eight {n H h I W} (a : Island n H h I W) : 8 ≤ W.card := by
  have hs : (square (-1) 1).Nonempty := ⟨(0,0),by norm_num [mem_square]⟩
  have hc := cauchy_davenport_of_isAddTorsionFree a.land hs
  change I.card+(square (-1) 1).card-1 ≤ (halo I).card at hc
  rw [card_square] at hc
  change I.card+9-1 ≤ (halo I).card at hc
  have hw := card_le_card a.surround
  rw [card_sdiff_of_subset (subset_halo I)] at hw
  omega

lemma level_lower {n H h I W} (t : Terrain n h) (a : Island n H h I W) :
    W.card < H := by
  have hi : W ⊆ board n := fun p hp => inside_board n (a.waterInterior hp)
  have hcard : W.card ≤ (Icc 1 (H-1)).card :=
    card_le_card_of_injOn h (fun p hp => by
      have hr := (t.range p (hi hp)).1
      have hw := a.wet p hp
      apply mem_Icc.mpr; omega) (t.inj.mono hi)
  have := water_eight a
  simp only [Nat.card_Icc] at hcard
  omega

lemma land_subset_core {n H h I W} (a : Island n H h I W) : I ⊆ core n := by
  have insideHalo : halo I ⊆ inside n := by
    intro p hp
    by_cases hI : p ∈ I
    · exact a.landInterior hI
    · exact a.waterInterior (a.surround (mem_sdiff.mpr ⟨hp,hI⟩))
  intro p hp
  have lower := insideHalo ((mem_halo (p:=(p.1-1,p.2-1))).mpr ⟨p,hp,by unfold Near;dsimp;omega⟩)
  have upper := insideHalo ((mem_halo (p:=(p.1+1,p.2+1))).mpr ⟨p,hp,by unfold Near;dsimp;omega⟩)
  rw [mem_square] at lower upper ⊢;dsimp at lower upper;omega

lemma elevation_bound {n H h I W} (t : Terrain n h) (a : Island n H h I W)
    {p} (hp : p ∈ I) : h p-H ≤ (n+1)^2-9 := by
  have hr := (t.range p (inside_board n (a.landInterior hp))).2
  have := level_lower t a;have := water_eight a;omega

lemma area_bound {n H h I W} (a : Island n H h I W) : I.card ≤ (n-3)^2 := by
  simpa [core_card] using card_le_card (land_subset_core a)

private lemma halo_core (n : ℕ) (hn : 4 ≤ n) : halo (core n) = inside n := by
  ext p
  rw [mem_halo, mem_square]
  constructor
  · rintro ⟨q,hq,h⟩
    rw [mem_square] at hq; unfold Near at h; omega
  · intro hp
    let clamp := fun (x : ℤ) => max 2 (min ((n:ℤ)-2) x)
    have c {x : ℤ} (hx : 1 ≤ x ∧ x ≤ (n:ℤ)-1) :
        (2 ≤ clamp x ∧ clamp x ≤ (n:ℤ)-2) ∧
        x-1 ≤ clamp x ∧ clamp x ≤ x+1 := by dsimp [clamp];omega
    exact ⟨(clamp p.1,clamp p.2),mem_square.mpr ⟨(c hp.1).1,(c hp.2).1⟩,
      (c hp.1).2.1,(c hp.1).2.2,(c hp.2).2.1,(c hp.2).2.2⟩

lemma water_of_largest {n H h I W} (hn : 4 ≤ n) (a : Island n H h I W)
    (area : (n-3)^2 ≤ I.card) : W = frame n := by
  have eq : I = core n := eq_of_subset_of_card_le (land_subset_core a) (by rwa [core_card])
  have sub := a.surround;rw [eq, halo_core n hn] at sub
  apply Finset.Subset.antisymm _ sub
  intro p hp
  apply mem_sdiff.mpr;refine ⟨a.waterInterior hp,?_⟩
  intro hc;rw [←eq] at hc;have := a.dry p hc; have := a.wet p hp;omega

private lemma pos_sum {s : Finset ℕ} (h : ∀ x ∈ s, 0 < x) :
    s.card*(s.card+1) ≤ 2*∑ x ∈ s,x := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s lt ih =>
    have hpos := h a (mem_insert_self ..)
    have hs : ∀ x ∈ s, 0 < x := fun x hx => h x (mem_insert_of_mem hx)
    have ha : a ∉ s := fun hmem => (lt_irrefl a) (lt a hmem)
    have hcard := card_le_card (show s ⊆ Icc 1 (a-1) from
      fun x hx => mem_Icc.mpr ⟨hs x hx,by have := lt x hx;omega⟩)
    simp only [Nat.card_Icc] at hcard
    rw [card_insert_of_notMem ha,sum_insert ha]
    have := ih hs;have : s.card+1 ≤ a := by omega
    nlinarith

private lemma depth_image {n H h I W} (t : Terrain n h) (a : Island n H h I W) :
    Set.InjOn (fun p => H-h p) (W:Set Cell) := by
  intro p hp q hq eq
  exact t.inj (inside_board n (a.waterInterior hp)) (inside_board n (a.waterInterior hq))
    (by dsimp at eq; have := a.wet p hp;have := a.wet q hq;omega)

lemma minimum_volume_bound {n H h I W} (t : Terrain n h) (a : Island n H h I W) :
    W.card*(W.card+1) ≤ 2*volume h H W := by
  let f := fun p => H-h p
  have hh : ∀ x ∈ W.image f, 0 < x := by
    intro x hx; obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    dsimp [f];have := a.wet p hp;omega
  have hsum := pos_sum hh
  rw [card_image_of_injOn (depth_image t a), sum_image (depth_image t a)] at hsum
  exact hsum

lemma line_const (a b : ℤ) (g : ℤ → Bool) (h : a ≤ b)
    (step : ∀ x, a ≤ x → x < b → g x = g (x+1)) : g a = g b := by
  have aux : ∀ t, (ht : a ≤ t) → t ≤ b → g a = g t := by
    intro t ht;induction t,ht using Int.leInduction with
    | base => simp
    | succ t ht ih =>
      intro he
      exact (ih (by omega)).trans (step t ht (by omega))
  exact aux b h le_rfl

private lemma square_linked (a b : ℤ) : Linked Near (square a b) := by
  intro f adj p hp q hq
  have anchor : ∀ r ∈ square a b, f (a,a) = f r := by
    intro r hr
    obtain ⟨⟨hx,hx'⟩,hy,hy'⟩ := mem_square.mp hr
    have vert := line_const a r.2 (fun y => f (a,y)) hy (by
      intro y h1 h2
      apply adj
      · apply mem_square.mpr; dsimp;omega
      · apply mem_square.mpr; dsimp;omega
      · unfold Near;dsimp;omega)
    have horiz := line_const a r.1 (fun x => f (x,r.2)) hx (by
      intro x h1 h2
      apply adj
      · apply mem_square.mpr;dsimp;omega
      · apply mem_square.mpr;dsimp;omega
      · unfold Near;dsimp;omega)
    exact vert.trans horiz
  exact (anchor p hp).symm.trans (anchor q hq)

private lemma in_frame {n : ℕ} {x y : ℤ} : (x,y) ∈ frame n ↔
    (1 ≤ x ∧ x ≤ (n:ℤ)-1 ∧ 1 ≤ y ∧ y ≤ (n:ℤ)-1) ∧
    (x = 1 ∨ x = (n:ℤ)-1 ∨ y = 1 ∨ y = (n:ℤ)-1) := by
  simp only [frame,mem_sdiff,mem_square,Prod.fst,Prod.snd];omega

private lemma frame_linked (n : ℕ) (hn : 4 ≤ n) : Linked Rook (frame n) := by
  intro f adj p hp q hq
  let b : ℤ := n-1
  have vert (x y : ℤ) (hx : x = 1 ∨ x = b) (hy : 1 ≤ y ∧ y ≤ b) : f (x,1) = f (x,y) := by
    apply line_const 1 y (fun t => f (x,t)) hy.1
    intro u ha hb
    apply adj
    · apply in_frame.mpr;dsimp [b] at *;omega
    · apply in_frame.mpr;dsimp [b] at *;omega
    · exact Or.inl ⟨rfl,Or.inl rfl⟩
  have horiz (x y : ℤ) (hy : y = 1 ∨ y = b) (hx : 1 ≤ x ∧ x ≤ b) : f (1,y) = f (x,y) := by
    apply line_const 1 x (fun t => f (t,y)) hx.1
    intro u ha hb
    apply adj
    · apply in_frame.mpr;dsimp [b] at *;omega
    · apply in_frame.mpr;dsimp [b] at *;omega
    · exact Or.inr ⟨rfl,Or.inl rfl⟩
  have anchor : ∀ r ∈ frame n, f (1,1) = f r := by
    rintro ⟨x,y⟩ h
    obtain ⟨⟨hx,hx',hy,hy'⟩,edge⟩ := in_frame.mp h
    rcases edge with ex|ex|ey|ey
    · exact (horiz x 1 (Or.inl rfl) ⟨hx,hx'⟩).trans (vert x y (Or.inl ex) ⟨hy,hy'⟩)
    · exact (horiz x 1 (Or.inl rfl) ⟨hx,hx'⟩).trans (vert x y (Or.inr ex) ⟨hy,hy'⟩)
    · exact (vert 1 y (Or.inl rfl) ⟨hy,hy'⟩).trans (horiz x y (Or.inl ey) ⟨hx,hx'⟩)
    · exact (vert 1 y (Or.inl rfl) ⟨hy,hy'⟩).trans (horiz x y (Or.inr ey) ⟨hx,hx'⟩)
  exact (anchor p hp).symm.trans (anchor q hq)

lemma labels (n : ℕ) (W : Finset Cell) (s z : Cell) (wsub : W ⊆ board n)
    (hs : s ∈ board n) (hz : z ∈ board n) (hsw : s ∉ W) (hzw : z ∉ W) (hzs : z ≠ s) :
    ∃ h, Terrain n h ∧ h z = (n+1)^2 ∧ h s = W.card+1 ∧
      (∀ p ∈ W, h p < W.card+1) ∧
      (∀ p ∈ board n, p ∉ W → p ≠ s → W.card+1 < h p) := by
  classical
  let M := (((board n) \ W).erase s).erase z
  let L := W.toList ++ (s :: (M.toList ++ [z]))
  have memM (p : Cell) : p ∈ M ↔ p ≠ z ∧ p ≠ s ∧ p ∈ board n ∧ p ∉ W := by simp [M]
  have memL (p : Cell) : p ∈ L ↔ p ∈ board n := by
    simp only [L,List.mem_append,List.mem_cons,List.not_mem_nil,or_false, Finset.mem_toList,memM]
    constructor
    · rintro (h|rfl|h|rfl)
      · exact wsub h
      · exact hs
      · exact h.2.2.1
      · exact hz
    · intro hp;by_cases a : p ∈ W
      · exact Or.inl a
      · by_cases b : p = s
        · exact Or.inr (Or.inl b)
        · by_cases c : p = z
          · exact Or.inr (Or.inr (Or.inr c))
          · exact Or.inr (Or.inr (Or.inl ⟨c,b,hp,a⟩))
  have nod : L.Nodup := by
    simp only [L,List.nodup_append,List.nodup_cons,nodup_toList,List.mem_append,mem_toList,
      List.mem_cons,List.not_mem_nil,or_false,memM,List.nodup_nil,true_and,and_true]
    grind
  have finL : L.toFinset = board n := by ext p;simpa using memL p
  have len : L.length = (n+1)^2 := by rw [←List.toFinset_card_of_nodup nod,finL,board_card]
  let h := fun p => L.idxOf p + 1
  have hinj : Set.InjOn h (board n:Set Cell) := by
    intro p hp q hq eq
    have ep := List.getElem_idxOf (List.idxOf_lt_length_of_mem ((memL p).mpr hp))
    have eq' := List.getElem_idxOf (List.idxOf_lt_length_of_mem ((memL q).mpr hq))
    have ex : L.idxOf p = L.idxOf q := by dsimp [h] at eq;omega
    grind
  have ts : Terrain n h := ⟨fun p hp => by
    have := List.idxOf_lt_length_of_mem ((memL p).mpr hp)
    dsimp [h];omega,hinj⟩
  refine ⟨h,ts,?_,?_,?_,?_⟩
  · have w : z ∉ W.toList := by simpa using hzw
    have m : z ∉ M.toList := by simp [memM]
    simp only [h,L,List.idxOf_append,if_neg w,List.idxOf_cons,
      beq_eq_false_iff_ne.mpr hzs.symm,cond_false,if_neg m,beq_self_eq_true,cond_true]
    simp only [L,List.length_append,List.length_cons,List.length_nil] at len
    omega
  · simp [h,L,List.idxOf_append,hsw]
  · intro p hp
    have hp' := (mem_toList.mpr hp)
    have hl := List.idxOf_lt_length_of_mem hp'
    simpa [h,L,List.idxOf_append,hp] using Nat.add_lt_add_right hl 1
  · intro p hp hw hps
    simp only [h,L,List.idxOf_append,mem_toList,if_neg hw,List.idxOf_cons,
      beq_eq_false_iff_ne.mpr hps.symm,cond_false,Finset.length_toList]
    omega

private lemma sample (n r : ℕ) (hr : 4 ≤ r) (hrn : r ≤ n) :
    ∃ h, Terrain n h ∧ Island n ((frame r).card+1) h (core r) (frame r) ∧
      h (2,2) = (n+1)^2 := by
  let W := frame r
  let s : Cell := (0,1)
  let z : Cell := (2,2)
  have inner : inside r ⊆ inside n := square_sub le_rfl (by omega)
  have wc : W ⊆ inside n := fun p hp => inner (mem_sdiff.mp hp).1
  have ic : core r ⊆ inside n := square_sub (by omega) (by omega)
  have hw : W ⊆ board n := fun p hp => inside_board n (wc hp)
  have hs : s ∈ board n := by apply mem_square.mpr;dsimp [s];omega
  have hz : z ∈ core r := by apply mem_square.mpr;dsimp [z];omega
  have sw : s ∉ W := by
    intro a;have := mem_square.mp (wc a);dsimp [s] at this;omega
  have zw : z ∉ W := fun hm => (mem_sdiff.mp hm).2 hz
  obtain ⟨h,t,peak,spill,low,high⟩ := labels n W s z hw hs (inside_board n (ic hz)) sw zw
    (by decide)
  refine ⟨h,t,?_,peak⟩
  constructor
  · exact ⟨z,hz⟩
  · exact ic
  · exact wc
  · exact square_linked 2 ((r:ℤ)-2) 
  · exact frame_linked r hr
  · intro p hp
    apply high p (inside_board n (ic hp)) (fun hmem => (mem_sdiff.mp hmem).2 hp)
    intro he;have := mem_square.mp hp; rw [he] at this;dsimp [s] at this;omega
  · exact low
  · rw [halo_core r hr];exact Finset.Subset.rfl
  · intro p hp q hq adj hqw
    by_cases e : q = s
    · rw [e,spill]
    · exact (high q hq hqw e).le
  · have edge : (1,1) ∈ W := in_frame.mpr (by omega)
    refine ⟨(1,1),edge,s,hs,Or.inr ⟨rfl,Or.inr rfl⟩,spill,s,?_,.refl⟩
    apply mem_sdiff.mpr;refine ⟨hs,?_⟩
    intro hi;have := mem_square.mp hi;dsimp [s] at this;omega

private lemma sum_initial (m : ℕ) : 2*(∑ x ∈ Icc 1 m,x) = m*(m+1) := by
  have eq : Icc 1 m = (range (m+1)).erase 0 := by ext x;simp;omega
  rw [eq, Finset.sum_erase (range (m+1)) (f := fun x : ℕ => x) (by rfl : (fun x : ℕ => x) 0 = 0),
    mul_comm 2, Finset.sum_range_id_mul_two]
  simp [mul_comm]

lemma exact_volume {n H h I W} (t : Terrain n h) (a : Island n H h I W)
    (level : H = W.card+1) : 2*volume h H W = W.card*(W.card+1) := by
  let f := fun p => H-h p
  have ssub : W.image f ⊆ Icc 1 W.card := by
    intro x hx;obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    have wet := a.wet p hp;have pos := (t.range p (inside_board n (a.waterInterior hp))).1
    apply mem_Icc.mpr;dsimp [f];omega
  have eq : W.image f = Icc 1 W.card := eq_of_subset_of_card_le ssub (by
    rw [card_image_of_injOn (depth_image t a)]; simp)
  have z := sum_initial W.card
  rw [←eq,sum_image (depth_image t a)] at z
  exact z

def areas (n : ℕ) : Set ℕ := {v | v = 0 ∨
  ∃ h H I W, Terrain n h ∧ Island n H h I W ∧ v = I.card}

noncomputable def largest (n : ℕ) := sSup (areas n)

def volumes (n : ℕ) : Set ℕ := {v | ∃ h H I W,
  Terrain n h ∧ Island n H h I W ∧ I.card = largest n ∧ v = volume h H W}

noncomputable def leastWater (n : ℕ) := sInf (volumes n)

private lemma small_impossible {n H h I W} (hn : n < 4) (a : Island n H h I W) : False := by
  have ab := area_bound a
  rw [Nat.sub_eq_zero_of_le (by omega),zero_pow (by decide)] at ab
  have := Finset.card_pos.mpr a.land;omega

theorem height_closed (n : ℕ) :
    highest n = if n < 4 then 0 else (n+1)^2-9 := by
  unfold highest
  split_ifs with hn
  · apply IsGreatest.csSup_eq;refine ⟨Or.inl rfl,?_⟩
    rintro v (rfl|⟨h,H,I,W,t,a,p,hp,e⟩)
    · exact le_rfl
    · exact (small_impossible hn a).elim
  · apply IsGreatest.csSup_eq
    obtain ⟨h,t,a,peak⟩ := sample n 4 le_rfl (by omega)
    have hc : (frame 4).card = 8 := by rw [frame_card 4 (by decide)]
    refine ⟨Or.inr ⟨h,_,_,_,t,a,(2,2),?_,?_⟩,?_⟩
    · apply mem_square.mpr;norm_num
    · rw [peak,hc]
    · rintro v (rfl|⟨h,H,I,W,t,a,p,hp,rfl⟩)
      · exact Nat.zero_le _
      · exact elevation_bound t a hp

theorem largest_area (n : ℕ) : largest n = (n-3)^2 := by
  apply IsGreatest.csSup_eq
  constructor
  · by_cases hn : n < 4
    · exact Or.inl (by rw [Nat.sub_eq_zero_of_le (by omega)];norm_num)
    · obtain ⟨h,t,a,_⟩ := sample n n (by omega) le_rfl
      exact Or.inr ⟨_,_,_,_,t,a,(core_card n).symm⟩
  · rintro v (rfl|⟨h,H,I,W,t,a,rfl⟩)
    · exact Nat.zero_le _
    · exact area_bound a

theorem water_closed (n : ℕ) :
    leastWater n = if n < 4 then 0 else (4*(n-2))*(4*(n-2)+1)/2 := by
  unfold leastWater;split_ifs with hn
  · have he : volumes n = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro x ⟨h,H,I,W,t,a,_,_⟩;exact small_impossible hn a
    rw [he,Nat.sInf_empty]
  · have hn' : 4 ≤ n := by omega
    apply IsLeast.csInf_eq
    obtain ⟨h,t,a,_⟩ := sample n n hn' le_rfl
    constructor
    · have val := exact_volume t a rfl
      rw [frame_card n hn'] at val
      refine ⟨h,_,_,_,t,a,by rw [core_card,largest_area],?_⟩
      have hc := frame_card n hn';rw [hc]
      omega
    · rintro v ⟨h,H,I,W,t,a,ar,rfl⟩
      rw [largest_area] at ar
      have hw := water_of_largest hn' a ar.ge
      have val := minimum_volume_bound t a
      have hc : W.card = 4*(n-2) := by rw [hw,frame_card n hn']
      rw [hc] at val;omega

theorem height_polynomial (n : ℕ) (hn : 4 ≤ n) :
    (highest n : ℤ) = (n:ℤ)^2+2*n-8 := by
  rw [height_closed,if_neg (by omega),Nat.cast_sub (by nlinarith : 9 ≤ (n+1)^2)]
  push_cast;ring

theorem water_polynomial (n : ℕ) (hn : 4 ≤ n) :
    (leastWater n : ℤ) = 8*(n:ℤ)^2-30*n+28 := by
  rw [water_closed,if_neg (by omega)]
  have e : 4*(n-2)*(4*(n-2)+1) = 2*(2*(n-2)*(4*(n-2)+1)) := by ring
  rw [e,show ∀ k : ℕ,2*k/2=k by intro k;omega,Nat.cast_mul,Nat.cast_mul,
    Nat.cast_add,Nat.cast_mul,Nat.cast_sub (by omega)]
  push_cast;ring

open PowerSeries

private def back (a : ℕ → ℕ) (n j : ℕ) : ℤ := if j ≤ n then a (n-j) else 0

private lemma coeff_den (a : ℕ → ℕ) (n : ℕ) :
    coeff n (series a*(1-X)^3) = a n-3*back a n 1+3*back a n 2-back a n 3 := by
  have eq : series a*(1-X)^3 = series a-(series a*X^1+series a*X^1+series a*X^1)+
      (series a*X^2+series a*X^2+series a*X^2)-series a*X^3 := by ring
  rw [eq];simp only [map_add,map_sub,coeff_mul_X_pow',series,coeff_mk,back];ring

theorem height_recurrence (n : ℕ) (hn : 6 < n) :
    (highest n:ℤ) = 3*(highest (n-1):ℤ)-3*(highest (n-2):ℤ)+highest (n-3) := by
  rw [height_polynomial n (by omega),
    height_polynomial (n-1) (by omega),
    height_polynomial (n-2) (by omega),
    height_polynomial (n-3) (by omega)]
  push_cast [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_sub (by omega : 2 ≤ n),Nat.cast_sub (by omega : 3 ≤ n)];ring

theorem height_gf : series highest*(1-X)^3 = X^4*(16-21*X+7*X^2) := by
  have eq : (X^4*(16-21*X+7*X^2) : Series) = C (16:ℤ)*X^4-C (21:ℤ)*X^5+C (7:ℤ)*X^6 := by norm_num;ring
  rw [eq];ext n;rw [coeff_den];simp only [map_add,map_sub,coeff_C_mul,coeff_X_pow]
  by_cases hn : 6 < n
  · have hr := height_recurrence n hn
    simp [back,show 1 ≤ n by omega,show 2 ≤ n by omega,show 3 ≤ n by omega,
      show n ≠ 4 by omega,show n ≠ 5 by omega,show n ≠ 6 by omega,
      show 4 ≠ n by omega,show 5 ≠ n by omega,show 6 ≠ n by omega];linarith
  · interval_cases n <;> norm_num [back,height_closed]

theorem water_recurrence (n : ℕ) (hn : 6 < n) :
    (leastWater n:ℤ) = 3*(leastWater (n-1):ℤ)-3*(leastWater (n-2):ℤ)+leastWater (n-3) := by
  rw [water_polynomial n (by omega),
    water_polynomial (n-1) (by omega),
    water_polynomial (n-2) (by omega),
    water_polynomial (n-3) (by omega)]
  push_cast [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_sub (by omega : 2 ≤ n),Nat.cast_sub (by omega : 3 ≤ n)];ring

theorem water_gf : series leastWater*(1-X)^3 = 2*X^4*(18-15*X+5*X^2) := by
  have eq : (2*X^4*(18-15*X+5*X^2) : Series) = C (36:ℤ)*X^4-C (30:ℤ)*X^5+C (10:ℤ)*X^6 := by norm_num;ring
  rw [eq];ext n;rw [coeff_den];simp only [map_add,map_sub,coeff_C_mul,coeff_X_pow]
  by_cases hn : 6 < n
  · have hr := water_recurrence n hn
    simp [back,show 1 ≤ n by omega,show 2 ≤ n by omega,show 3 ≤ n by omega,
      show n ≠ 4 by omega,show n ≠ 5 by omega,show n ≠ 6 by omega,
      show 4 ≠ n by omega,show 5 ≠ n by omega,show 6 ≠ n by omega];linarith
  · interval_cases n <;> norm_num [back,water_closed]

theorem water_recurrence_counterexample :
    leastWater 4 = 36 ∧
    (leastWater 4:ℤ) ≠ 3*(leastWater 3:ℤ)-3*(leastWater 2:ℤ)+leastWater 1 := by
  norm_num [water_closed]

theorem water_printed_range_false :
    ¬ (∀ n : ℕ, 2 < n → (leastWater n:ℤ) =
      3*(leastWater (n-1):ℤ)-3*(leastWater (n-2):ℤ)+leastWater (n-3)) := by
  intro h;exact water_recurrence_counterexample.2 (h 4 (by decide))

end OMA.S_oeis_a286429

open OMA.S_oeis_a286429 in
theorem OMA.solution : type_of% @OMA.S_oeis_a286429.main :=
  ⟨height_polynomial,height_recurrence,height_gf⟩
