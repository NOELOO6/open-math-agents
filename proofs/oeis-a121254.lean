import OMAStatements.S_oeis_a121254

namespace OMA.S_oeis_a121254

open Finset

theorem outgoing_iff (i j : Rail) : j∈outgoing i ↔ ∃ r,valid i j r := by
  revert i j;unfold valid;decide

private abbrev Table := Pair → Pair → Degree → ℤ

private def step (L : List (Pair × ℕ)) (f : Table) (j : Pair) (k : Degree) : ℤ :=
  (L.map fun u => if h : u.2≤k.val then f u.1 j ⟨k.val-u.2,by omega⟩ else 0).sum

private def paths : ℕ → Table
  | 0 => fun i j k => if i=j ∧ k.val=0 then 1 else 0
  | n+1 => fun i j k => step (unitSteps i) (paths n) j k

private lemma count_shift (L : List (Pair × ℕ)) (w : ℕ) (j : Pair) (d : ℕ) :
    (L.map (fun v => (v.1,w+v.2))).count (j,d)=if w≤d then L.count (j,d-w) else 0 := by
  induction L with
  | nil => simp
  | cons v l ih =>
    rw [List.map_cons,List.count_cons,List.count_cons,ih]
    rcases v with ⟨a,b⟩
    by_cases h : w≤d
    · rw [if_pos h,if_pos h]
      have e : ((a,w+b)=(j,d)) ↔ ((a,b)=(j,d-w)) := by simp;omega
      simp [beq_iff_eq,e]
    · have e : (a,w+b)≠(j,d) := by intro eq;have := congrArg Prod.snd eq;dsimp at this;omega
      simp [h,beq_iff_eq,e]

private lemma count_flat (L : List (Pair × ℕ)) (f : Pair → List (Pair × ℕ)) (j : Pair) (k : Degree) :
    ((L.flatMap fun u => (f u.1).map fun v => (v.1,u.2+v.2)).count (j,k.val):ℤ)=
      step L (fun i j k => ((f i).count (j,k.val):ℤ)) j k := by
  induction L with
  | nil => simp [step]
  | cons u l ih =>
    simp only [List.flatMap_cons,List.count_append,Nat.cast_add,ih,step,List.map_cons,List.sum_cons,
      count_shift];split <;> simp_all

private theorem paths_count (n : ℕ) (i j : Pair) (k : Degree) :
    paths n i j k=((walks n i).count (j,k.val):ℤ) := by
  induction n generalizing i j k with
  | zero => simp [walks,paths,List.count_cons,beq_iff_eq,eq_comm (a:=(j,k.val)),
      eq_comm (a:=k.val)]
  | succ n ih =>
    have e : paths n=(fun i j k => ((walks n i).count (j,k.val):ℤ)) := funext fun i => funext fun j => funext fun k => ih i j k
    rw [walks,count_flat,paths,e]

theorem long_rail (l c r : Bool) :
    (l.toNat+c.toNat=1 ∧ c.toNat+r.toNat=1) ↔ (c= !l ∧ r=l) := by
  revert l c r;decide

theorem unique_rung (i j : Rail) (b : Bool) :
    valid i j b ↔ j∈outgoing i ∧ b=rung i j := by
  revert i j b;unfold valid;decide

theorem rail_distance (a b : Bool) :
    (a != b).toNat+(!a != !b).toNat+(a != b).toNat=3*(a != b).toNat := by
  revert a b;decide

private def getD {α : Type} (fallback : α) : List α → ℕ → α
  | [],_ => fallback
  | a::_,0 => a
  | _::l,k+1 => getD fallback l k

private def vectors : List (List (List ℤ)) := [
  [[],[0,0,0,0,0,0,0,0,0,2],[0,0,0,0,0,0,0,0,0,3],[0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,2],[0,0,0,0,0,0,0,0,5],[0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,3]],
  [[0,0,0,0,0,0,1],[0,0,0,0,0,0,1,0,1],[0,0,0,0,0,0,2,0,0,0,2],[0,0,0,0,0,0,5,0,0,0,6],[0,0,0,0,0,0,13,0,0,0,16],[0,0,0,0,0,0,34,0,0,0,42],[0,0,0,0,0,0,89,0,0,0,110],[0,0,0,0,0,0,233,0,0,0,288]],
  [[0,0,0,0,0,0,610,0,0,0,754],[0,0,0,0,0,1],[0,0,0,0,0,1,0,0,0,1],[0,0,0,0,0,2,0,0,0,1],[0,0,0,0,0,3,0,0,0,2],[0,0,0,0,0,5,0,0,0,3],[0,0,0,0,0,8,0,0,0,5],[0,0,0,0,0,13,0,0,0,8]],
  [[0,0,0,0,0,21,0,0,0,13],[0,0,0,0,0,34,0,0,0,21],[0,0,0,0,0,55,0,0,0,34],[0,0,0,0,0,89,0,0,0,55],[0,0,0,0,0,144,0,0,0,89],[0,0,0,0,0,233,0,0,0,144],[0,0,0,0,0,377,0,0,0,233],[0,0,0,0,0,610,0,0,0,377]],
  [[0,0,0,0,0,987,0,0,0,610],[0,0,0,0,1],[0,0,0,0,1,0,0,0,1],[0,0,0,0,2],[0,0,0,1],[0,1],[0,1,0,0,0,1],[0,2,0,0,0,1,0,2,0,1]],
  [[0,3,0,0,0,2,0,4,0,1],[0,5,0,0,0,3,0,10,0,2],[0,8,0,0,0,5,0,20,0,3],[0,13,0,0,0,8,0,40,0,5],[0,21,0,0,0,13,0,76,0,8],[0,34,0,0,0,21,0,142,0,13],[0,55,0,0,0,34,0,260,0,21],[0,89,0,0,0,55,0,470,0,34]],
  [[0,144,0,0,0,89,0,840,0,55],[0,233,0,0,0,144,0,1488,0,89],[0,377,0,0,0,233,0,2616,0,144],[0,610,0,0,0,377,0,4570,0,233],[0,987,0,0,0,610,0,7940,0,377],[1],[2,0,0,0,0,0,2],[3,0,0,0,0,0,4,0,0,0,2]],
  [[5,0,0,0,0,0,10,0,0,0,4],[8,0,0,0,0,0,20,0,0,0,10],[13,0,0,0,0,0,40,0,0,0,20],[21,0,0,0,0,0,76,0,0,0,40],[34,0,0,0,0,0,142,0,0,0,76],[55,0,0,0,0,0,260,0,0,0,142],[89,0,0,0,0,0,470,0,0,0,260],[144,0,0,0,0,0,840,0,0,0,470]],
  [[233,0,0,0,0,0,1488,0,0,0,840],[377,0,0,0,0,0,2616,0,0,0,1488],[610,0,0,0,0,0,4570,0,0,0,2616],[987,0,0,0,0,0,7940,0,0,0,4570],[1597,0,0,0,0,0,13730,0,0,0,7940]]]

private def tables : List (List (List ℕ)) := [
  [
    [53],
    [0,53],
    [0,0,53],
    [0,0,0,53],
    [0,0,0,0,53],
    [0,0,0,0,0,53],
    [0,0,0,0,0,0,53],
    [0,0,0,0,0,0,0,53],
    [0,0,0,0,0,0,0,0,53],
    [0,0,0,0,0,0,0,0,0,53],
    [0,0,0,0,0,0,0,0,0,0,53],
    [0,0,0,0,0,0,0,0,0,0,0,53],
    [0,0,0,0,0,0,0,0,0,0,0,0,53],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,53],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,53],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,53]
  ],
  [
    [54,0,0,18,0,0,0,0,0,0,0,0,18,0,0,53],
    [0,34,0,0,0,0,0,0,0,0,0,0,0,17],
    [0,0,35,0,0,0,0,0,0,0,0,0,0,0,17],
    [38,0,0,9,0,0,0,0,0,0,0,0,8,0,0,37],
    [0,0,0,0,34,0,0,17],
    [0,0,0,0,0,53],
    [0,0,0,0,0,0,3],
    [0,0,0,0,6,0,0,33],
    [0,0,0,0,0,0,0,0,35,0,0,17],
    [0,0,0,0,0,0,0,0,0,3],
    [0,0,0,0,0,0,0,0,0,0,53],
    [0,0,0,0,0,0,0,0,36,0,0,33],
    [38,0,0,8,0,0,0,0,0,0,0,0,9,0,0,37],
    [0,6,0,0,0,0,0,0,0,0,0,0,0,33],
    [0,0,36,0,0,0,0,0,0,0,0,0,0,0,33],
    [53,0,0,17,0,0,0,0,0,0,0,0,17,0,0,53]
  ],
  [
    [56,0,0,20,0,0,0,0,0,0,0,0,20,0,0,55],
    [0,3,0,0,0,0,0,0,0,0,0,0,0,1],
    [0,0,5,0,0,0,0,0,0,0,0,0,0,0,2],
    [40,0,0,10,0,0,0,0,0,0,0,0,10,0,0,39],
    [0,0,0,0,3,0,0,1],
    [0,0,0,0,0,53],
    [],
    [0,0,0,0,0,0,0,3],
    [0,0,0,0,0,0,0,0,5,0,0,2],
    [],
    [0,0,0,0,0,0,0,0,0,0,53],
    [0,0,0,0,0,0,0,0,7,0,0,4],
    [40,0,0,10,0,0,0,0,0,0,0,0,10,0,0,39],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,3],
    [0,0,7,0,0,0,0,0,0,0,0,0,0,0,4],
    [55,0,0,19,0,0,0,0,0,0,0,0,19,0,0,54]
  ],
  [
    [58,0,0,22,0,0,0,0,0,0,0,0,22,0,0,57],
    [],
    [],
    [42,0,0,11,0,0,0,0,0,0,0,0,11,0,0,41],
    [],
    [0,0,0,0,0,53],
    [],
    [],
    [],
    [],
    [0,0,0,0,0,0,0,0,0,0,53],
    [],
    [42,0,0,11,0,0,0,0,0,0,0,0,11,0,0,41],
    [],
    [],
    [57,0,0,21,0,0,0,0,0,0,0,0,21,0,0,56]
  ],
  [
    [60,0,0,24,0,0,0,0,0,0,0,0,24,0,0,59],
    [],
    [],
    [44,0,0,12,0,0,0,0,0,0,0,0,12,0,0,43],
    [],
    [0,0,0,0,0,53],
    [],
    [],
    [],
    [],
    [0,0,0,0,0,0,0,0,0,0,53],
    [],
    [44,0,0,12,0,0,0,0,0,0,0,0,12,0,0,43],
    [],
    [],
    [59,0,0,23,0,0,0,0,0,0,0,0,23,0,0,58]
  ],
  [
    [62,0,0,26,0,0,0,0,0,0,0,0,26,0,0,61],
    [],
    [],
    [46,0,0,13,0,0,0,0,0,0,0,0,13,0,0,45],
    [],
    [0,0,0,0,0,53],
    [],
    [],
    [],
    [],
    [0,0,0,0,0,0,0,0,0,0,53],
    [],
    [46,0,0,13,0,0,0,0,0,0,0,0,13,0,0,45],
    [],
    [],
    [61,0,0,25,0,0,0,0,0,0,0,0,25,0,0,60]
  ],
  [
    [64,0,0,28,0,0,0,0,0,0,0,0,28,0,0,63],
    [],
    [],
    [48,0,0,14,0,0,0,0,0,0,0,0,14,0,0,47],
    [],
    [0,0,0,0,0,53],
    [],
    [],
    [],
    [],
    [0,0,0,0,0,0,0,0,0,0,53],
    [],
    [48,0,0,14,0,0,0,0,0,0,0,0,14,0,0,47],
    [],
    [],
    [63,0,0,27,0,0,0,0,0,0,0,0,27,0,0,62]
  ],
  [
    [66,0,0,30,0,0,0,0,0,0,0,0,30,0,0,65],
    [],
    [],
    [50,0,0,15,0,0,0,0,0,0,0,0,15,0,0,49],
    [],
    [0,0,0,0,0,53],
    [],
    [],
    [],
    [],
    [0,0,0,0,0,0,0,0,0,0,53],
    [],
    [50,0,0,15,0,0,0,0,0,0,0,0,15,0,0,49],
    [],
    [],
    [65,0,0,29,0,0,0,0,0,0,0,0,29,0,0,64]
  ],
  [
    [68,0,0,32,0,0,0,0,0,0,0,0,32,0,0,67],
    [],
    [],
    [52,0,0,16,0,0,0,0,0,0,0,0,16,0,0,51],
    [],
    [0,0,0,0,0,53],
    [],
    [],
    [],
    [],
    [0,0,0,0,0,0,0,0,0,0,53],
    [],
    [52,0,0,16,0,0,0,0,0,0,0,0,16,0,0,51],
    [],
    [],
    [67,0,0,31,0,0,0,0,0,0,0,0,31,0,0,66]
  ]
]

private def vector (n i j : ℕ) : List ℤ :=
  let id := getD 0 (getD [] (getD [] tables n) i) j
  getD [] (getD [] vectors (id/8)) (id%8)

private def raw (n i j k : ℕ) : ℤ := getD 0 (vector n i j) k

private def snapshot (n : ℕ) (i j : Pair) (k : Degree) : ℤ := raw n i.val j.val k.val

private def transitions (i : ℕ) : List (ℕ × ℕ) := match i with
  | 0 => [(0,0),(3,5),(12,5),(15,0),(0,6),(12,9),(0,6),(3,9),(0,0)]
  | 1 => [(1,8),(13,5),(1,4)]
  | 2 => [(2,4),(14,5),(2,4)]
  | 3 => [(0,1),(3,6),(12,6),(15,1),(0,5),(3,8)]
  | 4 => [(4,8),(7,5),(4,4)]
  | 5 => [(5,0)]
  | 6 => [(6,8)]
  | 7 => [(4,7),(7,4)]
  | 8 => [(8,4),(11,5),(8,4)]
  | 9 => [(9,8)]
  | 10 => [(10,0)]
  | 11 => [(8,3),(11,4)]
  | 12 => [(0,1),(3,6),(12,6),(15,1),(0,5),(12,8)]
  | 13 => [(1,7),(13,4)]
  | 14 => [(2,3),(14,4)]
  | 15 => [(0,0),(3,5),(12,5),(15,0)]
  | _ => []

private theorem transitions_correct (i : Pair) :
    transitions i.val=(unitSteps i).map (fun u => (u.1.val,u.2)) := by revert i;decide

private def rawStep (n i j k : ℕ) : ℤ :=
  ((transitions i).map (fun u => if u.2≤k then raw n u.1 j (k-u.2) else 0)).sum

private lemma rawStep_eq (n : ℕ) (i j : Pair) (k : Degree) :
    rawStep n i.val j.val k.val=step (unitSteps i) (snapshot n) j k := by
  simp only [rawStep,transitions_correct,List.map_map,step];rfl

private def box (p : ℕ → ℕ → ℕ → Bool) : Bool :=
  (List.range 16).all fun i => (List.range 16).all fun j => (List.range 11).all fun k => p i j k

private theorem box_elim (p : ℕ → ℕ → ℕ → Bool) (h : box p=true) (i j : Pair) (k : Degree) :
    p i.val j.val k.val=true := by
  simp only [box,List.all_eq_true,List.mem_range] at h
  exact h i.val i.isLt j.val j.isLt k.val k.isLt

set_option maxHeartbeats 3000000 in

set_option maxRecDepth 12000 in
private theorem check0 : ∀ (i j : Pair) (k : Degree),snapshot 0 i j k=paths 0 i j k := by
  let p (i j k : ℕ) := raw 0 i j k == (if i=j ∧ k=0 then 1 else 0 : ℤ)
  have h : box p=true := by rfl
  intro i j k
  have e := beq_iff_eq.mp (box_elim _ h i j k)
  change raw 0 i.val j.val k.val=(if i.val=j.val ∧ k.val=0 then 1 else 0) at e
  change raw 0 i.val j.val k.val=(if i=j ∧ k.val=0 then 1 else 0)
  simpa only [Fin.ext_iff] using e

private def sumPolys (l : List (ℕ × List ℤ)) (k : ℕ) : ℤ :=
  (l.map fun u => if u.1≤k then getD 0 u.2 (k-u.1) else 0).sum

private def inputs (n i j : ℕ) := (transitions i).map fun u => (u.2,vector n u.1 j)

private lemma sumPolys_inputs (n i j k : ℕ) : sumPolys (inputs n i j) k=rawStep n i j k := by
  simp only [sumPolys,inputs,List.map_map,rawStep,raw];rfl

private def compareRow (v : List ℤ) (l : List (ℕ × List ℤ)) : Bool :=
  if v.isEmpty && l.all (fun z => z.2.isEmpty) then true else
  (List.range 11).all fun k => getD 0 v k == sumPolys l k

private lemma sumPolys_nil (l : List (ℕ × List ℤ)) (h : ∀ u∈l,u.2=[]) (k : ℕ) :
    sumPolys l k=0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ha := h a (by simp)
    have ht := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    simp only [sumPolys,List.map_cons,List.sum_cons,ha,getD] at ht ⊢
    split <;> simp [ht]

private lemma compareRow_sound (v : List ℤ) (l : List (ℕ × List ℤ)) (h : compareRow v l=true)
    (k : Degree) : getD 0 v k.val=sumPolys l k.val := by
  unfold compareRow at h;split at h
  · rename_i hz
    have hv := Bool.and_eq_true_iff.mp hz
    have h0 := List.isEmpty_iff.mp hv.1
    have h1 := List.all_eq_true.mp hv.2
    rw [h0];exact (sumPolys_nil l (fun z hz => List.isEmpty_iff.mp (h1 z hz)) k.val).symm
  · exact beq_iff_eq.mp (List.all_eq_true.mp h _ (List.mem_range.mpr k.isLt))

private def compareStep (n : ℕ) : Bool :=
  (List.range 16).all fun i => (List.range 16).all fun j =>
    compareRow (vector (n+1) i j) (inputs n i j)

set_option maxHeartbeats 3000000 in

set_option maxRecDepth 12000 in
private theorem tested0 : compareStep 0=true := by rfl

set_option maxHeartbeats 3000000 in

set_option maxRecDepth 12000 in
private theorem tested1 : compareStep 1=true := by rfl

set_option maxHeartbeats 3000000 in

set_option maxRecDepth 12000 in
private theorem tested2 : compareStep 2=true := by rfl

set_option maxHeartbeats 3000000 in

set_option maxRecDepth 12000 in
private theorem tested3 : compareStep 3=true := by rfl

set_option maxHeartbeats 3000000 in

set_option maxRecDepth 12000 in
private theorem tested4 : compareStep 4=true := by rfl

set_option maxHeartbeats 3000000 in

set_option maxRecDepth 12000 in
private theorem tested5 : compareStep 5=true := by rfl

set_option maxHeartbeats 3000000 in

set_option maxRecDepth 12000 in
private theorem tested6 : compareStep 6=true := by rfl

set_option maxHeartbeats 3000000 in

set_option maxRecDepth 12000 in
private theorem tested7 : compareStep 7=true := by rfl

private theorem snapshot_correct (n : ℕ) (hn : n≤8) : snapshot n=paths n := by
  induction n with
  | zero => exact funext fun i => funext fun j => funext fun k => check0 i j k
  | succ n ih =>
    have he := ih (by omega)
    have test : compareStep n=true := by
      have upper : n≤7 := by omega
      interval_cases n
      · exact tested0
      · exact tested1
      · exact tested2
      · exact tested3
      · exact tested4
      · exact tested5
      · exact tested6
      · exact tested7
    funext i j k
    change snapshot (n+1) i j k=step (unitSteps i) (paths n) j k
    rw [←he,←rawStep_eq]
    simp only [compareStep,List.all_eq_true,List.mem_range] at test
    exact (compareRow_sound _ _ (test _ i.isLt _ j.isLt) k).trans (sumPolys_inputs ..)

private def residual (f : ℕ → ℤ) (n : ℕ) : ℤ :=
  f (n+5)-7*f (n+4)+17*f (n+3)-17*f (n+2)+7*f (n+1)-f n

private def residualTest (i j k : ℕ) := residual (fun n => raw n i j k) 3 == 0

private def residualRow (i : ℕ) := (List.range 16).all fun j => (List.range 11).all fun k => residualTest i j k

set_option maxRecDepth 12000 in
private theorem residualRow0 : residualRow 0=true := by rfl

set_option maxRecDepth 12000 in
private theorem residualRow1 : residualRow 1=true := by rfl

set_option maxRecDepth 12000 in
private theorem residualRow2 : residualRow 2=true := by rfl

set_option maxRecDepth 12000 in
private theorem residualRow3 : residualRow 3=true := by rfl

set_option maxRecDepth 12000 in
private theorem residualRow4 : residualRow 4=true := by rfl

set_option maxRecDepth 12000 in
private theorem residualRow5 : residualRow 5=true := by rfl

set_option maxRecDepth 12000 in
private theorem residualRow6 : residualRow 6=true := by rfl

set_option maxRecDepth 12000 in
private theorem residualRow7 : residualRow 7=true := by rfl

set_option maxRecDepth 12000 in
private theorem residualRow8 : residualRow 8=true := by rfl

set_option maxRecDepth 12000 in
private theorem residualRow9 : residualRow 9=true := by rfl

set_option maxRecDepth 12000 in
private theorem residualRow10 : residualRow 10=true := by rfl

set_option maxRecDepth 12000 in
private theorem residualRow11 : residualRow 11=true := by rfl

set_option maxRecDepth 12000 in
private theorem residualRow12 : residualRow 12=true := by rfl

set_option maxRecDepth 12000 in
private theorem residualRow13 : residualRow 13=true := by rfl

set_option maxRecDepth 12000 in
private theorem residualRow14 : residualRow 14=true := by rfl

set_option maxRecDepth 12000 in
private theorem residualRow15 : residualRow 15=true := by rfl

private theorem residual_valid (i : Pair) : residualRow i.val=true := by
  have h := i.isLt
  generalize i.val=m at *
  interval_cases m
  · exact residualRow0
  · exact residualRow1
  · exact residualRow2
  · exact residualRow3
  · exact residualRow4
  · exact residualRow5
  · exact residualRow6
  · exact residualRow7
  · exact residualRow8
  · exact residualRow9
  · exact residualRow10
  · exact residualRow11
  · exact residualRow12
  · exact residualRow13
  · exact residualRow14
  · exact residualRow15

set_option maxHeartbeats 3000000 in

private theorem base_certificate (i j : Pair) (k : Degree) :
    residual (fun n => paths n i j k) 3=0 := by
  have h := residual_valid i
  simp only [residualRow,List.all_eq_true,List.mem_range] at h
  have e : residual (fun n => snapshot n i j k) 3=0 := beq_iff_eq.mp (h j.val j.isLt k.val k.isLt)
  norm_num [residual] at e ⊢
  simpa only [snapshot_correct 3 (by decide), snapshot_correct 4 (by decide), snapshot_correct 5 (by decide), snapshot_correct 6 (by decide), snapshot_correct 7 (by decide), snapshot_correct 8 (by decide)] using e

private lemma step_zero (L : List (Pair × ℕ)) (f : ℕ → Table) (j : Pair) (k : Degree) (n : ℕ)
    (h : ∀ i j k,residual (fun m => f m i j k) n=0) :
    residual (fun m => step L (f m) j k) n=0 := by
  induction L with
  | nil => simp [residual,step]
  | cons u l ih =>
    simp only [residual,step,List.map_cons,List.sum_cons] at ih ⊢
    by_cases hw : u.2≤k.val
    · simp only [dif_pos hw]
      have he := h u.1 j ⟨k.val-u.2,by omega⟩
      unfold residual at he;linear_combination he+ih
    · simpa only [dif_neg hw,zero_add] using ih

private theorem kernel_recurrence (n : ℕ) (i j : Pair) (k : Degree) :
    residual (fun m => paths m i j k) (n+3)=0 := by
  induction n generalizing i j k with
  | zero => exact base_certificate i j k
  | succ n ih =>
    change residual (fun m => step (unitSteps i) (paths m) j k) (n+3)=0
    exact step_zero _ _ _ _ _ ih

private def trace (n : ℕ) (k : Degree) := ∑ i : Pair,paths n i i k

private theorem trace_eq (n : ℕ) (k : Degree) : trace n k=circuits n k.val := by
  simp only [trace,circuits,paths_count]

private lemma trace_recurrence (n : ℕ) (k : Degree) :
    residual (fun m => trace m k) (n+3)=0 := by
  simp only [residual,trace,mul_sum,←sum_sub_distrib,←sum_add_distrib]
  exact sum_eq_zero (fun i _ => kernel_recurrence n i i k)

private lemma residual_diff (f : ℕ → ℤ) (n : ℕ) :
    residual f n=difference f (n+1)-difference f n := by
  unfold residual difference;ring

private lemma stable (f : ℕ → ℤ) (h : ∀ n,residual f (n+3)=0)
    (h0 : ∀ n : Fin 4,difference f n.val=0) (n : ℕ) : difference f n=0 := by
  by_cases hn : n<4
  · exact h0 ⟨n,hn⟩
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 3≤n by omega)
    clear hn
    induction j with
    | zero => exact h0 3
    | succ j ih =>
      have hh := h j;rw [residual_diff] at hh
      rw [show 3+(j+1)=j+3+1 by omega]
      have prev := ih
      simp only [Nat.add_comm 3 j] at prev
      omega

private def tableTrace (n : ℕ) (k : Degree) : ℤ := ∑ i : Pair,snapshot n i i k

private lemma tableTrace_eq (n : ℕ) (hn : n≤8) (k : Degree) : tableTrace n k=trace n k := by
  simp only [tableTrace,trace,snapshot_correct n hn]

private lemma small_difference (k : Degree) (hk : k=6 ∨ k=10) (n : Fin 4) :
    difference (fun m => trace m k) n.val=0 := by
  have c : ∀ n : Fin 4,difference (fun m => tableTrace m 6) n.val=0 ∧
        difference (fun m => tableTrace m 10) n.val=0 := by decide_cbv
  have h : difference (fun m => tableTrace m k) n.val=0 := by
    rcases hk with rfl|rfl;exact (c n).1;exact (c n).2
  unfold difference at h ⊢
  simpa only [tableTrace_eq _ (by omega : n.val+4≤8),tableTrace_eq _ (by omega : n.val+3≤8),
    tableTrace_eq _ (by omega : n.val+2≤8),tableTrace_eq _ (by omega : n.val+1≤8),
    tableTrace_eq _ (by omega : n.val≤8)] using h

theorem recurrence (n : ℕ) (k : Degree) (hk : k=6 ∨ k=10) :
    difference (fun m => circuits m k.val) n=0 := by
  have h := stable (fun m => trace m k) (fun n => trace_recurrence n k) (small_difference k hk) n
  simpa only [trace_eq] using h

private theorem initial (n : Fin 4) :
    circuits n 6=([0,4,16,60] : List ℤ).getD n 0 ∧
    circuits n 10=([0,0,8,36] : List ℤ).getD n 0 := by
  have h : ∀ n : Fin 4,tableTrace n 6=([0,4,16,60] : List ℤ).getD n 0 ∧
      tableTrace n 10=([0,0,8,36] : List ℤ).getD n 0 := by decide_cbv
  simpa only [tableTrace_eq _ (by omega : n.val≤8),trace_eq,show (6:Degree).val=6 by decide,show (10:Degree).val=10 by decide] using h n

private theorem fib_stride (r n : ℕ) : stride r (n+2)=3*stride r (n+1)-stride r n := by
  let t := 2*n+r
  have fib (m : ℕ) : (Nat.fib (m+2):ℤ)=Nat.fib m+Nat.fib (m+1) := by exact_mod_cast Nat.fib_add_two
  change (Nat.fib (2*(n+2)+r):ℤ)=3*Nat.fib (2*(n+1)+r)-Nat.fib t
  rw [show 2*(n+2)+r=t+4 by dsimp [t];omega,show 2*(n+1)+r=t+2 by dsimp [t];omega]
  linear_combination fib (t+2)+fib (t+1)-fib t

private theorem formula_rec (r : ℕ) (hr : r=0 ∨ r=1) (n : ℕ) : difference (formula r) n=0 := by
  cases n with
  | zero => rcases hr with rfl|rfl <;> decide
  | succ n =>
    unfold difference
    change 4*((n+4:ℕ)+1:ℤ)*stride r (n+4)-6*(4*((n+3:ℕ)+1:ℤ)*stride r (n+3))+
      11*(4*((n+2:ℕ)+1:ℤ)*stride r (n+2))-6*(4*((n+1:ℕ)+1:ℤ)*stride r (n+1))+
      4*(n+1:ℤ)*stride r n=0
    rw [fib_stride r (n+2),fib_stride r (n+1),fib_stride r n]
    push_cast;ring

private theorem unique_rec {f g : ℕ → ℤ} (hf : ∀ n,difference f n=0) (hg : ∀ n,difference g n=0)
    (init : ∀ i : Fin 4,f i=g i) : f=g := by
  funext n;induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n<4
    · exact init ⟨n,h⟩
    · let k := n-4
      have e : k+4=n := by dsimp [k];omega
      have h1 := hf k;have h2 := hg k
      simp only [difference,e,ih k (by omega),ih (k+1) (by omega),ih (k+2) (by omega),
        ih (k+3) (by omega)] at h1 h2
      omega

theorem closed_forms :
    (fun n => circuits n 6)=formula 1 ∧ (fun n => circuits n 10)=formula 0 := by
  constructor
  · have rc (n : ℕ) : difference (fun m => circuits m 6) n=0 := by simpa only [show (6:Degree).val=6 by decide] using recurrence n 6 (Or.inl rfl)
    apply unique_rec rc (formula_rec 1 (Or.inr rfl))
    intro i;rw [(initial i).1]
    have : ∀ i : Fin 4,([0,4,16,60] : List ℤ).getD i 0=formula 1 i := by decide
    exact this i
  · have rc (n : ℕ) : difference (fun m => circuits m 10) n=0 := by simpa only [show (10:Degree).val=10 by decide] using recurrence n 10 (Or.inr rfl)
    apply unique_rec rc (formula_rec 0 (Or.inl rfl))
    intro i;rw [(initial i).2]
    have : ∀ i : Fin 4,([0,0,8,36] : List ℤ).getD i 0=formula 0 i := by decide
    exact this i

private lemma binomial_fib (n r : ℕ) :
    ∑ k∈range (n+1),n.choose k*Nat.fib (k+r)=Nat.fib (2*n+r) := by
  induction n generalizing r with
  | zero => simp
  | succ n ih =>
    have step := Finset.sum_choose_succ_mul (fun k _ => Nat.fib (k+r)) n
    simp only [Nat.cast_id] at step
    rw [step]
    simp only [show ∀ k:ℕ,k+1+r=k+(r+1) by omega,ih]
    rw [show 2*(n+1)+r=(2*n+r)+2 by omega,Nat.fib_add_two]
    congr 2

theorem binomial_transform (n : ℕ) : circuits n 6=4*(weightedFib n:ℤ) := by
  rw [congrFun closed_forms.1 n]
  cases n with
  | zero => simp [weightedFib,formula]
  | succ n =>
    have h : weightedFib (n+1)=(n+1)*Nat.fib (2*n+1) := by
      unfold weightedFib;rw [sum_range_succ',←binomial_fib n 1,mul_sum]
      simp only [Nat.choose_zero_right,mul_zero,zero_mul,add_zero,←Nat.add_one_mul_choose_eq,Nat.mul_assoc]
    rw [h];simp [formula,stride];ring

open PowerSeries

private lemma gf_of (f : ℕ → ℤ) (rec : ∀ n,difference f n=0) :
    (PowerSeries.mk f)*(1-3*X+X^2)^2 =
      C (f 0)+C (f 1-6*f 0)*X^1+C (f 2-6*f 1+11*f 0)*X^2+
        C (f 3-6*f 2+11*f 1-6*f 0)*X^3 := by
  let g : S := PowerSeries.mk f
  change g*(1-3*X+X^2)^2=_
  rw [show g*(1-3*X+X^2)^2=g-C (6:ℤ)*(g*X^1)+C (11:ℤ)*(g*X^2)-
       C (6:ℤ)*(g*X^3)+g*X^4 by norm_num;ring]
  ext n
  simp only [map_add,map_sub,coeff_C_mul,coeff_mul_X_pow',coeff_X_pow,coeff_C,g,coeff_mk]
  by_cases h : n<4
  · interval_cases n <;> simp <;> ring
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 4≤n)
    rw [Nat.add_comm 4 k]
    simp only [if_pos (show 1≤k+4 by omega),if_pos (show 2≤k+4 by omega),
      if_pos (show 3≤k+4 by omega),if_pos (show 4≤k+4 by omega),
      if_neg (show k+4≠0 by omega),if_neg (show k+4-1≠0 by omega),
      if_neg (show k+4-2≠0 by omega),if_neg (show k+4-3≠0 by omega),
      show k+4-1=k+3 by omega,show k+4-2=k+2 by omega,show k+4-3=k+1 by omega,
      show k+4-4=k by omega]
    simp only [if_neg (show k+3≠0 by omega),if_neg (show k+2≠0 by omega),if_neg (show k+1≠0 by omega)]
    have e := rec k;unfold difference at e;linear_combination e

theorem generating_functions :
    series 6*(1-3*X+X^2)^2=4*X*(1-2*X+2*X^2) ∧
    series 10*(1-3*X+X^2)^2=4*X^2*(2-3*X) := by
  have h0 := initial 0;have h1 := initial 1;have h2 := initial 2;have h3 := initial 3
  norm_num [List.getD] at h0 h1 h2 h3
  have rc6 (n : ℕ) : difference (fun m => circuits m 6) n=0 := by simpa only [show (6:Degree).val=6 by decide] using recurrence n 6 (Or.inl rfl)
  have rc10 (n : ℕ) : difference (fun m => circuits m 10) n=0 := by simpa only [show (10:Degree).val=10 by decide] using recurrence n 10 (Or.inr rfl)
  constructor
  · rw [series,gf_of _ rc6,h0.1,h1.1,h2.1,h3.1]
    norm_num;ring
  · rw [series,gf_of _ rc10,h0.2,h1.2,h2.2,h3.2]
    norm_num;ring

end OMA.S_oeis_a121254

open OMA.S_oeis_a121254 in
theorem OMA.solution : type_of% @OMA.S_oeis_a121254.main :=
  ⟨fun n => by simpa only [show (6:Degree).val=6 by decide] using recurrence n 6 (Or.inl rfl),generating_functions.1,closed_forms.1,binomial_transform⟩
