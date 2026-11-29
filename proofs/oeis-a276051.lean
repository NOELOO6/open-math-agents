import OMAStatements.S_oeis_a276051

namespace OMA.S_oeis_a276051
open List


namespace Forest

@[simp] lemma roots_from (s : List Forest) : (fromRoots s).roots=s := by
  induction s with | nil => rfl | cons a t ih => simp [fromRoots,roots,ih]

@[simp] lemma from_roots (f : Forest) : fromRoots f.roots=f := by
  induction f with | nil => rfl | node t r _ hr => simp [fromRoots,roots,hr]

@[simp] lemma leaves_from (s : List Forest) : (fromRoots s).leaves=leafCount s := by
  induction s with
  | nil => rfl
  | cons a s ih => simp [leafCount,fromRoots,leaves,rootLeaf] at *;omega

lemma leafCount_roots (f : Forest) : leafCount f.roots=f.leaves := by rw [←leaves_from,from_roots]

@[simp] lemma leafCount_app (l r : List Forest) : leafCount (l++r)=leafCount l+leafCount r := by
  simp [leafCount]

@[simp] lemma size_from (s : List Forest) : (fromRoots s).size=weight s := by
  induction s with
  | nil => rfl
  | cons a s ih => simp [fromRoots,size,weight] at *;omega

lemma weight_roots (f : Forest) : weight f.roots=f.size := by rw [←size_from,from_roots]
@[simp] lemma weight_app (l r : List Forest) : weight (l++r)=weight l+weight r := by simp [weight]
@[simp] lemma from_nil_iff (s : List Forest) : fromRoots s=nil ↔ s=[] := by cases s <;> simp [fromRoots]

end Forest

open Forest


@[simp] lemma mem_cuts (c : Cut) (s : List Forest) : c ∈ cuts s ↔ c.parent=s := by
  induction s generalizing c with
  | nil => cases c with | mk l t r => cases l <;> simp [cuts,Cut.parent]
  | cons a s ih =>
    cases c with | mk l t r =>
      cases l with
      | nil => simp [cuts,Cut.parent,ih]
      | cons b l =>
        simp only [cuts,List.mem_cons,List.mem_map,ih,Cut.parent,List.cons_append,List.cons.injEq]
        constructor
        · rintro (h|⟨c,hc,hh⟩)
          · cases h
          · cases c; simp_all
        · rintro ⟨rfl,h⟩
          exact Or.inr ⟨⟨l,t,r⟩,h,rfl⟩

@[simp] lemma length_cuts (s : List Forest) : (cuts s).length=s.length := by
  induction s with | nil => rfl | cons t r ih => simp [cuts,ih]

lemma nodup_cuts (s : List Forest) : (cuts s).Nodup := by
  induction s with
  | nil => simp [cuts]
  | cons a s ih =>
    simp only [cuts,List.nodup_cons,List.mem_map,not_exists,not_and]
    constructor
    · intro c _ h;cases h
    · apply ih.map
      intro c d h;cases c;cases d;simp_all

lemma child_injective : Function.Injective Cut.child := by
  rintro ⟨l,t,r⟩ ⟨l',t',r'⟩ h
  simp only [Cut.child,List.cons.injEq] at h
  have hleft := congrArg Forest.roots h.1
  have hrev := congrArg List.reverse h.2
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.singleton_append,List.cons.injEq] at hrev
  have hright := congrArg Forest.roots hrev.1
  have hinside := congrArg Forest.fromRoots (List.reverse_inj.mp hrev.2)
  simp only [roots_from] at hleft hright
  simp only [from_roots] at hinside
  cases hleft;cases hright;cases hinside;rfl

lemma size_child (c : Cut) : weight c.child=weight c.parent+1 := by
  cases c with | mk l t r =>
    simp [Cut.child,Cut.parent,weight,←weight_roots t] <;> omega


lemma roots_ge_two (n : ℕ) {s : List Forest} (hs : s∈layouts (n+1)) :
    2 ≤ s.length := by
  simp only [layouts,List.mem_flatMap,List.mem_map] at hs
  obtain ⟨_,_,c,_,rfl⟩ := hs
  simp [Cut.child]

lemma nonempty_layout (n : ℕ) {s : List Forest} (hs : s∈layouts n) : s ≠ [] := by
  cases n with
  | zero => simp [layouts] at hs; simp [hs]
  | succ n => have := roots_ge_two n hs; intro h; simp [h] at this

lemma nodup_layouts (n : ℕ) : (layouts n).Nodup := by
  induction n with
  | zero => simp [layouts]
  | succ n ih =>
    rw [layouts,List.nodup_flatMap]
    constructor
    · intro s _;exact (nodup_cuts s).map child_injective
    · apply ih.imp
      intro s t h
      apply List.disjoint_left.mpr
      intro x hx hy
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hx
      obtain ⟨d,hd,hed⟩ := List.mem_map.mp hy
      have := child_injective hed
      subst d
      exact h ((mem_cuts c s).mp hc |>.symm.trans ((mem_cuts c t).mp hd))

lemma weight_layout (n : ℕ) {s : List Forest} (hs : s∈layouts n) : weight s=n+1 := by
  induction n generalizing s with
  | zero => simp [layouts] at hs;simp [hs,weight,Forest.size]
  | succ n ih =>
    simp only [layouts,List.mem_flatMap,List.mem_map] at hs
    obtain ⟨t,ht,c,hc,rfl⟩ := hs
    rw [size_child,(mem_cuts c t).mp hc,ih ht]

private def mass (f : α → ℤ) (s : List α) := (s.map f).sum

private lemma mass_congr {f g : α → ℤ} {s : List α} (h : ∀ x ∈ s, f x=g x) :
    mass f s=mass g s := by unfold mass;congr 1;exact List.map_congr_left h

private lemma mass_const (s : List α) (z : ℤ) : mass (fun _ => z) s=s.length*z := by
  simp [mass]

private lemma mass_add (f g : α → ℤ) (s : List α) :
    mass (fun x => f x+g x) s=mass f s+mass g s := by simp [mass,List.sum_map_add]

private lemma mass_sub (f g : α → ℤ) (s : List α) :
    mass (fun x => f x-g x) s=mass f s-mass g s := by
  induction s with | nil => simp [mass] | cons a s ih => simp [mass] at *;rw [ih];ring

private lemma mass_children (f : List Forest → ℤ) (n : ℕ) :
    mass f (layouts (n+1))=mass (fun s => mass (fun c => f c.child) (cuts s)) (layouts n) := by
  simp only [layouts,mass,List.map_flatMap,List.map_map,Function.comp_def]
  induction layouts n with
  | nil => rfl
  | cons a s ih => simp [ih]

private def emptyBit (s : List Forest) : ℤ := if s=[] then 1 else 0

private lemma tips (c : Cut) :
    (leafCount c.child:ℤ)=(leafCount c.parent:ℤ)-(c.middle.rootLeaf:ℤ)
      +emptyBit c.left+emptyBit c.right := by
  cases c with | mk l t r =>
    have hc (v : Forest) (s : List Forest) : leafCount (v::s)=v.leaves+v.rootLeaf+leafCount s := rfl
    simp only [Cut.child,Cut.parent,hc,leafCount_app,leaves_from,leafCount_roots,
      show leafCount []=0 by rfl,add_zero]
    have hz (x : List Forest) : ((fromRoots x).rootLeaf:ℤ)=emptyBit x := by
      simp [rootLeaf,emptyBit]
    push_cast;rw [hz,hz];ring

private lemma first_child (c : Cut) : (firstShort c.child:ℤ)=emptyBit c.left := by
  simp [Cut.child,Forest.firstShort,Forest.rootLeaf,emptyBit]
private lemma last_child (c : Cut) : (lastShort c.child:ℤ)=emptyBit c.right := by
  simp [Cut.child,Forest.lastShort,Forest.firstShort,Forest.rootLeaf,emptyBit]

private lemma sum_left (s : List Forest) :
    mass (fun c => emptyBit c.left) (cuts s)=if s=[] then 0 else 1 := by
  cases s with
  | nil => simp [cuts,mass]
  | cons t s => simp [cuts,mass,emptyBit,List.map_map,Function.comp_def]

private lemma sum_right (s : List Forest) :
    mass (fun c => emptyBit c.right) (cuts s)=if s=[] then 0 else 1 := by
  induction s with
  | nil => simp [cuts,mass]
  | cons t s ih =>
    simp only [mass,emptyBit] at ih
    simp [cuts,mass,List.map_map,Function.comp_def,emptyBit,ih]
    split_ifs <;> simp_all

private lemma sum_middle (s : List Forest) :
    mass (fun c => (c.middle.rootLeaf:ℤ)) (cuts s)=shortRoots s := by
  induction s with
  | nil => simp [cuts,mass,Forest.shortRoots]
  | cons t s ih =>
    simp only [mass,Forest.shortRoots] at *
    simp [cuts,List.map_map,Function.comp_def,ih]

private lemma parent_sum (s : List Forest) (hs : s ≠ []) :
    mass (fun c => (leafCount c.child:ℤ)) (cuts s)=
      (s.length:ℤ)*leafCount s-(shortRoots s:ℤ)+2 := by
  rw [mass_congr (g:=fun c => (((leafCount s:ℤ)-(c.middle.rootLeaf:ℤ))+emptyBit c.left)+emptyBit c.right)
    (by intro c hc;rw [tips,(mem_cuts c s).mp hc]),mass_add,mass_add,mass_sub,mass_const,
    length_cuts,sum_middle,sum_left,sum_right,if_neg hs]
  ring

private lemma root_split (s : List Forest) (hs : 2 ≤ s.length) :
    shortRoots s = internalShort s+firstShort s+lastShort s := by
  cases s with
  | nil => simp at hs
  | cons t s =>
    induction s using List.reverseRecOn with
    | nil => simp at hs
    | append_singleton s a _ =>
      simp [Forest.shortRoots,Forest.internalShort,Forest.firstShort,Forest.lastShort];omega

private lemma endpoints_total (n : ℕ) :
    mass (fun s => (firstShort s:ℤ)+(lastShort s:ℤ)) (layouts (n+1))=
      2*(layouts n).length := by
  rw [mass_children]
  calc _=mass (fun _ => 2) (layouts n) := by
           apply mass_congr
           intro s hs
           change mass (fun c => (firstShort c.child:ℤ)+(lastShort c.child:ℤ)) (cuts s)=2
           rw [mass_add,mass_congr (g:=fun c => emptyBit c.left) (by intros;apply first_child),
             mass_congr (s:=cuts s) (f:=fun c : Cut => (lastShort c.child:ℤ)) (g:=fun c => emptyBit c.right)
               (by intros;apply last_child),sum_left,sum_right,if_neg (nonempty_layout n hs)]
           norm_num
       _=_ := by rw [mass_const];ring


theorem ford_recurrence (n : ℕ) (hn : 2 ≤ n) :
    (H (n+1):ℤ) =
      ((layouts (n-1)).map (fun s => (s.length:ℤ)*leafCount s-internalShort s)).sum
        +2*M n-2*M (n-1) := by
  obtain ⟨k,rfl⟩ : ∃ k,n=k+2 := ⟨n-2,by omega⟩
  change (↑(((layouts (k+2)).map leafCount).sum):ℤ)=_
  have liftSum (s : List (List Forest)) :
      (↑((s.map leafCount).sum):ℤ)=mass (fun t => (leafCount t:ℤ)) s := by
    induction s with | nil => simp [mass] | cons t s ih => simp [mass] at *;exact ih
  rw [liftSum,mass_children (n:=k+1)]
  let f := fun s : List Forest => (s.length:ℤ)*leafCount s-internalShort s
  let g := fun s : List Forest => (firstShort s:ℤ)+(lastShort s:ℤ)
  change _=mass f (layouts (k+1))+2*(layouts (k+1)).length-2*(layouts k).length
  rw [mass_congr (g:=fun s => f s-g s+2) (by
    intro s hs;rw [parent_sum s (nonempty_layout _ hs),root_split s (roots_ge_two _ hs)]
    dsimp [f,g];push_cast;ring),mass_add,mass_sub,mass_const]
  have he : mass g (layouts (k+1))=2*(layouts k).length := endpoints_total k
  rw [he];ring


private lemma top_bounds {f : Forest} {o x y : ℕ} (h : (x,y)∈topEdges f o) :
    o ≤ x ∧ x < y ∧ y < o+2*f.size := by
  induction f generalizing x y o with
  | nil => exact False.elim h
  | node t r iht ihr =>
    simp only [topEdges,Set.mem_union,Set.mem_singleton_iff,Prod.mk.injEq] at h
    simp only [Forest.size]
    rcases h with ((⟨rfl,rfl⟩|h)|h)
    · omega
    · have := iht h;omega
    · have := ihr h;omega

private lemma edges_append (s t : List Forest) (o : ℕ) :
    edges (s++t) o=edges s o ∪ edges t (o+2*weight s) := by
  induction s generalizing o with
  | nil => simp [edges,fromRoots,topEdges,weight]
  | cons a s ih =>
    change ({(o,o+2*a.size+1)} ∪ topEdges a (o+1) ∪ edges (s++t) (o+2*a.size+2))=_
    rw [ih]
    have h : weight (a::s)=a.size+1+weight s := rfl
    simp only [h,edges,fromRoots,topEdges,Set.union_assoc]
    rw [show o+2*a.size+2+2*weight s=o+2*(a.size+1+weight s) by omega]


private lemma path_map {A B : Set (ℕ × ℕ)} {f : ℕ → ℕ} {x y : ℕ}
    (h : ∀ a b, (a,b)∈A → Path B (f a) (f b)) (p : Path A x y) : Path B (f x) (f y) := by
  induction p with
  | rel a b he => exact h a b he
  | refl a => exact .refl _
  | symm a b _ ih => exact .symm _ _ ih
  | trans a b c _ _ ih hj => exact .trans _ _ _ ih hj

private lemma subdivision (E : Set (ℕ×ℕ)) (l h a b : ℕ) (ha : l < a) (hab : a < b) (hb : b < h)
    (he : ∀ x y, (x,y)∈E → l < x ∧ x < h ∧ l < y ∧ y < h) :
    (∀ x y, l < x ∧ x < h → l < y ∧ y < h → Path (E∪{(a,b)}) x y) ↔
    (∀ x y, l ≤ x ∧ x ≤ h → l ≤ y ∧ y ≤ h → Path (E∪{(l,a),(b,h),(l,h)}) x y) := by
  let O := E∪{(a,b)}
  let N := E∪{(l,a),(b,h),(l,h)}
  let f := fun x => if x=l then a else if x=h then b else x
  have fix (x : ℕ) (hx : l < x ∧ x < h) : f x=x := by simp [f,show x ≠ l by omega,show x ≠ h by omega]
  have fa : f a=a := fix _ (by omega)
  have fb : f b=b := fix _ (by omega)
  have fl : f l=a := by simp [f]
  have fh : f h=b := by simp [f,show h ≠ l by omega]
  have bridge (x : ℕ) : Path N x (f x) := by
    by_cases h1 : x=l
    · subst x;rw [fl];exact .rel _ _ (by simp [N])
    by_cases h2 : x=h
    · subst x;rw [fh];exact .symm _ _ (.rel _ _ (by simp [N]))
    · rw [show f x=x by simp [f,h1,h2]];exact .refl _
  have interior (x : ℕ) (hx : l ≤ x ∧ x ≤ h) : l < f x ∧ f x < h := by
    dsimp [f];split_ifs <;> omega
  constructor
  · intro hc x y hx hy
    have hf : Path O (f x) (f y) := hc _ _ (interior x hx) (interior y hy)
    have hp : Path N (f x) (f y) := by
      apply path_map (f:=id) (A:=O) (B:=N) _ hf
      intro i j hij
      rcases hij with hi|hi
      · exact .rel _ _ (Or.inl hi)
      · obtain ⟨hi1,hi2⟩ := Prod.mk.inj hi
        subst i;subst j
        exact .trans _ _ _ (.symm _ _ (.rel l a (by simp [N])))
          (.trans _ _ _ (.rel l h (by simp [N])) (.symm _ _ (.rel b h (by simp [N]))))
    exact .trans _ _ _ (bridge x) (.trans _ _ _ hp (.symm _ _ (bridge y)))
  · intro hc x y hx hy
    rw [←fix _ hx,←fix _ hy]
    apply path_map (f:=f) (A:=N) (B:=O) _ (hc x y (by omega) (by omega))
    intro i j hij
    rcases hij with hi|hi
    · have hxy := he _ _ hi
      rw [fix _ (by omega),fix _ (by omega)]
      exact .rel _ _ (Or.inl hi)
    · simp only [Set.mem_insert_iff,Set.mem_singleton_iff,Prod.mk.injEq] at hi
      rcases hi with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rw [fl,fa];exact .refl _
      · rw [fb,fh];exact .refl _
      · rw [fl,fh];exact .rel _ _ (by simp [O])

private lemma rainbow_grow (o k : ℕ) :
    rainbow o (k+1)=rainbow (o+1) k ∪ {(o,o+2*k+1)} := by
  ext ⟨x,y⟩
  simp only [rainbow,Set.mem_setOf_eq,Set.mem_union,Set.mem_singleton_iff,Prod.mk.injEq]
  omega


theorem surgery_connected (c : Cut) (o : ℕ) :
    connectedAt c.parent (o+1) ↔ connectedAt c.child o := by
  obtain ⟨l,t,r⟩ := c
  let w := weight l+t.size+1+weight r
  let a := o+1+2*weight l
  let b := a+2*t.size+1
  let h := o+2*w+1
  let E := edges l (o+1) ∪ topEdges t (a+1) ∪ edges r (b+1) ∪ rainbow (o+1) w
  have wp : weight (Cut.mk l t r).parent=w := by simp [Cut.parent,weight,w];ring
  have wc : weight (Cut.mk l t r).child=w+1 := (size_child _).trans (by rw [wp])
  have ho : edges (Cut.mk l t r).parent (o+1) ∪ rainbow (o+1) w=E∪{(a,b)} := by
    rw [Cut.parent,edges_append]
    change (_ ∪ (({(a,a+2*t.size+1)}∪topEdges t (a+1))∪edges r (a+2*t.size+2))) ∪ _=_
    rw [show a+2*t.size+2=b+1 by dsimp [b]]
    ext p;simp only [E,b,Set.mem_union,Set.mem_singleton_iff];tauto
  have hn : edges (Cut.mk l t r).child o ∪ rainbow o (w+1)=E∪{(o,a),(b,h),(o,h)} := by
    change (({(o,o+2*(fromRoots l).size+1)} ∪ topEdges (fromRoots l) (o+1)) ∪
      edges (t.roots++[fromRoots r]) (o+2*(fromRoots l).size+2)) ∪ _=_
    rw [size_from,show o+2*weight l+1=a by dsimp [a];omega,
      show o+2*weight l+2=a+1 by dsimp [a];omega,edges_append,weight_roots,
      show a+1+2*t.size=b by dsimp [b];omega]
    change ((_∪edges l (o+1))∪(topEdges (fromRoots t.roots) (a+1)∪
      (({(b,b+2*(fromRoots r).size+1)}∪edges r (b+1))∪∅))) ∪ _=_
    rw [from_roots,size_from,show b+2*weight r+1=h by dsimp [b,a,h,w];omega,rainbow_grow]
    ext p
    simp only [E,h,Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_empty_iff_false]
    tauto
  have he (x y : ℕ) (hx : (x,y)∈E) : o < x ∧ x < h ∧ o < y ∧ y < h := by
    rcases hx with ((hl|ht)|hr)|hb
    · have hz := top_bounds hl;rw [size_from] at hz;dsimp [h,w];omega
    · have hz := top_bounds ht;dsimp [h,w,a] at *;omega
    · have hz := top_bounds hr;rw [size_from] at hz;dsimp [h,w,b,a] at *;omega
    · change _ ∧ _ ∧ _ ∧ _ at hb;dsimp [h];omega
  have hs := subdivision E o h a b (by dsimp [a];omega) (by dsimp [b];omega)
    (by dsimp [h,b,a,w];omega) he
  unfold connectedAt
  rw [wp,wc,ho,hn]
  have hi (x : ℕ) : interval (o+1) w x ↔ o < x ∧ x < h := by dsimp [h,interval];omega
  have hj (x : ℕ) : interval o (w+1) x ↔ o ≤ x ∧ x ≤ h := by dsimp [h,interval];omega
  simpa only [hi,hj] using hs

private lemma singleton_disconnected (t : Forest) (o : ℕ) (ht : t ≠ .nil) :
    ¬connectedAt [t] o := by
  have hp : 0 < t.size := by cases t <;> simp_all [Forest.size]
  let h := o+2*t.size+1
  let endpt := fun x => x=o ∨ x=h
  have hs : weight [t]=t.size+1 := by simp [weight]
  intro hc
  have hz := hc o (o+1) (by rw [hs];dsimp [interval];omega) (by rw [hs];dsimp [interval];omega)
  have keep (x y : ℕ) (he : (x,y)∈edges [t] o∪rainbow o (weight [t])) : endpt x ↔ endpt y := by
    rcases he with he|he
    · change (x,y)∈({(o,h)}∪topEdges t (o+1))∪∅ at he
      simp only [Set.mem_union,Set.mem_singleton_iff,Prod.mk.injEq,Set.mem_empty_iff_false,or_false] at he
      rcases he with ⟨rfl,rfl⟩|he
      · simp [endpt]
      · have hh := top_bounds he;dsimp [endpt,h];omega
    · rw [hs] at he;change o ≤ x ∧ x < y ∧ y < o+2*(t.size+1) ∧ x+y+1=2*o+2*(t.size+1) at he
      dsimp [endpt,h];omega
  have transport (x y : ℕ) (p : Path (edges [t] o∪rainbow o (weight [t])) x y) : endpt x ↔ endpt y := by
    induction p with
    | rel i j he => exact keep _ _ he
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  have he := (transport _ _ hz).mp (Or.inl rfl)
  dsimp [endpt,h] at he;omega

private lemma one_connected (o : ℕ) : connectedAt [.nil] o := by
  intro x y hx hy
  have hw : weight [.nil]=1 := rfl
  rw [hw] at hx hy ⊢
  change o ≤ x ∧ x < o+2*1 at hx
  change o ≤ y ∧ y < o+2*1 at hy
  have he : Path (edges [.nil] o∪rainbow o 1) o (o+1) := .rel _ _ (Or.inr (by
    change _ ∧ _ ∧ _ ∧ _;omega))
  have hx' : x=o ∨ x=o+1 := by omega
  have hy' : y=o ∨ y=o+1 := by omega
  rcases hx' with h1|h1 <;> rcases hy' with h2|h2 <;> rw [h1,h2] <;>
    first | exact .refl _ | exact he | exact .symm _ _ he


theorem mem_layouts_iff (n : ℕ) (s : List Forest) (o : ℕ) :
    s∈layouts n ↔ weight s=n+1 ∧ connectedAt s o := by
  induction n generalizing s o with
  | zero =>
    constructor
    · intro hs;simp [layouts] at hs;subst s;exact ⟨rfl,one_connected o⟩
    · rintro ⟨hw,_⟩
      cases s with
      | nil => simp [weight] at hw
      | cons t s =>
        change t.size+1+weight s=1 at hw
        cases s with
        | nil =>
          cases t with
          | nil => simp [layouts]
          | node t r => simp [Forest.size,weight] at hw
        | cons a s => change t.size+1+(a.size+1+weight s)=1 at hw;omega
  | succ n ih =>
    constructor
    · intro hs
      refine ⟨weight_layout _ hs,?_⟩
      simp only [layouts,List.mem_flatMap,List.mem_map] at hs
      obtain ⟨r,hr,c,hc,rfl⟩ := hs
      apply (surgery_connected c o).mp
      rw [(mem_cuts c r).mp hc]
      exact ((ih r (o+1)).mp hr).2
    · rintro ⟨hw,hc⟩
      cases s with
      | nil => simp [weight] at hw
      | cons t s =>
        induction s using List.reverseRecOn with
        | nil =>
          by_cases ht : t=.nil
          · subst t;change 1=n+1+1 at hw;omega
          · exact False.elim (singleton_disconnected t o ht hc)
        | append_singleton u v _ =>
          let c : Cut := ⟨t.roots,fromRoots u,v.roots⟩
          have hchild : c.child=t::(u++[v]) := by simp [c,Cut.child]
          rw [←hchild] at hw hc ⊢
          have hw' := size_child c
          have hp := (surgery_connected c o).mpr hc
          have hpar := (ih c.parent (o+1)).mpr ⟨by omega,hp⟩
          exact List.mem_flatMap.mpr ⟨_,hpar,List.mem_map.mpr ⟨c,(mem_cuts c _).mpr rfl,rfl⟩⟩

end OMA.S_oeis_a276051

open OMA.S_oeis_a276051 in
theorem OMA.solution : type_of% @OMA.S_oeis_a276051.main :=
  ⟨nodup_layouts,mem_layouts_iff,fun n hn => ford_recurrence n (by omega)⟩
