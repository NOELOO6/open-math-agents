import OMAStatements.S_oeis_a354387

namespace OMA.S_oeis_a354387

open List

namespace Forest

@[simp] lemma roots_from (s : List Forest) : (fromRoots s).roots=s := by
  induction s with | nil => rfl | cons a t ih => simp [fromRoots,roots,ih]

@[simp] lemma from_roots (f : Forest) : fromRoots f.roots=f := by
  induction f with | nil => rfl | node t r _ hr => simp [fromRoots,roots,hr]

def leaves : Forest → ℕ
  | nil => 0
  | node t r => t.leaves+r.leaves+if t=nil then 1 else 0

def leafCount (s : List Forest) : ℕ := (s.map (fun f => f.leaves+f.rootLeaf)).sum

def shortRoots (s : List Forest) : ℕ := (s.map rootLeaf).sum

def lastShort (s : List Forest) := firstShort s.reverse

def internalShort (s : List Forest) := shortRoots (s.drop 1 |>.dropLast)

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

def M : ℕ → ℕ
  | 0 => 0
  | n+1 => (layouts n).length

def H : ℕ → ℕ
  | 0 => 0
  | n+1 => ((layouts n).map leafCount).sum

lemma roots_ge_two (n : ℕ) {s : List Forest} (hs : s∈layouts (n+1)) :
    2  ≤  s.length := by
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

private lemma root_split (s : List Forest) (hs : 2  ≤  s.length) :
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

theorem ford_recurrence (n : ℕ) (hn : 2  ≤  n) :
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
    o  ≤  x ∧ x < y ∧ y < o+2*f.size := by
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
    (∀ x y, l  ≤  x ∧ x  ≤  h → l  ≤  y ∧ y  ≤  h → Path (E∪{(l,a),(b,h),(l,h)}) x y) := by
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
  have interior (x : ℕ) (hx : l  ≤  x ∧ x  ≤  h) : l < f x ∧ f x < h := by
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
  have hj (x : ℕ) : interval o (w+1) x ↔ o  ≤  x ∧ x  ≤  h := by dsimp [h,interval];omega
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
    · rw [hs] at he;change o  ≤  x ∧ x < y ∧ y < o+2*(t.size+1) ∧ x+y+1=2*o+2*(t.size+1) at he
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
  change o  ≤  x ∧ x < o+2*1 at hx
  change o  ≤  y ∧ y < o+2*1 at hy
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

theorem surgery_with (L : ℕ → ℕ → Set (ℕ × ℕ))
    (bounded : ∀ o k x y,(x,y)∈L o k → o ≤ x ∧ x<y ∧ y<o+2*k)
    (baseSize : ℕ)
    (grow : ∀ o k,baseSize ≤ k → L o (k+1)=L (o+1) k ∪ {(o,o+2*k+1)})
    (c : Cut) (o : ℕ) (hw : baseSize ≤ weight c.parent) :
    connectedWith L c.parent (o+1) ↔ connectedWith L c.child o := by
  obtain ⟨l,t,r⟩ := c
  let w := weight l+t.size+1+weight r
  let a := o+1+2*weight l
  let b := a+2*t.size+1
  let h := o+2*w+1
  let E := edges l (o+1) ∪ topEdges t (a+1) ∪ edges r (b+1) ∪ L (o+1) w
  have wp : weight (Cut.mk l t r).parent=w := by simp [Cut.parent,weight,w];ring
  rw [wp] at hw
  have wc : weight (Cut.mk l t r).child=w+1 := (size_child _).trans (by rw [wp])
  have ho : edges (Cut.mk l t r).parent (o+1) ∪ L (o+1) w=E∪{(a,b)} := by
    rw [Cut.parent,edges_append]
    change (_ ∪ (({(a,a+2*t.size+1)}∪topEdges t (a+1))∪edges r (a+2*t.size+2))) ∪ _=_
    rw [show a+2*t.size+2=b+1 by dsimp [b]]
    ext p;simp only [E,b,Set.mem_union,Set.mem_singleton_iff];tauto
  have hn : edges (Cut.mk l t r).child o ∪ L o (w+1)=E∪{(o,a),(b,h),(o,h)} := by
    change (({(o,o+2*(fromRoots l).size+1)} ∪ topEdges (fromRoots l) (o+1)) ∪
      edges (t.roots++[fromRoots r]) (o+2*(fromRoots l).size+2)) ∪ _=_
    rw [size_from,show o+2*weight l+1=a by dsimp [a];omega,
      show o+2*weight l+2=a+1 by dsimp [a];omega,edges_append,weight_roots,
      show a+1+2*t.size=b by dsimp [b];omega]
    change ((_∪edges l (o+1))∪(topEdges (fromRoots t.roots) (a+1)∪
      (({(b,b+2*(fromRoots r).size+1)}∪edges r (b+1))∪∅))) ∪ _=_
    rw [from_roots,size_from,show b+2*weight r+1=h by dsimp [b,a,h,w];omega,grow _ _ (by omega)]
    ext p
    simp only [E,h,Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_empty_iff_false]
    tauto
  have he (x y : ℕ) (hx : (x,y)∈E) : o < x ∧ x < h ∧ o < y ∧ y < h := by
    rcases hx with ((hl|ht)|hr)|hb
    · have hz := top_bounds hl;rw [size_from] at hz;dsimp [h,w];omega
    · have hz := top_bounds ht;dsimp [h,w,a] at *;omega
    · have hz := top_bounds hr;rw [size_from] at hz;dsimp [h,w,b,a] at *;omega
    · have hz := bounded _ _ _ _ hb;dsimp [h];omega
  have hs := subdivision E o h a b (by dsimp [a];omega) (by dsimp [b];omega)
    (by dsimp [h,b,a,w];omega) he
  unfold connectedWith
  rw [wp,wc,ho,hn]
  have hi (x : ℕ) : interval (o+1) w x ↔ o < x ∧ x < h := by dsimp [h,interval];omega
  have hj (x : ℕ) : interval o (w+1) x ↔ o  ≤  x ∧ x  ≤  h := by dsimp [h,interval];omega
  simpa only [hi,hj] using hs

private lemma two_bounded (o k x y : ℕ) (h : (x,y)∈twoShort o k) :
    o ≤ x ∧ x<y ∧ y<o+2*k := by
  change ((_ ∧ _ ∧ _ ∧ _) ∧ _) ∨ (_ ∧ ((_ ∧ _) ∨ (_ ∧ _))) at h;omega

private lemma two_grow (o k : ℕ) (h : 2 ≤ k) :
    twoShort o (k+1)=twoShort (o+1) k ∪ {(o,o+2*k+1)} := by
  ext ⟨x,y⟩;simp only [twoShort,rainbow,Set.mem_setOf_eq,Set.mem_union,Set.mem_singleton_iff,Prod.mk.injEq]
  omega

private lemma weight_doubled (n : ℕ) {s : List Forest} (h : s∈doubled n) : weight s=n+2 := by
  induction n generalizing s with
  | zero => simp only [doubled,List.mem_singleton] at h;subst s;rfl
  | succ n ih =>
    simp only [doubled,List.mem_flatMap,List.mem_map] at h
    obtain ⟨s,hs,c,hc,rfl⟩ := h
    rw [size_child,(mem_cuts c s).mp hc,ih hs]

private theorem double_base (s : List Forest) (o : ℕ) (h : weight s=2) :
    connectedWith twoShort s o ↔ s=[.node .nil .nil] := by
  have groups : s=[.node .nil .nil] ∨ s=[.nil,.nil] := by
    cases s with
    | nil => simp [weight] at h
    | cons x l =>
      cases l with
      | nil =>
        have hx : x.size=1 := by simp [weight] at h;omega
        cases x with
        | nil => simp [Forest.size] at hx
        | node a b =>
          cases a <;> cases b <;> simp_all [Forest.size]
      | cons y l =>
        change x.size+1+(y.size+1+weight l)=2 at h
        cases x <;> cases y <;> cases l <;> simp_all [Forest.size,weight] <;> omega
  rcases groups with rfl|rfl
  · simp only [iff_true]
    intro i j hi hj
    change (o  ≤  i ∧ i<o+2*2) at hi;change (o  ≤  j ∧ j<o+2*2) at hj
    let E := edges [.node .nil .nil] o ∪ twoShort o 2
    have e01 : Path E o (o+1) := .rel _ _ (Or.inr (by apply Or.inr;omega))
    have e12 : Path E (o+1) (o+2) := .rel _ _ (Or.inl (by simp [edges,fromRoots,topEdges,Forest.size]))
    have e23 : Path E (o+2) (o+3) := .rel _ _ (Or.inr (by apply Or.inr;omega))
    have path (i : ℕ) (hi : o  ≤  i ∧ i<o+2*2) : Path E o i := by
      rcases (show i=o ∨ i=o+1 ∨ i=o+2 ∨ i=o+3 by omega) with rfl|rfl|rfl|rfl
      · exact .refl _
      · exact e01
      · exact .trans _ _ _ e01 e12
      · exact .trans _ _ _ (.trans _ _ _ e01 e12) e23
    exact .trans _ _ _ (.symm _ _ (path _ hi)) (path _ hj)
  · simp only [List.cons.injEq,reduceCtorEq,false_and,iff_false];intro hc
    have e := hc o (o+2) (by change (o ≤ o ∧ o<o+2*2);omega) (by change (o ≤ o+2 ∧ o+2<o+2*2);omega)
    have separate (i j : ℕ) (he : (i,j)∈edges [.nil,.nil] o∪twoShort o 2) :
        (i<o+2 ↔ j<o+2) := by
      rcases he with he|he
      · change (i,j)∈(({(o,o+1)}∪∅)∪(({(o+2,o+3)}∪∅)∪∅)) at he
        simp only [Set.union_empty,Set.mem_union,Set.mem_singleton_iff,Prod.mk.injEq] at he
        omega
      · change ((_ ∧ _ ∧ _ ∧ _) ∧ _) ∨ (_ ∧ ((_ ∧ _) ∨ (_ ∧ _))) at he
        omega
    have fixed (i j : ℕ) (he : Path (edges [.nil,.nil] o∪twoShort o 2) i j) : (i<o+2 ↔ j<o+2) := by
      induction he with
      | rel i j h => exact separate i j h
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih hj => exact ih.trans hj
    have := fixed _ _ e;omega

private lemma two_singleton (t : Forest) (o : ℕ) (ht : 2 ≤ t.size) :
    ¬connectedWith twoShort [t] o := by
  let h := o+2*t.size+1
  let endpt := fun x => x=o ∨ x=h
  have hs : weight [t]=t.size+1 := by simp [weight]
  intro hc
  have p := hc o (o+1) (by rw [hs];dsimp [interval];omega) (by rw [hs];dsimp [interval];omega)
  have fixed (i j : ℕ) (e : Path (edges [t] o∪twoShort o (weight [t])) i j) : endpt i ↔ endpt j := by
    induction e with
    | rel x y e =>
      rcases e with e|e
      · change (x,y)∈({(o,h)}∪topEdges t (o+1))∪∅ at e
        simp only [Set.mem_union,Set.mem_singleton_iff,Prod.mk.injEq,Set.mem_empty_iff_false,or_false] at e
        rcases e with ⟨rfl,rfl⟩|e
        · simp [endpt]
        · have := top_bounds e;dsimp [endpt,h];omega
      · rw [hs] at e
        change ((_ ∧ _ ∧ _ ∧ _) ∧ _) ∨ (_ ∧ ((_ ∧ _) ∨ (_ ∧ _))) at e
        dsimp [endpt,h];omega
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ a b => exact a.trans b
  have := (fixed _ _ p).mp (Or.inl rfl);dsimp [endpt,h] at this;omega

theorem doubled_iff (n : ℕ) (s : List Forest) (o : ℕ) :
    s∈doubled n ↔ weight s=n+2 ∧ connectedWith twoShort s o := by
  induction n generalizing s o with
  | zero =>
    simp only [doubled,List.mem_singleton];constructor
    · rintro rfl;exact ⟨rfl,(double_base _ _ rfl).mpr rfl⟩
    · rintro ⟨hw,hc⟩;exact (double_base _ _ hw).mp hc
  | succ n ih =>
    constructor
    · intro h;refine ⟨weight_doubled n.succ h,?_⟩
      simp only [doubled,List.mem_flatMap,List.mem_map] at h
      obtain ⟨t,ht,c,hc,rfl⟩ := h
      have he := (mem_cuts c t).mp hc;have hp := (ih t (o+1)).mp ht
      apply (surgery_with twoShort two_bounded 2 two_grow c o (by rw [he,hp.1];omega)).mp
      rw [he];exact hp.2
    · rintro ⟨hw,hc⟩
      cases s with
      | nil => simp [weight] at hw
      | cons t s =>
        induction s using List.reverseRecOn with
        | nil => exact False.elim (two_singleton t o (by simp [weight] at hw;omega) hc)
        | append_singleton u v _ =>
          let c : Cut := ⟨t.roots,fromRoots u,v.roots⟩
          have hchild : c.child=t::(u++[v]) := by simp [c,Cut.child]
          rw [←hchild] at hw hc ⊢
          have hw' := size_child c
          have hp := (surgery_with twoShort two_bounded 2 two_grow c o (by omega)).mpr hc
          have hpar := (ih c.parent (o+1)).mpr ⟨by omega,hp⟩
          exact List.mem_flatMap.mpr ⟨_,hpar,List.mem_map.mpr ⟨c,(mem_cuts c _).mpr rfl,rfl⟩⟩

private lemma second_cut (c : Cut) : secondShort c.child=firstShort c.left := by
  simp [secondShort,Cut.child]

private lemma second_mass (s : List Forest) :
    mass (fun c => (secondShort c.child:ℤ)) (cuts s)=
      (firstShort s:ℤ)*((s.length-1:ℕ):ℤ) := by
  cases s with
  | nil => simp [cuts,mass,firstShort]
  | cons a s =>
    simp [mass,cuts,second_cut,firstShort,Function.comp_def,List.map_map,mul_comm]

theorem marked_sum (n : ℕ) :
    ((layouts (n+1)).map (fun s => (secondShort s:ℤ))).sum =
      ((layouts n).map (fun s => (firstShort s:ℤ)*((s.length-1:ℕ):ℤ))).sum := by
  change mass _ _=mass _ _
  rw [mass_children];exact mass_congr (fun s _ => second_mass s)

private lemma nodup_children (ss : List (List Forest)) (h : ss.Nodup) :
    (ss.flatMap fun s => (cuts s).map Cut.child).Nodup := by
  rw [List.nodup_flatMap];constructor
  · intro s _;exact (nodup_cuts s).map child_injective
  · apply h.imp
    intro s t ne;apply List.disjoint_left.mpr
    intro u hu hv
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hu
    obtain ⟨d,hd,eq⟩ := List.mem_map.mp hv
    have e := child_injective eq;subst d
    exact ne (((mem_cuts c s).mp hc).symm.trans ((mem_cuts c t).mp hd))

theorem nodup_doubled (n : ℕ) : (doubled n).Nodup := by
  induction n with
  | zero => simp [doubled]
  | succ n ih => exact nodup_children _ ih

private def boundedNodes (b : ℕ) : Forest → Prop
  | .nil => True
  | .node t r => 2*(t.roots.length+1) ≤ b ∧ boundedNodes b t ∧ boundedNodes b r

private lemma bounds_roots (b : ℕ) (s : List Forest) :
    boundedNodes b (fromRoots s) ↔ ∀ t∈s,2*(t.roots.length+1) ≤ b ∧ boundedNodes b t := by
  induction s with
  | nil => simp [fromRoots,boundedNodes]
  | cons t s ih =>
    simp only [fromRoots,boundedNodes,List.forall_mem_cons,ih,and_assoc]

private theorem bounds_mono {a b : ℕ} (h : a ≤ b) (t : Forest) :
    boundedNodes a t → boundedNodes b t := by
  induction t with
  | nil => simp [boundedNodes]
  | node t r iht ihr => rintro ⟨h₁,h₂,h₃⟩;exact ⟨h₁.trans h,iht h₂,ihr h₃⟩

private theorem split_bounds (n : ℕ) (c : Cut) (hl : 2*c.parent.length ≤ n+3)
    (hn : boundedNodes (n+2) (fromRoots c.parent)) :
    2*c.child.length ≤ n+4 ∧ boundedNodes (n+3) (fromRoots c.child) := by
  rcases c with ⟨l,t,r⟩
  simp only [Cut.parent,List.length_append,List.length_cons] at hl
  rw [bounds_roots] at hn
  simp only [Cut.parent,List.forall_mem_append,List.forall_mem_cons] at hn
  obtain ⟨left,⟨ht,htree⟩,right⟩ := hn
  constructor
  · simp only [Cut.child,List.length_cons,List.length_append,List.length_nil];omega
  · rw [bounds_roots]
    intro x hx
    change x∈fromRoots l::(t.roots++[fromRoots r]) at hx
    rcases List.mem_cons.mp hx with rfl|hx
    · rw [roots_from]
      exact ⟨by omega,bounds_mono (by omega : n+2 ≤ n+3) _ ((bounds_roots _ _).mpr left)⟩
    · rcases List.mem_append.mp hx with hx|hx
      · have hb : boundedNodes (n+2) (fromRoots t.roots) := by simpa using htree
        obtain ⟨h1,h2⟩ := (bounds_roots _ _).mp hb x hx
        exact ⟨by omega,bounds_mono (by omega) _ h2⟩
      · have eq := List.mem_singleton.mp hx
        subst x
        rw [roots_from]
        exact ⟨by omega,bounds_mono (by omega : n+2 ≤ n+3) _ ((bounds_roots _ _).mpr right)⟩

private theorem layout_bounds (n : ℕ) (s : List Forest) (hs : s∈layouts n) :
    2*s.length ≤ n+3 ∧ boundedNodes (n+2) (fromRoots s) := by
  induction n generalizing s with
  | zero =>
    simp only [layouts,List.mem_singleton] at hs;subst s;simp [boundedNodes,fromRoots,roots]
  | succ n ih =>
    simp only [layouts,List.mem_flatMap,List.mem_map] at hs
    obtain ⟨q,hq,c,hc,rfl⟩ := hs
    have he := (mem_cuts c q).mp hc
    obtain ⟨hl,hn⟩ := ih q hq
    rw [←he] at hl hn
    exact split_bounds n c hl hn

theorem exterior_bound (n : ℕ) {s : List Forest} (h : s∈layouts n) :
    s.length ≤ (n+3)/2 := by have := (layout_bounds n s h).1;omega

private lemma group_weight (ss : List (List Forest)) (K : Finset ℕ)
    (h : ∀ s∈ss,s.length∈K) :
    ((ss.map (fun s => (firstShort s:ℤ)*((s.length-1:ℕ):ℤ))).sum) =
      ∑ k∈K, firstByGroups ss k*((k-1:ℕ):ℤ) := by
  induction ss with
  | nil => simp [firstByGroups]
  | cons s ss ih =>
    have hs := h s (by simp)
    have ht := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    have count (k : ℕ) : firstByGroups (s::ss) k =
        (if s.length=k then (firstShort s:ℤ) else 0)+firstByGroups ss k := rfl
    simp only [List.map_cons,List.sum_cons,count,add_mul,Finset.sum_add_distrib,←ht,add_left_inj]
    simp [ite_mul,hs,eq_comm]

theorem marked_triangle (m : ℕ) :
    ((layouts (m+2)).map (fun s => (secondShort s:ℤ))).sum =
      ∑ k∈Finset.Icc 2 ((m+4)/2),fordTriangle (m+2) k*((k-1:ℕ):ℤ) := by
  rw [marked_sum]
  change _=∑ k∈Finset.Icc 2 ((m+4)/2),firstByGroups (layouts (m+1)) k*((k-1:ℕ):ℤ)
  apply group_weight
  intro s hs
  exact Finset.mem_Icc.mpr ⟨roots_ge_two m hs,exterior_bound (m+1) hs⟩

def turn : List Forest → List Forest
  | [] => []
  | a::r => a.roots++[fromRoots r]

def unturn (s : List Forest) : List Forest :=
  match s.reverse with
  | [] => []
  | b::l => fromRoots l.reverse::b.roots

@[simp] theorem unturn_turn (s : List Forest) : unturn (turn s)=s := by
  cases s <;> simp [turn,unturn]

@[simp] theorem turn_unturn (s : List Forest) : turn (unturn s)=s := by
  cases s using List.reverseRecOn with
  | nil => rfl
  | append_singleton s b _ => simp [unturn,turn]

theorem weight_turn (s : List Forest) : weight (turn s)=weight s := by
  cases s with
  | nil => rfl
  | cons a r =>
    rw [turn,weight_app,weight_roots]
    change a.size+((fromRoots r).size+1+0)=a.size+1+weight r
    rw [size_from];omega

private lemma shift_edge (t : Forest) (o x y : ℕ) :
    (x+1,y+1)∈topEdges t (o+1) ↔ (x,y)∈topEdges t o := by
  induction t generalizing o with
  | nil => simp [topEdges]
  | node a r iha ihr =>
    simp only [topEdges,Set.mem_union,Set.mem_singleton_iff,Prod.mk.injEq]
    rw [show o+1+2*a.size+1=(o+2*a.size+1)+1 by omega,
      show o+1+2*a.size+2=(o+2*a.size+2)+1 by omega]
    simp only [Nat.add_right_cancel_iff,iha,ihr]

private lemma turned_edges (a : Forest) (r : List Forest) :
    edges (turn (a::r)) 0=
      topEdges a 0 ∪ ({(2*a.size,2*a.size+2*weight r+1)} ∪ topEdges (fromRoots r) (2*a.size+1)) := by
  simp only [turn,edges_append,weight_roots,Nat.zero_add,edges,from_roots,fromRoots,topEdges,
    size_from,Set.union_empty]

private lemma unturned_edges (a : Forest) (r : List Forest) :
    edges (a::r) 0=
      ({(0,2*a.size+1)} ∪ topEdges a 1) ∪ topEdges (fromRoots r) (2*a.size+2) := by
  simp [edges,fromRoots,topEdges]

private def turnPoint (w x : ℕ) := if x=0 then 2*w-1 else x-1

private def backPoint (w x : ℕ) := if x+1=2*w then 0 else x+1

private lemma forward_edge (s : List Forest) (x y : ℕ) (he : (x,y)∈edges s 0) :
    (turnPoint (weight s) x,turnPoint (weight s) y)∈edges (turn s) 0 ∨
    (turnPoint (weight s) y,turnPoint (weight s) x)∈edges (turn s) 0 := by
  cases s with
  | nil => exact False.elim he
  | cons a r =>
    have hw : weight (a::r)=a.size+1+weight r := rfl
    rw [unturned_edges] at he
    rw [turned_edges,hw]
    simp only [Set.mem_union,Set.mem_singleton_iff,Prod.mk.injEq] at he ⊢
    rcases he with (⟨rfl,rfl⟩|he)|he
    · right;right;left;dsimp [turnPoint];omega
    · have h := top_bounds he
      obtain ⟨x,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x≠0)
      obtain ⟨y,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : y≠0)
      left;left;simpa [turnPoint] using (shift_edge a 0 x y).mp he
    · have h := top_bounds he
      obtain ⟨x,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x≠0)
      obtain ⟨y,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : y≠0)
      left;right;right;simpa [turnPoint] using (shift_edge (fromRoots r) (2*a.size+1) x y).mp he

private lemma backward_edge (a : Forest) (r : List Forest) (x y : ℕ)
    (he : (x,y)∈edges (turn (a::r)) 0) :
    (backPoint (weight (a::r)) x,backPoint (weight (a::r)) y)∈edges (a::r) 0 ∨
    (backPoint (weight (a::r)) y,backPoint (weight (a::r)) x)∈edges (a::r) 0 := by
  have hw : weight (a::r)=a.size+1+weight r := rfl
  rw [turned_edges] at he
  rw [unturned_edges,hw]
  simp only [Set.mem_union,Set.mem_singleton_iff,Prod.mk.injEq] at he ⊢
  rcases he with he|⟨rfl,rfl⟩|he
  · have h := top_bounds he
    left;left;right
    simp only [backPoint,if_neg (show x+1≠2*(a.size+1+weight r) by omega),
      if_neg (show y+1≠2*(a.size+1+weight r) by omega)]
    exact (shift_edge a 0 x y).mpr he
  · right;left;left;unfold backPoint;split_ifs <;> omega
  · have h := top_bounds he;rw [size_from] at h
    left;right
    simp only [backPoint,if_neg (show x+1≠2*(a.size+1+weight r) by omega),
      if_neg (show y+1≠2*(a.size+1+weight r) by omega)]
    exact (shift_edge (fromRoots r) (2*a.size+1) x y).mpr he

def glued (u b : List Forest) : Prop :=
  ∀ x y,x<2*weight u → y<2*weight u → Path (edges u 0∪edges b 0) x y

private lemma back_lt (n x : ℕ) (h : x<2*n) : backPoint n x<2*n := by
  unfold backPoint;split <;> omega

private lemma turn_lt (n x : ℕ) (h : x<2*n) : turnPoint n x<2*n := by
  unfold turnPoint;split <;> omega

private lemma back_turn (n x : ℕ) (h : x<2*n) : backPoint n (turnPoint n x)=x := by
  unfold backPoint turnPoint;split_ifs <;> omega

private lemma turn_back (n x : ℕ) (h : x<2*n) : turnPoint n (backPoint n x)=x := by
  by_cases e : x+1=2*n
  · simp [backPoint,e,turnPoint];omega
  · simp [backPoint,e,turnPoint]

theorem glued_turn (u b : List Forest) (hw : weight u=weight b) :
    glued u b ↔ glued (turn u) (turn b) := by
  constructor
  · intro hc x y hx hy
    rw [weight_turn] at hx hy
    have path := hc _ _ (back_lt _ _ hx) (back_lt _ _ hy)
    have edge (v w : ℕ) (h : (v,w)∈edges u 0∪edges b 0) :
        Path (edges (turn u) 0∪edges (turn b) 0) (turnPoint (weight u) v) (turnPoint (weight u) w) := by
      rcases h with h|h
      · rcases forward_edge u v w h with h|h
        · exact .rel _ _ (Or.inl h)
        · exact .symm _ _ (.rel _ _ (Or.inl h))
      · rw [hw];rcases forward_edge b v w h with h|h
        · exact .rel _ _ (Or.inr h)
        · exact .symm _ _ (.rel _ _ (Or.inr h))
    simpa only [turn_back _ _ hx,turn_back _ _ hy] using path_map edge path
  · intro hc x y hx hy
    have e₁ : turnPoint (weight u) x<2*weight (turn u) := by rw [weight_turn];exact turn_lt _ _ hx
    have e₂ : turnPoint (weight u) y<2*weight (turn u) := by rw [weight_turn];exact turn_lt _ _ hy
    have path := hc _ _ e₁ e₂
    have edge (v w : ℕ) (h : (v,w)∈edges (turn u) 0∪edges (turn b) 0) :
        Path (edges u 0∪edges b 0) (backPoint (weight u) v) (backPoint (weight u) w) := by
      rcases h with h|h
      · cases u with
        | nil => exact False.elim h
        | cons a r =>
          rcases backward_edge a r v w h with h|h
          · exact .rel _ _ (Or.inl h)
          · exact .symm _ _ (.rel _ _ (Or.inl h))
      · rw [hw]
        cases b with
        | nil => exact False.elim h
        | cons a r =>
          rcases backward_edge a r v w h with h|h
          · exact .rel _ _ (Or.inr h)
          · exact .symm _ _ (.rel _ _ (Or.inr h))
    simpa only [back_turn _ _ hx,back_turn _ _ hy] using path_map edge path

def wrap (k : ℕ) (s : List Forest) : List Forest :=
  match k with
  | 0 => s
  | k+1 => [fromRoots (wrap k s)]

def nested (k : ℕ) := wrap k []

private theorem weight_wrap (k : ℕ) (s : List Forest) : weight (wrap k s)=weight s+k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (fromRoots (wrap k s)).size+1+0=weight s+(k+1)
    rw [size_from,ih];omega

private theorem weight_nested (k : ℕ) : weight (nested k)=k := by rw [nested,weight_wrap,show weight []=0 by rfl,Nat.zero_add]

private theorem wrap_edges (s : List Forest) (o : ℕ) :
    edges (wrap 1 s) o = edges s (o+1) ∪ {(o,o+2*weight s+1)} := by
  simp [wrap,edges,fromRoots,topEdges,Set.union_comm]

private theorem nested_edges (k o : ℕ) : edges (nested k) o=rainbow o k := by
  induction k generalizing o with
  | zero =>
    ext ⟨i,j⟩
    change False ↔ (o  ≤  i ∧ i<j ∧ j<o+2*0 ∧ i+j+1=2*o+2*0)
    constructor
    · exact False.elim
    · rintro ⟨hi,hij,hj,_⟩;omega
  | succ k ih =>
    change edges (wrap 1 (nested k)) o=_
    rw [wrap_edges,weight_nested,ih,rainbow_grow]

private theorem pair_edges (m o : ℕ) :
    edges (wrap m [.nil,.nil]) o=twoShort o (m+2) := by
  induction m generalizing o with
  | zero =>
    ext ⟨a,b⟩
    simp only [wrap,edges,fromRoots,topEdges,Forest.size,Set.union_empty,Set.mem_union,
      Set.mem_singleton_iff,Prod.mk.injEq,twoShort,rainbow,Set.mem_ofPred_eq]
    omega
  | succ m ih =>
    change edges (wrap 1 (wrap m [.nil,.nil])) o=_
    rw [wrap_edges,weight_wrap,show weight [.nil,.nil]=2 by rfl,ih,Nat.add_comm 2 m,
      two_grow o (m+2) (by omega)]

private theorem weight_unturn (s : List Forest) : weight (unturn s)=weight s := by
  simpa using (weight_turn (unturn s)).symm

private theorem glued_unturn (u b : List Forest) (hw : weight u=weight b) :
    glued u b ↔ glued (unturn u) (unturn b) := by
  simpa using (glued_turn (unturn u) (unturn b) (by simpa only [weight_unturn] using hw)).symm

private theorem unfold_one (l s : List Forest) :
    unturn (l++[fromRoots s])=[fromRoots l]++s := by simp [unturn]

private theorem unwind_aux (k j : ℕ) (s : List Forest) :
    unturn^[k] (nested j++wrap k s)=nested (j+k)++s := by
  induction k generalizing j with
  | zero => simp [wrap]
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    change unturn^[k] (unturn (nested j++[fromRoots (wrap k s)]))=_
    rw [unfold_one]
    change unturn^[k] (nested (j+1)++wrap k s)=_
    rw [ih,show j+1+k=j+(k+1) by omega]

private theorem unwind (k : ℕ) (s : List Forest) :
    unturn^[k] (wrap k s)=nested k++s := by
  simpa [nested,wrap] using unwind_aux k 0 s

private theorem iter_unturn_weight (m : ℕ) (u : List Forest) :
    weight (unturn^[m] u)=weight u := by
  induction m generalizing u with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply,ih,weight_unturn]

private theorem iter_unturn_glued (m : ℕ) (u b : List Forest) (h : weight u=weight b) :
    glued u b ↔ glued (unturn^[m] u) (unturn^[m] b) := by
  induction m generalizing u b with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply]
    exact (glued_unturn u b h).trans (ih _ _ (by simpa only [weight_unturn] using h))

private theorem turned_rainbow (m : ℕ) :
    turn (turn (nested (m+3)))=nested (m+1)++nested 2 := by
  change turn (turn [fromRoots [fromRoots (nested (m+1))]])=_
  simp [turn,nested,wrap]

private lemma second_rotated (s : List Forest) (h : 2 ≤ weight s) :
    secondShort s=1 ↔ (turn (turn s)).length=1 := by
  cases s with
  | nil => simp [weight] at h
  | cons a r =>
    cases a with
    | nil =>
      cases r with
      | nil => simp [weight,Forest.size] at h
      | cons v rest => simp [turn,secondShort,firstShort,roots,rootLeaf,fromRoots]
    | node t f =>
      cases t <;> simp [turn,secondShort,firstShort,roots,rootLeaf]

private lemma shifted_glue (u b : List Forest) :
    glued u b ↔ ∀ x y,0<x ∧ x<2*weight u+1 → 0<y ∧ y<2*weight u+1 →
        Path (edges u 1∪edges b 1) x y := by
  have forward (a d : ℕ) (he : (a,d)∈edges u 0∪edges b 0) :
      Path (edges u 1∪edges b 1) (a+1) (d+1) := by
    apply Relation.EqvGen.rel
    rcases he with he|he
    · exact Or.inl ((shift_edge _ 0 _ _).mpr he)
    · exact Or.inr ((shift_edge _ 0 _ _).mpr he)
  have backward (a d : ℕ) (he : (a,d)∈edges u 1∪edges b 1) :
      Path (edges u 0∪edges b 0) (a-1) (d-1) := by
    apply Relation.EqvGen.rel
    rcases he with he|he
    all_goals
      have hh := top_bounds he
      obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a≠0)
      obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d≠0)
    · exact Or.inl ((shift_edge _ 0 _ _).mp he)
    · exact Or.inr ((shift_edge _ 0 _ _).mp he)
  constructor
  · intro h x y hx hy
    obtain ⟨x,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x≠0)
    obtain ⟨y,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : y≠0)
    exact path_map forward (h x y (by omega) (by omega))
  · intro h x y hx hy
    exact path_map backward (h (x+1) (y+1) (by omega) (by omega))

private theorem smooth (m : ℕ) (u : List Forest) (hu : weight u=m+2) :
    glued u (nested m++[.nil,.nil]) ↔ glued (wrap 1 u) (nested (m+1)++nested 2) := by
  let a := 2*m+1
  let b := 2*m+2
  let h := 2*m+5
  let E : Set (ℕ×ℕ) := edges u 1∪edges (nested m) 1∪{(2*m+3,2*m+4)}
  have inner : edges u 1∪edges (nested m++[.nil,.nil]) 1=E∪{(a,b)} := by
    rw [edges_append,weight_nested]
    have pp : edges [.nil,.nil] (1+2*m)={(a,b),(2*m+3,2*m+4)} := by
      ext ⟨x,y⟩;simp [edges,fromRoots,topEdges,Forest.size,a,b];omega
    rw [pp];ext z;simp [E]
  have outer : edges (wrap 1 u) 0∪edges (nested (m+1)++nested 2) 0=E∪{(0,a),(b,h),(0,h)} := by
    rw [wrap_edges,hu,edges_append,weight_nested]
    change _∪(edges (wrap 1 (nested m)) 0∪edges (nested 2) _)=_
    rw [wrap_edges,weight_nested]
    have nn : edges (nested 2) (0+2*(m+1))={(b,h),(2*m+3,2*m+4)} := by
      ext ⟨x,y⟩;simp [nested,wrap,edges,fromRoots,topEdges,Forest.size,b,h];omega
    rw [nn]
    have eh : 0+2*(m+2)+1=h := by dsimp [h];omega
    simp only [eh,Nat.zero_add,show 2*m+1=a by rfl]
    ext z;simp [E];tauto
  have bounds (x y : ℕ) (e : (x,y)∈E) : 0<x ∧ x<h ∧ 0<y ∧ y<h := by
    rcases e with (e|e)|e
    · have hh := top_bounds e;rw [size_from,hu] at hh;dsimp [h];omega
    · have hh := top_bounds e;rw [size_from,weight_nested] at hh;dsimp [h];omega
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp e);dsimp [h];omega
  have sub := subdivision E 0 h a b (by dsimp [a];omega) (by dsimp [a,b];omega)
    (by dsimp [b,h];omega) bounds
  rw [shifted_glue];unfold glued
  rw [inner,outer,hu,weight_wrap,hu]
  have bound : 2*(m+2)+1=h := by dsimp [h];omega
  rw [bound];apply sub.trans
  constructor
  · intro f x y hx hy;apply f <;> dsimp [h] at * <;> omega
  · intro f x y hx hy;apply f <;> dsimp [h] at * <;> omega

private theorem doubled_glue (m : ℕ) (s : List Forest) (hw : weight s=m+2) :
    s∈doubled m ↔ glued s (wrap m [.nil,.nil]) := by
  rw [doubled_iff m s 0,and_iff_right hw]
  simp only [connectedWith,glued,interval,Nat.zero_le,true_and,Nat.zero_add,hw,pair_edges]

private theorem usual_glue (k : ℕ) (s : List Forest) (hw : weight s=k+1) :
    s∈layouts k ↔ glued s (nested (k+1)) := by
  rw [mem_layouts_iff k s 0,and_iff_right hw]
  simp only [connectedAt,glued,interval,Nat.zero_le,true_and,Nat.zero_add,hw,nested_edges]

def expandMarked (m : ℕ) (s : List Forest) :=
  unturn (unturn (wrap 1 (unturn^[m] s)))

def removeOuter : List Forest → List Forest
  | [t] => t.roots
  | _ => []

def recoverMarked (m : ℕ) (s : List Forest) :=
  turn^[m] (removeOuter (turn (turn s)))

private theorem undo_iter (m : ℕ) (s : List Forest) :
    turn^[m] (unturn^[m] s)=s ∧ unturn^[m] (turn^[m] s)=s := by
  induction m generalizing s with
  | zero => exact ⟨rfl,rfl⟩
  | succ m ih =>
    constructor
    · rw [Function.iterate_succ_apply',Function.iterate_succ_apply,(ih _).1,turn_unturn]
    · rw [Function.iterate_succ_apply',Function.iterate_succ_apply,(ih _).2,unturn_turn]

private theorem recover_expand (m : ℕ) (s : List Forest) : recoverMarked m (expandMarked m s)=s := by
  simp only [recoverMarked,expandMarked,turn_unturn,wrap,removeOuter,roots_from]
  exact (undo_iter m s).1

private theorem expand_recover (m : ℕ) (s : List Forest) (hw : 2 ≤ weight s) (hs : secondShort s=1) :
    expandMarked m (recoverMarked m s)=s := by
  have h := (second_rotated s hw).mp hs
  obtain ⟨t,ht⟩ := List.length_eq_one_iff.mp h
  have e : wrap 1 (removeOuter (turn (turn s)))=turn (turn s) := by
    rw [ht];simp [wrap,removeOuter]
  simp only [expandMarked,recoverMarked,(undo_iter ..).2,e,unturn_turn]

private theorem expand_weight (m : ℕ) (s : List Forest) : weight (expandMarked m s)=weight s+1 := by
  simp only [expandMarked,weight_unturn,weight_wrap,iter_unturn_weight]

private theorem expand_iff (m : ℕ) (s : List Forest) (hw : weight s=m+2) :
    s∈doubled m ↔ expandMarked m s∈layouts (m+2) ∧ secondShort (expandMarked m s)=1 := by
  let b := wrap m [.nil,.nil]
  let u := unturn^[m] s
  have hb : weight s=weight b := by rw [hw,weight_wrap,show weight [.nil,.nil]=2 by rfl,Nat.add_comm]
  have hu : weight u=m+2 := (iter_unturn_weight m s).trans hw
  have ht : weight (expandMarked m s)=(m+2)+1 := by rw [expand_weight,hw]
  have hs : secondShort (expandMarked m s)=1 := by
    apply (second_rotated _ (by omega)).mpr
    simp [expandMarked,wrap]
  rw [and_iff_left hs,usual_glue _ _ ht,doubled_glue _ _ hw]
  have hh := iter_unturn_glued m s b hb
  change glued s b ↔ _
  rw [hh,show unturn^[m] b=nested m++[.nil,.nil] from unwind m _]
  change glued u (nested m++[.nil,.nil]) ↔ _
  rw [smooth m u hu]
  have hr : weight (expandMarked m s)=weight (nested (m+3)) := by rw [ht,weight_nested]
  have h₁ := glued_turn (expandMarked m s) (nested (m+3)) hr
  have h₂ := glued_turn (turn (expandMarked m s)) (turn (nested (m+3))) (by simpa only [weight_turn] using hr)
  rw [h₁,h₂,turned_rainbow]
  simp only [expandMarked,turn_unturn,u]

theorem marked_permutation (m : ℕ) :
    ((doubled m).map (expandMarked m)).Perm
      ((layouts (m+2)).filter fun t => secondShort t==1) := by
  have inj : Function.Injective (expandMarked m) := fun a b h =>
    (recover_expand m a).symm.trans ((congrArg (recoverMarked m) h).trans (recover_expand m b))
  apply (List.perm_ext_iff_of_nodup ((nodup_doubled m).map inj) ((nodup_layouts _).filter _)).mpr
  intro t
  simp only [List.mem_map,List.mem_filter,beq_iff_eq]
  constructor
  · rintro ⟨s,hs,rfl⟩
    exact (expand_iff m s (weight_doubled m hs)).mp hs
  · rintro ⟨hm,hs⟩
    have hw := weight_layout _ hm
    have e := expand_recover m t (by omega) hs
    have wr := expand_weight m (recoverMarked m t);rw [e] at wr
    refine ⟨recoverMarked m t,?_,e⟩
    apply (expand_iff m _ (by omega)).mpr
    simpa only [e] using And.intro hm hs

theorem ford_subset (m : ℕ) : (doubled m).length =
    ((layouts (m+2)).filter fun t => secondShort t==1).length := by
  simpa using (marked_permutation m).length_eq

private lemma second_bit (t : List Forest) : secondShort t=0 ∨ secondShort t=1 := by
  cases t with
  | nil => exact Or.inl rfl
  | cons a r => cases a with
    | nil => exact Or.inl rfl
    | node b f => cases b <;> simp [secondShort,firstShort,roots,rootLeaf]

theorem ford_weighted (m : ℕ) : ((doubled m).length:ℤ)=
    ∑ k∈Finset.Icc 2 ((m+4)/2),fordTriangle (m+2) k*((k-1:ℕ):ℤ) := by
  rw [ford_subset,←marked_triangle]
  induction layouts (m+2) with
  | nil => simp
  | cons h t ih =>
    rcases second_bit h with eq|eq <;> simp [eq,ih] <;> ring

end OMA.S_oeis_a354387

open OMA.S_oeis_a354387 in
theorem OMA.solution : type_of% @OMA.S_oeis_a354387.main :=
  ⟨fun n => ⟨nodup_layouts n,nodup_doubled n⟩,mem_layouts_iff,ford_subset,ford_weighted⟩
