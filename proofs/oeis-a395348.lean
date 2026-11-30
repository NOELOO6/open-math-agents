import OMAStatements.S_oeis_a395348
import Mathlib

namespace Conjectures.QueenSpiral
abbrev Point := ℤ × ℤ

def radius (n : ℕ) := (n.sqrt+1)/2
def start (r : ℕ) := (2*r-1)^2
def edge (r t : ℤ) : Point :=
  if t<2*r then (r,t-r+1) else if t<4*r then (3*r-1-t,r)
  else if t<6*r then (-r,5*r-1-t) else (t-7*r+1,-r)
def spiral (n : ℕ) : Point :=
  if n=0 then (0,0) else edge (radius n) (n-start (radius n) : ℕ)

theorem width {r : ℕ} (hr : 0<r) : start r+8*r=(2*r+1)^2 := by
  obtain ⟨s,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : r≠0)
  rw [start,show 2*s.succ-1=2*s+1 by omega]
  simp only [Nat.succ_eq_add_one];ring

theorem radius_pos {n : ℕ} (hn : 0<n) : 0<radius n := by
  have b : 1≤n.sqrt := Nat.le_sqrt'.mpr (by simp;omega)
  unfold radius;omega

theorem lower {n : ℕ} : start (radius n)≤n :=
  Nat.le_sqrt'.mp (by unfold radius;omega)

theorem upper (n : ℕ) : n<(2*radius n+1)^2 :=
  Nat.sqrt_lt'.mp (by unfold radius;omega)

theorem offset_lt {n : ℕ} (hn : 0<n) : n-start (radius n)<8*radius n := by
  have h:=upper n;rw [←width (radius_pos hn)] at h
  have:=lower (n:=n);omega

theorem small_radius {n r : ℕ} (h : n < start r) : radius n<r := by
  have q:=Nat.sqrt_lt'.mpr h
  change n.sqrt<2*r-1 at q;unfold radius;omega

theorem on_shell {r t : ℕ} (hr : 0<r) (ht : t<8*r) :
    radius (start r+t)=r := by
  have low := Nat.le_sqrt'.mpr (show (2*r-1)^2 ≤ start r+t by unfold start;omega)
  have high:=Nat.sqrt_lt'.mpr (show start r+t<(2*r+1)^2 by rw [←width hr];omega)
  unfold radius;omega

theorem shell_value {r t : ℕ} (hr : 0<r) (ht : t<8*r) :
    spiral (start r+t)=edge r t := by
  have p : 0<2*r-1 := by omega
  have q : 0 < start r := Nat.pow_pos p
  rw [spiral,if_neg (by omega),on_shell hr ht,Nat.add_sub_cancel_left]

def InSquare (r : ℤ) (p : Point) :=
  -r≤p.1 ∧ p.1≤r ∧ -r≤p.2 ∧ p.2≤r
def OnEdge (r : ℤ) (p : Point) :=
  p.1=r ∨ p.1=-r ∨ p.2=r ∨ p.2=-r

theorem bounded_edge {r t : ℤ} (hr : 0<r) (lo : 0≤t) (hi : t<8*r) :
    InSquare r (edge r t) ∧ OnEdge r (edge r t) := by
  unfold edge;split_ifs <;> simp [InSquare,OnEdge] <;> omega

theorem edge_inj {r t u : ℤ} (hr : 0<r) (ht : 0≤t) (ht' : t<8*r)
    (hu : 0≤u) (hu' : u<8*r) (h : edge r t=edge r u) : t=u := by
  unfold edge at h;split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> omega

theorem spiral_bounds (n : ℕ) :
    InSquare (radius n) (spiral n) ∧ OnEdge (radius n) (spiral n) := by
  by_cases z : n=0
  · subst n;norm_num [InSquare,OnEdge,radius,spiral]
  · rw [spiral,if_neg z]
    apply bounded_edge <;> first | exact_mod_cast radius_pos (by omega : 0<n) | positivity | exact_mod_cast offset_lt (by omega : 0<n)

theorem spiral_injective : Function.Injective spiral := by
  intro n m e
  obtain ⟨ni,ne⟩:=spiral_bounds n
  obtain ⟨mi,me⟩:=spiral_bounds m
  rw [←e] at mi me
  have same : radius n=radius m := by
    unfold InSquare at ni mi;unfold OnEdge at ne me;omega
  by_cases nz : n=0
  · subst n;have : radius 0=0 := rfl
    by_contra h;have :=radius_pos (n:=m) (by omega);omega
  by_cases mz : m=0
  · subst m;have : radius 0=0 := rfl
    have :=radius_pos (n:=n) (by omega);omega
  rw [spiral,if_neg nz,spiral,if_neg mz,←same] at e
  have hr:=radius_pos (n:=n) (by omega)
  have a:=offset_lt (n:=n) (by omega)
  have b:=offset_lt (n:=m) (by omega)
  have c:=lower (n:=n);have d:=lower (n:=m)
  rw [←same] at b d
  have eq:=edge_inj (by exact_mod_cast hr) (by positivity) (by exact_mod_cast a)
    (by positivity) (by exact_mod_cast b) e
  omega

end Conjectures.QueenSpiral

namespace Conjectures.QueenSpiral

def goodB (x : ℤ) := x≠-1 ∧ x≠2
def goodR (y : ℤ) := y≠0 ∧ y≠1
def bPoint (x : ℤ) : Point := (x,x%2)
def rCol (y : ℤ) : ℤ := if y%2=0 then -1 else 2
def rPoint (y : ℤ) : Point := (rCol y,y)
def attacks (p q : Point) := p.1=q.1 ∨ p.2=q.2 ∨ p.1-p.2=q.1-q.2 ∨ p.1+p.2=q.1+q.2

theorem attacks_symm {p q : Point} : attacks p q ↔ attacks q p := by unfold attacks;omega
theorem attacks_self (p : Point) : attacks p p := Or.inl rfl

theorem compatible {x y : ℤ} (hx : goodB x) (hy : goodR y) : ¬attacks (bPoint x) (rPoint y) := by
  unfold goodB at hx;unfold goodR at hy
  unfold attacks bPoint rPoint rCol
  split_ifs <;> dsimp <;> omega

theorem black_wrong {r x y : ℤ} (hr : 3≤r) (lx : -r≤x) (ux : x≤r)
    (row : y=0 ∨ y=1) (h : y≠x%2) :
    ∃ z,1-r≤z ∧ z≤r-1 ∧ goodR z ∧ attacks (x,y) (rPoint z) := by
  by_cases right : 2<x
  · use y+2-x
    unfold goodR attacks rPoint rCol
    split_ifs <;> dsimp <;> omega
  by_cases left : x< -2
  · use y+x+1
    unfold goodR attacks rPoint rCol
    split_ifs <;> dsimp <;> omega
  by_cases neg : x≤-1
  · use 2;norm_num [goodR,attacks,rPoint,rCol];omega
  · use -1;norm_num [goodR,attacks,rPoint,rCol];omega

theorem red_wrong {r x y : ℤ} (hr : 3≤r) (ly : -r≤y) (uy : y≤r)
    (hy : goodR y) (col : x=-1 ∨ x=2) (h : x≠rCol y) :
    ∃ z,1-r≤z ∧ z≤r ∧ goodB z ∧ attacks (x,y) (bPoint z) := by
  unfold rCol at h;unfold goodR at hy
  rcases col with h₁|h₂
  · subst x
    by_cases pos : 0<y
    · use y-2;unfold goodB attacks bPoint;dsimp;split_ifs at h <;> omega
    by_cases exc : y= -3
    · use 3;norm_num [goodB,attacks,bPoint];omega
    · use -1-y;unfold goodB attacks bPoint;dsimp;split_ifs at h <;> omega
  · subst x
    by_cases pos : 0<y
    · use 2-y;unfold goodB attacks bPoint;dsimp;split_ifs at h <;> omega
    by_cases zero : y=0
    · use 0;norm_num [goodB,attacks,bPoint];omega
    · use 2+y;unfold goodB attacks bPoint;dsimp;split_ifs at h <;> omega

def Inside (lo hi z : ℤ) := lo≤z ∧ z≤hi
def blackBlocked (bLo bHi rLo rHi : ℤ) (p : Point) :=
  (∃ x, Inside bLo bHi x ∧ goodB x ∧ p=bPoint x) ∨
  (∃ y, Inside rLo rHi y ∧ goodR y ∧ attacks p (rPoint y))
def redBlocked (bLo bHi rLo rHi : ℤ) (p : Point) :=
  (∃ y, Inside rLo rHi y ∧ goodR y ∧ p=rPoint y) ∨
  (∃ x, Inside bLo bHi x ∧ goodB x ∧ attacks p (bPoint x))

theorem black_coverage {r bLo bHi rLo rHi x y target : ℤ}
    (hr : 3≤r) (box : Inside (-r) r x) (rows : Inside rLo rHi y)
    (hist : rLo≤1-r ∧ r-1≤rHi) (cols : Inside bLo bHi x ∨ x=target)
    (earlier : (x,y)≠bPoint target) : blackBlocked bLo bHi rLo rHi (x,y) := by
  by_cases gy : goodR y
  · exact Or.inr ⟨y,rows,gy,Or.inr (Or.inl rfl)⟩
  by_cases gx : goodB x
  · by_cases same : y=x%2
    · left;refine ⟨x,?_,gx,by simp [bPoint,same]⟩
      rcases cols with a|a;exact a
      exfalso;apply earlier;simp [bPoint,←a,same]
    · obtain ⟨z,l,u,g,a⟩:=black_wrong hr box.1 box.2 (by unfold goodR at gy;omega) same
      exact Or.inr ⟨z,⟨by omega,by omega⟩,g,a⟩
  · unfold goodB at gx
    by_cases eq : x= -1
    · right;refine ⟨2,⟨by omega,by omega⟩,by norm_num [goodR,goodB],Or.inl ?_⟩;simpa [rPoint,rCol] using eq
    · right;refine ⟨-1,⟨by omega,by omega⟩,by norm_num [goodR,goodB],Or.inl ?_⟩;norm_num [rPoint,rCol];omega

theorem red_coverage {r bLo bHi rLo rHi x y target : ℤ}
    (hr : 3≤r) (box : Inside (-r) r y) (cols : Inside bLo bHi x)
    (hist : bLo≤1-r ∧ r≤bHi) (rows : Inside rLo rHi y ∨ y=target)
    (earlier : (x,y)≠rPoint target) : redBlocked bLo bHi rLo rHi (x,y) := by
  by_cases gx : goodB x
  · exact Or.inr ⟨x,cols,gx,Or.inl rfl⟩
  by_cases gy : goodR y
  · by_cases same : x=rCol y
    · left;refine ⟨y,?_,gy,by simp [rPoint,same]⟩
      rcases rows with a|a;exact a
      exfalso;apply earlier;simp [rPoint,←a,same]
    · obtain ⟨z,l,u,g,a⟩:=red_wrong hr box.1 box.2 gy (by unfold goodB at gx;omega) same
      exact Or.inr ⟨z,⟨by omega,by omega⟩,g,a⟩
  · unfold goodR at gy
    by_cases eq : y=0
    · right;refine ⟨0,⟨by omega,by omega⟩,by norm_num [goodR,goodB],Or.inr (Or.inl ?_)⟩;simpa [bPoint] using eq
    · right;refine ⟨1,⟨by omega,by omega⟩,by norm_num [goodR,goodB],Or.inr (Or.inl ?_)⟩;norm_num [bPoint];omega

end Conjectures.QueenSpiral

namespace Conjectures.QueenSpiral
inductive Side | right | top | left | bottom deriving DecidableEq, Repr

def offset (r : ℤ) : Side → ℤ
  | .right => r-1+r%2
  | .top => 3*r-1-rCol r
  | .left => 5*r-1-(-r)%2
  | .bottom => 7*r-1+rCol (-r)
def site (r : ℤ) : Side → Point
  | .right => bPoint r
  | .top => rPoint r
  | .left => bPoint (-r)
  | .bottom => rPoint (-r)
def index (r : ℕ) (s : Side) := start r+(offset r s).toNat

def prefixBox (r : ℤ) (p : Point) : Side → Prop
  | .right => Inside (1-r) r p.1 ∧ Inside (1-r) (r-1) p.2
  | .top => Inside (1-r) r p.1 ∧ Inside (1-r) r p.2
  | .left => Inside (-r) r p.1 ∧ Inside (1-r) r p.2
  | .bottom => Inside (-r) r p.1 ∧ Inside (-r) r p.2

theorem offset_bounds {r : ℤ} (hr : 3≤r) (s : Side) :
    0≤offset r s ∧ offset r s<8*r := by
  cases s <;> simp only [offset,rCol] <;> (try split_ifs) <;> omega

theorem edge_site {r : ℤ} (hr : 3≤r) (s : Side) : edge r (offset r s)=site r s := by
  have hb (y : ℤ) : -1≤rCol y ∧ rCol y≤2 := by unfold rCol;split <;> omega
  have h:=hb r;have g:=hb (-r)
  cases s with
  | right =>
    simp only [offset,edge,site,bPoint]
    erw [if_pos (show r-1+r%2<2*r by omega)]
    congr 1 <;> omega
  | top =>
    simp only [offset,edge,site,rPoint]
    erw [if_neg (show ¬(3*r-1-rCol r<2*r) by omega),if_pos (show 3*r-1-rCol r<4*r by omega)]
    congr 1 <;> omega
  | left =>
    simp only [offset,edge,site,bPoint]
    erw [if_neg (show ¬(5*r-1-(-r)%2<2*r) by omega),if_neg (show ¬(5*r-1-(-r)%2<4*r) by omega),if_pos (show 5*r-1-(-r)%2<6*r by omega)]
    congr 1 <;> omega
  | bottom =>
    simp only [offset,edge,site,rPoint]
    erw [if_neg (show ¬(7*r-1+rCol (-r)<2*r) by omega),if_neg (show ¬(7*r-1+rCol (-r)<4*r) by omega),if_neg (show ¬(7*r-1+rCol (-r)<6*r) by omega)]
    congr 1 <;> omega

theorem at_index {r : ℕ} (hr : 3≤r) (s : Side) : spiral (index r s)=site r s := by
  have h:=offset_bounds (r:=(r:ℤ)) (by exact_mod_cast hr) s
  rw [index,shell_value (by omega) (by omega),Int.toNat_of_nonneg h.1]
  exact edge_site (by exact_mod_cast hr) s

theorem earlier_edge {r t : ℤ} {s : Side} (hr : 3≤r) (lo : 0≤t) (hi : t<offset r s) :
    prefixBox r (edge r t) s := by
  cases s <;> simp only [offset,rCol] at hi <;>
    simp only [prefixBox,edge,Inside] <;> split_ifs at * <;> dsimp <;> omega

theorem earlier_box {r i : ℕ} (hr : 3≤r) {s : Side} (hi : i < index r s) :
    prefixBox r (spiral i) s := by
  by_cases old : i < start r
  · have small:=small_radius old
    obtain ⟨h,_⟩:=spiral_bounds i
    unfold InSquare at h
    cases s <;> simp only [prefixBox,Inside] <;> omega
  · let t:=i-start r
    have e : i=start r+t := by dsimp [t];omega
    have h:=offset_bounds (r:=(r:ℤ)) (by exact_mod_cast hr) s
    unfold index at hi
    have u : (t:ℤ)<offset r s := by omega
    rw [e,shell_value (by omega) (by omega)]
    exact earlier_edge (by exact_mod_cast hr) (by positivity) u

theorem earlier_ne {r i : ℕ} (hr : 3≤r) {s : Side} (hi : i < index r s) :
    spiral i≠site r s := by
  rw [←at_index hr s]
  exact fun eq => Nat.ne_of_lt hi (spiral_injective eq)

end Conjectures.QueenSpiral

namespace Conjectures.QueenSpiral
open Finset
open Classical
noncomputable section

structure State where
  black : Finset ℕ
  red : Finset ℕ

def legal (occupied enemy : Finset ℕ) (c : ℕ) :=
  c∉occupied ∧ ∀ e∈enemy,¬attacks (spiral c) (spiral e)
def nextCell (occupied enemy : Finset ℕ) : ℕ :=
  if h : ∃ c,legal occupied enemy c then Nat.find h else 0
def blackMove (s : State) := nextCell (s.black ∪ s.red) s.red
def afterBlack (s : State) : State := ⟨insert (blackMove s) s.black,s.red⟩
def redMove (s : State) := nextCell (s.black ∪ s.red) s.black
def afterRed (s : State) : State := ⟨s.black,insert (redMove s) s.red⟩
def state : ℕ → State
  | 0 => ⟨∅,∅⟩
  | n+1 => afterRed (afterBlack (state n))
def redTerm (n : ℕ) := redMove (afterBlack (state n))
def blackTerm (n : ℕ) := blackMove (state n)

theorem next_eq {occupied enemy : Finset ℕ} {c : ℕ} (hc : legal occupied enemy c)
    (small : ∀ i<c,¬legal occupied enemy i) : nextCell occupied enemy=c := by
  have h : ∃ i, legal occupied enemy i := ⟨c,hc⟩
  rw [nextCell,dif_pos h]
  exact le_antisymm (Nat.find_min' h hc) (by by_contra! b;exact small _ b (Nat.find_spec h))

def contains (f : Finset ℕ) (p : Point) := ∃ i∈f,spiral i=p
def spans (f : Finset ℕ) (shape : ℤ → Point) (ok : ℤ → Prop) (l u : ℤ) :=
  ∀ p, contains f p ↔ ∃ z,Inside l u z ∧ ok z ∧ p=shape z

structure Board (s : State) (bl bh rl rh : ℤ) : Prop where
  black : spans s.black bPoint goodB bl bh
  red : spans s.red rPoint goodR rl rh

theorem contains_iff (f : Finset ℕ) (i : ℕ) : contains f (spiral i) ↔ i∈f := by
  constructor
  · rintro ⟨j,h,e⟩;rwa [←spiral_injective e]
  · exact fun h => ⟨i,h,rfl⟩

theorem contains_insert (f : Finset ℕ) (p : Point) (i : ℕ) :
    contains (insert i f) p ↔ spiral i=p ∨ contains f p := by
  simp [contains]

theorem span_extend {f : Finset ℕ} {shape : ℤ → Point} {ok : ℤ → Prop}
    {l u l' u' z : ℤ} {i : ℕ} (old : spans f shape ok l u) (p : spiral i=shape z)
    (gz : ok z) (inter : ∀ x,Inside l' u' x ↔ x=z ∨ Inside l u x) :
    spans (insert i f) shape ok l' u' := by
  intro q;rw [contains_insert,p,old]
  constructor
  · rintro (e|⟨x,h,g,e⟩)
    · exact ⟨z,(inter _).mpr (Or.inl rfl),gz,e.symm⟩
    · exact ⟨x,(inter _).mpr (Or.inr h),g,e⟩
  · rintro ⟨x,h,g,e⟩
    rcases (inter x).mp h with rfl|a
    · exact Or.inl e.symm
    · exact Or.inr ⟨x,a,g,e⟩

theorem black_legal {s : State} {bl bh rl rh x : ℤ} {i : ℕ} (h : Board s bl bh rl rh)
    (eq : spiral i=bPoint x) (gx : goodB x) (out : ¬Inside bl bh x) :
    legal (s.black ∪ s.red) s.red i := by
  have safe (j : ℕ) (hj : j∈s.red) : ¬attacks (spiral i) (spiral j) := by
    obtain ⟨y,_,gy,e⟩:=(h.red _).mp ((contains_iff _ _).mpr hj)
    rw [eq,e];exact compatible gx gy
  refine ⟨?_,safe⟩
  intro hi;rcases mem_union.mp hi with a|a
  · obtain ⟨z,hz,_,e⟩:=(h.black _).mp ((contains_iff _ _).mpr a)
    have same : x=z := congrArg Prod.fst (eq.symm.trans e)
    exact out (same ▸ hz)
  · exact safe _ a (attacks_self _)

theorem red_legal {s : State} {bl bh rl rh y : ℤ} {i : ℕ} (h : Board s bl bh rl rh)
    (eq : spiral i=rPoint y) (gy : goodR y) (out : ¬Inside rl rh y) :
    legal (s.black ∪ s.red) s.black i := by
  have safe (j : ℕ) (hj : j∈s.black) : ¬attacks (spiral i) (spiral j) := by
    obtain ⟨x,_,gx,e⟩:=(h.black _).mp ((contains_iff _ _).mpr hj)
    rw [eq,e,attacks_symm];exact compatible gx gy
  refine ⟨?_,safe⟩
  intro hi;rcases mem_union.mp hi with a|a
  · exact safe _ a (attacks_self _)
  · obtain ⟨z,hz,_,e⟩:=(h.red _).mp ((contains_iff _ _).mpr a)
    have same : y=z := congrArg Prod.snd (eq.symm.trans e)
    exact out (same ▸ hz)

theorem black_illegal {s : State} {bl bh rl rh : ℤ} {i : ℕ} (h : Board s bl bh rl rh)
    (b : blackBlocked bl bh rl rh (spiral i)) : ¬legal (s.black ∪ s.red) s.red i := by
  intro g;rcases b with own|⟨y,inr,gy,a⟩
  · exact g.1 (mem_union_left _ ((contains_iff _ _).mp ((h.black _).mpr own)))
  · obtain ⟨j,hj,e⟩:=(h.red _).mpr ⟨y,inr,gy,rfl⟩
    exact g.2 j hj (e ▸ a)

theorem red_illegal {s : State} {bl bh rl rh : ℤ} {i : ℕ} (h : Board s bl bh rl rh)
    (b : redBlocked bl bh rl rh (spiral i)) : ¬legal (s.black ∪ s.red) s.black i := by
  intro g;rcases b with own|⟨x,inb,gx,a⟩
  · exact g.1 (mem_union_right _ ((contains_iff _ _).mp ((h.red _).mpr own)))
  · obtain ⟨j,hj,e⟩:=(h.black _).mpr ⟨x,inb,gx,rfl⟩
    exact g.2 j hj (e ▸ a)

end
end Conjectures.QueenSpiral

namespace Conjectures.QueenSpiral
open Finset

instance (p q : Point) : Decidable (attacks p q) := inferInstanceAs
  (Decidable (p.1=q.1 ∨ p.2=q.2 ∨ p.1-p.2=q.1-q.2 ∨ p.1+p.2=q.1+q.2))

instance (occ enemy : Finset ℕ) (c : ℕ) : Decidable (legal occ enemy c) :=
  inferInstanceAs (Decidable (c∉occ ∧ ∀ e∈enemy,¬attacks (spiral c) (spiral e)))
def allowed (occ enemy : Finset ℕ) (c : ℕ) : Bool := decide (legal occ enemy c)

theorem allowed_iff {occ enemy : Finset ℕ} {c : ℕ} :
    allowed occ enemy c=true ↔ legal occ enemy c := by simp [allowed]

theorem next_check {occ enemy : Finset ℕ} (c : ℕ)
    (h : (allowed occ enemy c && (List.range c).all (fun i => !allowed occ enemy i))=true) :
    nextCell occ enemy=c := by
  simp only [Bool.and_eq_true,List.all_eq_true,List.mem_range,Bool.not_eq_true'] at h
  apply next_eq (allowed_iff.mp h.1)
  intro i hi g;simpa [allowed_iff.mpr g] using h.2 i hi

noncomputable section
def b0 : State := ⟨∅,∅⟩
def b1 : State := ⟨{0},{9}⟩
def b2 : State := ⟨{2,0},{15,9}⟩
def b3 : State := ⟨{18,2,0},{21,15,9}⟩

theorem m0 : blackMove b0=0 := next_check _ (by decide +kernel)
theorem m1 : redMove (afterBlack b0)=9 := by
  simp only [redMove,afterBlack,m0];apply next_check;decide +kernel
theorem m2 : blackMove b1=2 := next_check _ (by decide +kernel)
theorem m3 : redMove (afterBlack b1)=15 := by
  simp only [redMove,afterBlack,m2];apply next_check;decide +kernel
theorem m4 : blackMove b2=18 := next_check _ (by decide +kernel)
theorem m5 : redMove (afterBlack b2)=21 := by
  simp only [redMove,afterBlack,m4];apply next_check;decide +kernel

theorem state_zero : state 0=b0 := rfl
theorem state_one : state 1=b1 := by
  change afterRed (afterBlack b0)=b1
  rw [afterRed,m1];simp only [afterBlack,m0];rfl
theorem state_two : state 2=b2 := by
  rw [state,state_one];rw [afterRed,m3];simp only [afterBlack,m2];rfl
theorem state_three : state 3=b3 := by
  rw [state,state_two];rw [afterRed,m5];simp only [afterBlack,m4];rfl

theorem base_board : Board (state 3) (-2) 2 (-2) 2 := by
  rw [state_three];constructor
  · intro p
    have h0 : spiral 0=bPoint 0 := by decide +kernel
    have h2 : spiral 2=bPoint 1 := by decide +kernel
    have h18 : spiral 18=bPoint (-2) := by decide +kernel
    simp only [b3,contains,mem_insert,mem_singleton]
    constructor
    · rintro ⟨j,(rfl|rfl|rfl),h⟩
      · exact ⟨-2,by norm_num [Inside],by norm_num [goodB],h.symm.trans h18⟩
      · exact ⟨1,by norm_num [Inside],by norm_num [goodB],h.symm.trans h2⟩
      · exact ⟨0,by norm_num [Inside],by norm_num [goodB],h.symm.trans h0⟩
    · rintro ⟨x,box,g,rfl⟩
      unfold Inside at box;unfold goodB at g
      rcases (show x= -2 ∨ x=1 ∨ x=0 by omega) with rfl|rfl|rfl
      · exact ⟨18,by simp,h18⟩
      · exact ⟨2,by simp,h2⟩
      · exact ⟨0,by simp,h0⟩
  · intro p
    have h9 : spiral 9=rPoint (-1) := by decide +kernel
    have h15 : spiral 15=rPoint 2 := by decide +kernel
    have h21 : spiral 21=rPoint (-2) := by decide +kernel
    simp only [b3,contains,mem_insert,mem_singleton]
    constructor
    · rintro ⟨j,(rfl|rfl|rfl),h⟩
      · exact ⟨-2,by norm_num [Inside],by norm_num [goodR],h.symm.trans h21⟩
      · exact ⟨2,by norm_num [Inside],by norm_num [goodR],h.symm.trans h15⟩
      · exact ⟨-1,by norm_num [Inside],by norm_num [goodR],h.symm.trans h9⟩
    · rintro ⟨y,box,g,rfl⟩
      unfold Inside at box;unfold goodR at g
      rcases (show y= -2 ∨ y=2 ∨ y= -1 by omega) with rfl|rfl|rfl
      · exact ⟨21,by simp,h21⟩
      · exact ⟨15,by simp,h15⟩
      · exact ⟨9,by simp,h9⟩

end
end Conjectures.QueenSpiral

namespace Conjectures.QueenSpiral
noncomputable section

theorem right_move {s : State} {r : ℕ} (hr : 3≤r)
    (b : Board s (1-r) (r-1) (1-r) (r-1)) :
    blackMove s=index r .right ∧ Board (afterBlack s) (1-r) r (1-r) (r-1) := by
  have gx : goodB (r:ℤ) := by unfold goodB;omega
  have eq : spiral (index r .right)=bPoint r := at_index hr _
  have win : blackMove s=index r .right := by
    apply next_eq (black_legal b eq gx (by unfold Inside;omega))
    intro i hi
    have box:=earlier_box hr hi
    change Inside (1-r) r (spiral i).1 ∧ Inside (1-r) (r-1) (spiral i).2 at box
    apply black_illegal b
    apply black_coverage (r:=(r:ℤ)) (x:=(spiral i).1) (y:=(spiral i).2) (target:=r) (by exact_mod_cast hr) _ box.2 (by omega) _ (earlier_ne hr hi)
    · obtain ⟨l,u⟩:=box.1;exact ⟨by omega,u⟩
    · obtain ⟨l,u⟩:=box.1;unfold Inside;omega
  refine ⟨win,⟨?_,b.red⟩⟩
  change spans (insert (blackMove s) s.black) bPoint goodB _ _
  rw [win];apply span_extend b.black eq gx;intro x;unfold Inside;omega

theorem top_move {s : State} {r : ℕ} (hr : 3≤r)
    (b : Board s (1-r) r (1-r) (r-1)) :
    redMove s=index r .top ∧ Board (afterRed s) (1-r) r (1-r) r := by
  have gy : goodR (r:ℤ) := by unfold goodR;omega
  have eq : spiral (index r .top)=rPoint r := at_index hr _
  have win : redMove s=index r .top := by
    apply next_eq (red_legal b eq gy (by unfold Inside;omega))
    intro i hi
    have box:=earlier_box hr hi
    change Inside (1-r) r (spiral i).1 ∧ Inside (1-r) r (spiral i).2 at box
    apply red_illegal b
    apply red_coverage (r:=(r:ℤ)) (x:=(spiral i).1) (y:=(spiral i).2) (target:=r) (by exact_mod_cast hr) _ box.1 (by omega) _ (earlier_ne hr hi)
    · obtain ⟨l,u⟩:=box.2;exact ⟨by omega,u⟩
    · obtain ⟨l,u⟩:=box.2;unfold Inside;omega
  refine ⟨win,⟨b.black,?_⟩⟩
  change spans (insert (redMove s) s.red) rPoint goodR _ _
  rw [win];apply span_extend b.red eq gy;intro x;unfold Inside;omega

theorem left_move {s : State} {r : ℕ} (hr : 3≤r)
    (b : Board s (1-r) r (1-r) r) :
    blackMove s=index r .left ∧ Board (afterBlack s) (-r:ℤ) r (1-r) r := by
  have gx : goodB (-(r:ℤ)) := by unfold goodB;omega
  have eq : spiral (index r .left)=bPoint (-r:ℤ) := at_index hr _
  have win : blackMove s=index r .left := by
    apply next_eq (black_legal b eq gx (by unfold Inside;omega))
    intro i hi
    have box:=earlier_box hr hi
    change Inside (-r:ℤ) r (spiral i).1 ∧ Inside (1-r) r (spiral i).2 at box
    apply black_illegal b
    apply black_coverage (r:=(r:ℤ)) (x:=(spiral i).1) (y:=(spiral i).2) (target:= -(r:ℤ)) (by exact_mod_cast hr) box.1 box.2 (by omega) _ (earlier_ne hr hi)
    obtain ⟨l,u⟩:=box.1;unfold Inside;omega
  refine ⟨win,⟨?_,b.red⟩⟩
  change spans (insert (blackMove s) s.black) bPoint goodB _ _
  rw [win];apply span_extend b.black eq gx;intro x;unfold Inside;omega

theorem bottom_move {s : State} {r : ℕ} (hr : 3≤r)
    (b : Board s (-r:ℤ) r (1-r) r) :
    redMove s=index r .bottom ∧ Board (afterRed s) (-r:ℤ) r (-r:ℤ) r := by
  have gy : goodR (-(r:ℤ)) := by unfold goodR;omega
  have eq : spiral (index r .bottom)=rPoint (-r:ℤ) := at_index hr _
  have win : redMove s=index r .bottom := by
    apply next_eq (red_legal b eq gy (by unfold Inside;omega))
    intro i hi
    have box:=earlier_box hr hi
    change Inside (-r:ℤ) r (spiral i).1 ∧ Inside (-r:ℤ) r (spiral i).2 at box
    apply red_illegal b
    apply red_coverage (r:=(r:ℤ)) (x:=(spiral i).1) (y:=(spiral i).2) (target:= -(r:ℤ)) (by exact_mod_cast hr) box.2 box.1 (by omega) _ (earlier_ne hr hi)
    obtain ⟨l,u⟩:=box.2;unfold Inside;omega
  refine ⟨win,⟨b.black,?_⟩⟩
  change spans (insert (redMove s) s.red) rPoint goodR _ _
  rw [win];apply span_extend b.red eq gy;intro x;unfold Inside;omega

end
end Conjectures.QueenSpiral

namespace Conjectures.QueenSpiral
noncomputable section

theorem ring_board (k : ℕ) : Board (state (2*k+3)) (1-(k+3:ℕ):ℤ) ((k+3:ℕ)-1:ℤ)
    (1-(k+3:ℕ):ℤ) ((k+3:ℕ)-1:ℤ) := by
  induction k with
  | zero => exact base_board
  | succ k ih =>
    have hr : 3≤k+3 := by omega
    have a:=(right_move hr ih).2
    have b:=(top_move hr a).2
    have c:=(left_move hr b).2
    have d:=(bottom_move hr c).2
    rw [show 2*k.succ+3=(2*k+3)+1+1 by omega,state,state]
    convert d using 1 <;> push_cast <;> ring

theorem first_round (k : ℕ) : blackTerm (2*k+3)=index (k+3) .right ∧
    redTerm (2*k+3)=index (k+3) .top := by
  have hr : 3≤k+3 := by omega
  obtain ⟨black,b⟩:=right_move hr (ring_board k)
  exact ⟨black,(top_move hr b).1⟩

theorem second_round (k : ℕ) : blackTerm (2*k+4)=index (k+3) .left ∧
    redTerm (2*k+4)=index (k+3) .bottom := by
  have hr : 3≤k+3 := by omega
  obtain ⟨_,a⟩:=right_move hr (ring_board k)
  obtain ⟨_,b⟩:=top_move hr a
  obtain ⟨black,c⟩:=left_move hr b
  have red:=(bottom_move hr c).1
  change blackMove (state ((2*k+3)+1))=_ ∧ redMove (afterBlack (state ((2*k+3)+1)))=_
  rw [state];exact ⟨black,red⟩

theorem index_cast {r : ℕ} (hr : 3≤r) (s : Side) :
    (index r s:ℤ)=(2*(r:ℤ)-1)^2+offset r s := by
  have h:=(offset_bounds (r:=(r:ℤ)) (by exact_mod_cast hr) s).1
  simp only [index,start,Nat.cast_add,Nat.cast_pow,Nat.cast_sub (by omega : 1≤2*r),
    Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,Int.toNat_of_nonneg h]

def increment : Side → ℕ
  | .right => 58
  | .top => 62
  | .left => 66
  | .bottom => 70

theorem shell_shift (k : ℕ) (s : Side) :
    index (k+2+3) s=index (k+3) s+16*k+increment s := by
  apply Int.ofNat_inj.mp
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_mul,index_cast (by omega),index_cast (by omega)]
  push_cast
  have p : ((k:ℤ)+2+3)%2=((k:ℤ)+3)%2 := by omega
  have m : (-((k:ℤ)+2+3))%2=(-((k:ℤ)+3))%2 := by omega
  have a : rCol ((k:ℤ)+2+3)=rCol ((k:ℤ)+3) := by simp only [rCol,p]
  have b : rCol (-((k:ℤ)+2+3))=rCol (-((k:ℤ)+3)) := by simp only [rCol,m]
  cases s <;> simp only [offset,increment,p,m,a,b] <;> norm_num <;> ring

theorem red_recurrence (n : ℕ) : redTerm (n+4)=redTerm n+8*n+38 := by
  by_cases h : n<3
  · interval_cases n
    · change redTerm (2*0+4)=redMove (afterBlack b0)+8*0+38
      rw [(second_round 0).2,m1];decide +kernel
    · change redTerm (2*1+3)=redTerm 1+8*1+38
      rw [(first_round 1).2,redTerm,state_one,m3];decide +kernel
    · change redTerm (2*1+4)=redTerm 2+8*2+38
      rw [(second_round 1).2,redTerm,state_two,m5];decide +kernel
  · let k:=(n-3)/2
    have e : n=2*k+3 ∨ n=2*k+4 := by dsimp [k];omega
    rcases e with e|e
    · rw [e,show 2*k+3+4=2*(k+2)+3 by omega,(first_round (k+2)).2,(first_round k).2,shell_shift]
      simp only [increment];omega
    · rw [e,show 2*k+4+4=2*(k+2)+4 by omega,(second_round (k+2)).2,(second_round k).2,shell_shift]
      simp only [increment];omega

theorem black_recurrence (n : ℕ) (hn : 2≤n) : blackTerm (n+4)=blackTerm n+8*n+34 := by
  by_cases h : n=2
  · subst n;change blackTerm (2*1+4)=blackTerm 2+8*2+34
    rw [(second_round 1).1,blackTerm,state_two,m4];decide +kernel
  · let k:=(n-3)/2
    have e : n=2*k+3 ∨ n=2*k+4 := by dsimp [k];omega
    rcases e with e|e
    · rw [e,show 2*k+3+4=2*(k+2)+3 by omega,(first_round (k+2)).1,(first_round k).1,shell_shift]
      simp only [increment];omega
    · rw [e,show 2*k+4+4=2*(k+2)+4 by omega,(second_round (k+2)).1,(second_round k).1,shell_shift]
      simp only [increment];omega
end
end Conjectures.QueenSpiral

namespace SpiralComparison
open Conjectures.QueenSpiral
namespace Registry
export OMA.S_oeis_a395348 (pos dirStep)
end Registry

private theorem start_succ (m : ℕ) : start (m+1) = (2*m+1)^2 := by
  rw [start, show 2*(m+1)-1=2*m+1 by omega]

private def direction (m t : ℕ) : Point :=
  if t < 2*m+1 then (0,1) else if t < 4*m+3 then (-1,0)
  else if t < 6*m+5 then (0,-1) else (1,0)

private theorem shell_direction (m t : ℕ) (ht : t < 8*m+8) :
    Registry.dirStep (start (m+1)+t) = direction m t := by
  let k := start (m+1)+t
  have sm : (2*m+1)^2 ≤ k := by dsimp [k]; rw [start_succ]; omega
  have cut : (2*m+2)^2 = start (m+1)+(4*m+3) := by rw [start_succ]; ring
  have top : (2*m+3)^2 = start (m+1)+(8*m+8) := by rw [start_succ]; ring
  have center1 : (2*m+1)*(2*m+1+1) = start (m+1)+(2*m+1) := by rw [start_succ]; ring
  have center2 : (2*m+2)*(2*m+2+1) = start (m+1)+(6*m+5) := by rw [start_succ]; ring
  have lo : 2*m+1 ≤ k.sqrt := Nat.le_sqrt'.mpr sm
  have hi : k.sqrt < 2*m+3 := Nat.sqrt_lt'.mpr (by dsimp [k]; rw [top]; omega)
  change OMA.S_oeis_a395348.dirStep k = _
  unfold OMA.S_oeis_a395348.dirStep direction
  by_cases h : t < 4*m+3
  · have upper : k.sqrt < 2*m+2 := Nat.sqrt_lt'.mpr (by dsimp [k]; rw [cut]; omega)
    have e : k.sqrt = 2*m+1 := by omega
    simp only [e, center1]
    dsimp [k]
    split_ifs <;> first | rfl | omega
  · have lower : 2*m+2 ≤ k.sqrt := Nat.le_sqrt'.mpr (by dsimp [k]; rw [cut]; omega)
    have e : k.sqrt = 2*m+2 := by omega
    simp only [e, center2]
    dsimp [k]
    split_ifs <;> first | rfl | omega

private theorem edge_shift (m t : ℕ) (ht : t+1 < 8*m+8) :
    edge (m+1 : ℕ) (t+1 : ℕ) = edge (m+1 : ℕ) t + direction m t := by
  unfold edge direction
  push_cast
  split_ifs <;> simp only [Prod.mk_add_mk,Prod.mk.injEq] <;> omega

private theorem spiral_step (k : ℕ) : spiral (k+1) = spiral k + Registry.dirStep k := by
  by_cases zero : k=0
  · subst k; decide +kernel
  let m := radius k - 1
  let t := k - start (radius k)
  have rad : radius k=m+1 := by have := radius_pos (by omega : 0<k); dsimp [m]; omega
  have decomp : k=start (m+1)+t := by
    dsimp [t]; rw [←rad]; have := lower (n:=k); omega
  have lt : t<8*(m+1) := by rw [←rad]; exact offset_lt (by omega)
  have at_k : spiral k=edge (m+1 : ℕ) t := decomp ▸ shell_value (by omega) lt
  have dir : Registry.dirStep k=direction m t := by
    conv_lhs => rw [decomp]
    exact shell_direction m t (by omega)
  rw [at_k, dir]
  by_cases last : t+1=8*(m+1)
  · have k1 : k+1=start (m+2)+0 := by
      rw [start_succ] at decomp ⊢
      have eq : (2*(m+1)+1)^2=(2*m+1)^2+8*(m+1) := by ring
      omega
    rw [k1,shell_value (by omega) (by omega)]
    unfold edge direction
    push_cast
    split_ifs <;> simp only [Prod.mk_add_mk,Prod.mk.injEq] <;> omega
  · have k1 : k+1=start (m+1)+(t+1) := by omega
    rw [k1,shell_value (by omega) (by omega)]
    exact edge_shift m t (by omega)

private theorem position (k : ℕ) : Registry.pos k = spiral k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (∑ i ∈ Finset.range (k+1), Registry.dirStep i) = _
    rw [Finset.sum_range_succ, ← Registry.pos, ih, spiral_step]

private theorem cells (own opp : List ℕ) :
    OMA.S_oeis_a395348.nextCell own opp =
    nextCell (own.toFinset ∪ opp.toFinset) opp.toFinset := by
  classical
  let valid := fun c => legal (own.toFinset ∪ opp.toFinset) opp.toFinset c
  have q : {c | c ∉ own ∧ c ∉ opp ∧ ∀ i ∈ opp, ¬ OMA.S_oeis_a395348.attacks c i}
      = {c | valid c} := by
    ext c
    simp only [valid, legal, Finset.mem_union, List.mem_toFinset, Set.mem_setOf_eq,
      OMA.S_oeis_a395348.attacks, attacks, position, not_or, and_assoc, or_comm, or_assoc, or_left_comm]
  unfold OMA.S_oeis_a395348.nextCell nextCell
  rw [q]
  by_cases ex : ∃ c, valid c
  · rw [dif_pos ex]
    exact Nat.sInf_def (s:={c | valid c}) ex
  · rw [dif_neg ex]
    have empty : {c | valid c} = ∅ := Set.eq_empty_iff_forall_notMem.mpr (fun c hc => ex ⟨c,hc⟩)
    rw [empty, Nat.sInf_empty]

private def board (s : List ℕ × List ℕ) : State := ⟨s.1.toFinset,s.2.toFinset⟩

private theorem rounds (n : ℕ) : board (OMA.S_oeis_a395348.game (2*n)) = state n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega, OMA.S_oeis_a395348.game, if_neg (by omega),
      OMA.S_oeis_a395348.game, if_pos (by omega)]
    rw [state, ← ih]
    simp only [board,afterBlack,afterRed,blackMove,redMove,List.toFinset_cons,cells]
    congr 2 <;> first | rfl | rw [Finset.union_comm]

private theorem black (n : ℕ) : OMA.S_oeis_a395348.a n = blackTerm n := by
  unfold OMA.S_oeis_a395348.a blackTerm blackMove
  rw [← rounds, cells]
  rfl

end SpiralComparison

theorem OMA.solution : type_of% @OMA.S_oeis_a395348.main := by
  intro n hn
  simp only [SpiralComparison.black]
  exact Conjectures.QueenSpiral.black_recurrence n hn
