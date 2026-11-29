import OMAStatements.S_oeis_a338042

namespace OMA.S_oeis_a338042

open Finset

noncomputable def slope (α : ℝ) : ℝ := Real.cos α/Real.sin α

private lemma angle_bounds {n s : ℕ} (hs : s∈indices n) : 0 < angle n s ∧ angle n s < Real.pi := by
  have h := Finset.mem_Icc.mp hs
  have hn : 0 < n := by omega
  have h2 : 2*s < n := by omega
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hs' : 0 < (s:ℝ) := by exact_mod_cast h.1
  have ht : 2*(s:ℝ) < n := by exact_mod_cast h2
  constructor
  · unfold angle;positivity
  · rw [angle,div_lt_iff₀ hn'];nlinarith only [mul_lt_mul_of_pos_right ht Real.pi_pos]

private lemma slope_lt {a b : ℝ} (ha : 0 < a ∧ a < Real.pi) (hb : 0 < b ∧ b < Real.pi) :
    slope b < slope a ↔ a < b := by
  have order {u v : ℝ} (hu : 0 < u ∧ u < Real.pi) (hv : 0 < v ∧ v < Real.pi) (h : u < v) :
      slope v < slope u := by
    rw [slope,slope,div_lt_div_iff₀ (Real.sin_pos_of_pos_of_lt_pi hv.1 hv.2)
      (Real.sin_pos_of_pos_of_lt_pi hu.1 hu.2)]
    have pos := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr h) (show v-u < Real.pi by linarith)
    rw [Real.sin_sub] at pos;linarith
  constructor
  · intro h;by_contra! he
    rcases he.eq_or_lt with eq|lt
    · rw [eq] at h;exact lt_irrefl _ h
    · exact lt_asymm h (order hb ha lt)
  · exact order ha hb

private lemma slope_inj {a b : ℝ} (ha : 0 < a ∧ a < Real.pi) (hb : 0 < b ∧ b < Real.pi)
    (h : slope a=slope b) : a=b := by
  rcases lt_trichotomy a b with hl|hm|hr
  · have := (slope_lt ha hb).mpr hl;linarith
  · exact hm
  · have := (slope_lt hb ha).mpr hr;linarith

private lemma ray_line (x₀ α : ℝ) (p : Point) (hα : 0 < α ∧ α < Real.pi) (hp : 0 < p.2) :
    OnRay x₀ α p ↔ p.1=x₀+p.2*slope α := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2
  constructor
  · rintro ⟨r,_,hx,hy⟩;rw [hx,hy,slope];field_simp <;> ring
  · intro h
    refine ⟨p.2/Real.sin α,le_of_lt (div_pos hp hs),?_,?_⟩
    · rw [h,slope];ring
    · field_simp

private lemma angle_inj {n s t : ℕ} (hn : 0 < n) (h : angle n s=angle n t) : s=t := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  unfold angle at h
  have eq := (div_left_inj' hn').mp h
  have hh : (s:ℝ)=t := mul_left_cancel₀ (show (2*Real.pi:ℝ) ≠ 0 by positivity) eq
  exact_mod_cast hh

def pairs (n : ℕ) := ((indices n) ×ˢ (indices n)).filter (fun st => n < 2*(st.1+st.2))

@[simp] lemma mem_pairs {n s t : ℕ} : (s,t)∈pairs n ↔ s∈indices n ∧ t∈indices n ∧ n < 2*(s+t) := by
  simp [pairs,and_assoc]

private lemma cross_angles {n s t : ℕ} (hs : s∈indices n) (ht : t∈indices n) :
    slope (angle n t) < slope (Real.pi-angle n s) ↔ n < 2*(s+t) := by
  have as := angle_bounds hs;have at' := angle_bounds ht
  have nn := Finset.mem_Icc.mp hs
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [slope_lt ⟨by linarith,by linarith⟩ at',angle,angle]
  constructor
  · intro h
    have h' : Real.pi < (2*Real.pi*s+2*Real.pi*t)/n := by rw [add_div];linarith
    have h'' := (lt_div_iff₀ hn).mp h'
    have hh : (n:ℝ) < 2*((s:ℝ)+t) := by
      by_contra! he;have := mul_le_mul_of_nonneg_left he Real.pi_pos.le;nlinarith
    exact_mod_cast hh
  · intro h
    have hh : (n:ℝ) < 2*((s:ℝ)+t) := by exact_mod_cast h
    have h' : Real.pi < (2*Real.pi*s+2*Real.pi*t)/n := by
      apply (lt_div_iff₀ hn).mpr
      nlinarith only [mul_lt_mul_of_pos_left hh Real.pi_pos]
    rw [add_div] at h';linarith

noncomputable def meet (n : ℕ) (st : ℕ×ℕ) : Point :=
  let l := slope (Real.pi-angle n st.1)
  let r := slope (angle n st.2)
  let y := 2/(l-r)
  (-1+y*l,y)

private lemma meet_lines {n s t : ℕ} (h : (s,t)∈pairs n) :
    let p := meet n (s,t)
    0 < p.2 ∧ p.1= -1+p.2*slope (Real.pi-angle n s) ∧ p.1=1+p.2*slope (angle n t) := by
  obtain ⟨hs,ht,hh⟩ := mem_pairs.mp h
  have hp := sub_pos.mpr ((cross_angles hs ht).mpr hh)
  refine ⟨div_pos (by norm_num) hp,rfl,?_⟩
  dsimp [meet];field_simp <;> ring

noncomputable def upper (n : ℕ) : Finset Point := by classical exact (pairs n).image (meet n)

theorem upper_crossing (n : ℕ) (p : Point) : p∈upper n ↔ UpperCrossing n p := by
  classical
  constructor
  · intro h;obtain ⟨⟨s,t⟩,hst,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hs,ht,_⟩ := mem_pairs.mp hst
    obtain ⟨hy,hl,hr⟩ := meet_lines hst
    have ha := angle_bounds hs
    exact ⟨hy,⟨s,hs,(ray_line _ _ _ ⟨by linarith,by linarith⟩ hy).mpr hl⟩,
      ⟨t,ht,(ray_line _ _ _ (angle_bounds ht) hy).mpr hr⟩⟩
  · rintro ⟨hy,⟨s,hs,hsl⟩,t,ht,htr⟩
    have ha := angle_bounds hs
    have hl := (ray_line _ _ _ ⟨by linarith,by linarith⟩ hy).mp hsl
    have hr := (ray_line _ _ _ (angle_bounds ht) hy).mp htr
    have he : p.2*(slope (Real.pi-angle n s)-slope (angle n t))=2 := by linarith
    have hdiff : 0 < slope (Real.pi-angle n s)-slope (angle n t) := by
      by_contra! h;have := mul_nonpos_of_nonneg_of_nonpos hy.le h;linarith
    have hst := mem_pairs.mpr ⟨hs,ht,(cross_angles hs ht).mp (sub_pos.mp hdiff)⟩
    have yy := (eq_div_iff hdiff.ne').mpr he
    apply Finset.mem_image.mpr
    exact ⟨(s,t),hst,Prod.ext (by simpa [meet,←yy] using hl.symm) (by simp [meet,←yy])⟩

private lemma unique_left {n s t : ℕ} {p : Point} (hp : 0 < p.2) (hs : s∈indices n) (ht : t∈indices n)
    (h1 : OnRay (-1) (Real.pi-angle n s) p) (h2 : OnRay (-1) (Real.pi-angle n t) p) : s=t := by
  have as := angle_bounds hs;have at' := angle_bounds ht
  have hα : 0 < Real.pi-angle n s ∧ Real.pi-angle n s < Real.pi := ⟨by linarith,by linarith⟩
  have hβ : 0 < Real.pi-angle n t ∧ Real.pi-angle n t < Real.pi := ⟨by linarith,by linarith⟩
  have h := (ray_line _ _ _ hα hp).mp h1
  have h' := (ray_line _ _ _ hβ hp).mp h2
  have eq := slope_inj hα hβ (mul_left_cancel₀ hp.ne' (show p.2*_ = p.2*_ by linarith [h,h']))
  have hg := Finset.mem_Icc.mp hs
  exact angle_inj (n:=n) (by omega) (by linarith)

private lemma unique_right {n s t : ℕ} {p : Point} (hp : 0 < p.2) (hs : s∈indices n) (ht : t∈indices n)
    (h1 : OnRay 1 (angle n s) p) (h2 : OnRay 1 (angle n t) p) : s=t := by
  have h := (ray_line _ _ _ (angle_bounds hs) hp).mp h1
  have h' := (ray_line _ _ _ (angle_bounds ht) hp).mp h2
  have eq := slope_inj (angle_bounds hs) (angle_bounds ht)
    (mul_left_cancel₀ hp.ne' (show p.2*_ = p.2*_ by linarith [h,h']))
  have hg := Finset.mem_Icc.mp hs
  exact angle_inj (n:=n) (by omega) eq

private lemma meet_rays {n s t : ℕ} (h : (s,t)∈pairs n) :
    let p := meet n (s,t)
    OnRay (-1) (Real.pi-angle n s) p ∧ OnRay 1 (angle n t) p := by
  obtain ⟨hs,ht,_⟩ := mem_pairs.mp h
  obtain ⟨hy,hl,hr⟩ := meet_lines h
  have a := angle_bounds hs
  exact ⟨(ray_line _ _ _ ⟨by linarith,by linarith⟩ hy).mpr hl,
    (ray_line _ _ _ (angle_bounds ht) hy).mpr hr⟩

theorem meet_injective (n : ℕ) : Set.InjOn (meet n) (pairs n) := by
  rintro ⟨s,t⟩ h ⟨u,v⟩ h' he
  obtain ⟨hs,ht,_⟩ := mem_pairs.mp h
  obtain ⟨hu,hv,_⟩ := mem_pairs.mp h'
  have hy := (meet_lines h).1
  have hr := meet_rays h
  have hr' := meet_rays h'
  simp only at hr hr'
  rw [←he] at hr'
  exact Prod.ext (unique_left hy hs hu hr.1 hr'.1) (unique_right hy ht hv hr.2 hr'.2)

theorem upper_card (n : ℕ) : (upper n).card=(pairs n).card := by
  classical
  exact Finset.card_image_of_injOn (meet_injective n)

noncomputable def vertices (n : ℕ) : Finset Point := by
  classical
  exact insert (-1,0) (insert (1,0) (upper n ∪ (upper n).image reflect))

private lemma upper_positive {n : ℕ} {p : Point} (h : p∈upper n) : 0 < p.2 :=
  ((upper_crossing n p).mp h).1

theorem vertex_count (n : ℕ) : (vertices n).card=2+2*(pairs n).card := by
  classical
  have dis : Disjoint (upper n) ((upper n).image reflect) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq;obtain ⟨q,hmem,he⟩ := Finset.mem_image.mp hq
    rw [←he] at hp
    have h1 := upper_positive (n:=n) hp;have h2 := upper_positive (n:=n) hmem
    change 0 < -q.2 at h1;linarith
  have mid (x : ℝ) : (x,0)∉upper n ∪ (upper n).image reflect := by
    intro h;rcases Finset.mem_union.mp h with h|h
    · exact (lt_irrefl 0) (upper_positive (n:=n) h)
    · obtain ⟨q,hq,he⟩ := Finset.mem_image.mp h
      have hy := congrArg Prod.snd he
      have hpos := upper_positive (n:=n) hq
      change -q.2=0 at hy;linarith
  have inj : Function.Injective reflect := by
    rintro ⟨x,y⟩ ⟨u,v⟩ h
    simpa [reflect,Prod.mk.injEq] using h
  rw [vertices,Finset.card_insert_of_notMem (by norm_num [mid]),Finset.card_insert_of_notMem (mid _),
    Finset.card_union_of_disjoint dis,Finset.card_image_of_injective _ inj,upper_card];omega

noncomputable def cuts (n : ℕ) (left : Bool) (s : ℕ) : Finset Point := by
  classical
  exact (upper n).filter (fun p => if left then OnRay (-1) (Real.pi-angle n s) p else OnRay 1 (angle n s) p)

noncomputable def edges (n : ℕ) :=
  2+(if n%2=0 then 1 else 0)+
    2*(∑ s∈indices n,(((cuts n true s).card+1)+((cuts n false s).card+1)))

private lemma count_cuts (n : ℕ) (side : Bool) :
    ∑ s∈indices n,(cuts n side s).card=(upper n).card := by
  classical
  have partition : (indices n).biUnion (cuts n side)=upper n := by
    ext p;constructor
    · intro hp;obtain ⟨s,hs,hp⟩ := Finset.mem_biUnion.mp hp
      exact (Finset.mem_filter.mp hp).1
    · intro hp
      obtain ⟨hy,⟨s,hs,hl⟩,t,ht,hr⟩ := (upper_crossing n p).mp hp
      cases side
      · exact Finset.mem_biUnion.mpr ⟨t,ht,Finset.mem_filter.mpr ⟨hp,hr⟩⟩
      · exact Finset.mem_biUnion.mpr ⟨s,hs,Finset.mem_filter.mpr ⟨hp,hl⟩⟩
  rw [←partition,Finset.card_biUnion]
  intro s hs t ht hne;apply Finset.disjoint_left.mpr
  intro p hp hq
  have hp' := Finset.mem_filter.mp hp
  have hq' := Finset.mem_filter.mp hq
  have hy := upper_positive (n:=n) hp'.1
  apply hne;cases side
  · exact unique_right hy hs ht hp'.2 hq'.2
  · exact unique_left hy hs ht hp'.2 hq'.2

theorem edge_count (n : ℕ) :
    edges n=2+(if n%2=0 then 1 else 0)+4*(indices n).card+4*(pairs n).card := by
  unfold edges
  simp only [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,mul_one,count_cuts,upper_card]
  omega

private lemma slices (n : ℕ) : (pairs n).card=
    ∑ s∈indices n,((indices n).filter (fun t => n < 2*(s+t))).card := by
  simp only [pairs,Finset.card_eq_sum_ones,Finset.sum_filter,Finset.sum_product]

private lemma slice_count (n s : ℕ) (hs : s∈indices n) :
    ((indices n).filter (fun t => n < 2*(s+t))).card=(n-1)/2+1-(n/2+1-s) := by
  have h := Finset.mem_Icc.mp hs
  have eq : (indices n).filter (fun t => n < 2*(s+t))=Icc (n/2+1-s) ((n-1)/2) := by
    ext t;simp only [indices,Finset.mem_filter,Finset.mem_Icc];omega
  rw [eq,Nat.card_Icc]

private lemma interval_succ (r : ℕ) (f : ℕ → ℕ) :
    ∑ s∈Icc 1 r,f s=∑ j∈range r,f (j+1) := by
  apply Finset.sum_bij (fun s _ => s-1)
  · intro s hs;have := Finset.mem_Icc.mp hs;simp;omega
  · intro a ha b hb hh;simp at ha hb;omega
  · intro b hb;simp at hb;exact ⟨b+1,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
  · intro a ha;simp at ha;rw [show a-1+1=a by omega]

private lemma indices_odd (r : ℕ) : indices (2*r+1)=Icc 1 r := by
  unfold indices;rw [show (2*r+1-1)/2=r by omega]

private lemma indices_even (r : ℕ) : indices (2*r+2)=Icc 1 r := by
  unfold indices;rw [show (2*r+2-1)/2=r by omega]

theorem crossing_odd (r : ℕ) : 2*(pairs (2*r+1)).card=r*(r+1) := by
  rw [slices]
  have h : ∑ s∈indices (2*r+1),((indices (2*r+1)).filter (fun t => 2*r+1 < 2*(s+t))).card=
      ∑ s∈Icc 1 r,s := by
    rw [←indices_odd];apply Finset.sum_congr rfl;intro s hs
    rw [slice_count _ _ hs];rw [indices_odd] at hs;simp at hs;omega
  rw [h,interval_succ]
  have hs := Finset.sum_range_id_mul_two (r+1)
  rw [Finset.sum_range_succ' (n:=r)] at hs;simp only [add_zero,Nat.add_sub_cancel] at hs
  rw [Nat.mul_comm (r+1) r] at hs
  omega

theorem crossing_even (r : ℕ) : 2*(pairs (2*r+2)).card=r*(r-1) := by
  rw [slices]
  have h : ∑ s∈indices (2*r+2),((indices (2*r+2)).filter (fun t => 2*r+2 < 2*(s+t))).card=
      ∑ s∈Icc 1 r,(s-1) := by
    rw [←indices_even];apply Finset.sum_congr rfl;intro s hs
    rw [slice_count _ _ hs];rw [indices_even] at hs;simp at hs;omega
  rw [h,interval_succ]
  simp only [Nat.add_sub_cancel];rw [Nat.mul_comm 2,Finset.sum_range_id_mul_two]

noncomputable def V (n : ℕ) := if n=0 then 0 else (vertices n).card

noncomputable def E (n : ℕ) := if n=0 then 0 else edges n

theorem vertex_odd (r : ℕ) : V (2*r+1)=2+r*(r+1) := by
  rw [V,if_neg (by omega),vertex_count,crossing_odd]

theorem vertex_even (r : ℕ) : V (2*r+2)=2+r*(r-1) := by
  rw [V,if_neg (by omega),vertex_count,crossing_even]

theorem edge_odd (r : ℕ) : E (2*r+1)=2+4*r+2*r*(r+1) := by
  rw [E,if_neg (by omega),edge_count,indices_odd,Nat.card_Icc,if_neg (by omega)]
  have := crossing_odd r;nlinarith [show r+1-1=r by omega]

theorem edge_even (r : ℕ) : E (2*r+2)=3+4*r+2*r*(r-1) := by
  rw [E,if_neg (by omega),edge_count,indices_even,Nat.card_Icc,if_pos (by omega)]
  have := crossing_even r;nlinarith [show r+1-1=r by omega]

theorem vertex_closed (n : ℕ) (hn : 0 < n) :
    4*(V n:ℤ)=if n%2=1 then (n:ℤ)^2+7 else (n:ℤ)^2-6*n+16 := by
  by_cases he : n%2=1
  · let r := n/2
    have h : n=2*r+1 := by dsimp [r];omega
    rw [if_pos he,h,vertex_odd];push_cast;ring
  · let r := n/2-1
    have h : n=2*r+2 := by dsimp [r];omega
    rw [if_neg he,h,vertex_even];cases r <;> simp <;> push_cast <;> ring

theorem edge_closed (n : ℕ) (hn : 0 < n) :
    2*(E n:ℤ)=if n%2=1 then (n:ℤ)^2+4*n-1 else (n:ℤ)^2-2*n+6 := by
  by_cases he : n%2=1
  · let r := n/2
    have h : n=2*r+1 := by dsimp [r];omega
    rw [if_pos he,h,edge_odd];push_cast;ring
  · let r := n/2-1
    have h : n=2*r+2 := by dsimp [r];omega
    rw [if_neg he,h,edge_even];cases r <;> simp <;> push_cast <;> ring

theorem both_rec (n : ℕ) (hn : 0 < n) :
    (V (n+5):ℤ)=V (n+4)+2*(V (n+3):ℤ)-2*(V (n+2):ℤ)-V (n+1)+V n ∧
    (E (n+5):ℤ)=E (n+4)+2*(E (n+3):ℤ)-2*(E (n+2):ℤ)-E (n+1)+E n := by
  have v0 := vertex_closed n (by omega)
  have e0 := edge_closed n (by omega)
  have v1 := vertex_closed (n+1) (by omega)
  have e1 := edge_closed (n+1) (by omega)
  have v2 := vertex_closed (n+2) (by omega)
  have e2 := edge_closed (n+2) (by omega)
  have v3 := vertex_closed (n+3) (by omega)
  have e3 := edge_closed (n+3) (by omega)
  have v4 := vertex_closed (n+4) (by omega)
  have e4 := edge_closed (n+4) (by omega)
  have v5 := vertex_closed (n+5) (by omega)
  have e5 := edge_closed (n+5) (by omega)
  by_cases h : n%2=1
  · rw [if_pos (by omega)] at v0 e0
    rw [if_neg (by omega)] at v1 e1
    rw [if_pos (by omega)] at v2 e2
    rw [if_neg (by omega)] at v3 e3
    rw [if_pos (by omega)] at v4 e4
    rw [if_neg (by omega)] at v5 e5
    push_cast at *;constructor <;> linarith
  · rw [if_neg (by omega)] at v0 e0
    rw [if_pos (by omega)] at v1 e1
    rw [if_neg (by omega)] at v2 e2
    rw [if_pos (by omega)] at v3 e3
    rw [if_neg (by omega)] at v4 e4
    rw [if_pos (by omega)] at v5 e5
    push_cast at *;constructor <;> linarith

open PowerSeries

private def back (a : ℕ → ℕ) (n k : ℕ) : ℤ := if k ≤ n then a (n-k) else 0

private lemma coeff_den (a : ℕ → ℕ) (n : ℕ) :
    coeff n (series a*commonDen)=a n-back a n 1-2*back a n 2+2*back a n 3+back a n 4-back a n 5 := by
  have h : series a*commonDen=series a-series a*X^1-(series a*X^2+series a*X^2)+
      (series a*X^3+series a*X^3)+series a*X^4-series a*X^5 := by unfold commonDen;ring
  rw [h];simp only [map_sub,map_add,coeff_mul_X_pow',series,coeff_mk,back];ring

private lemma high_coeff (a : ℕ → ℕ) (n : ℕ) (hn : 5 < n)
    (hr : (a n:ℤ)=a (n-1)+2*(a (n-2):ℤ)-2*(a (n-3):ℤ)-a (n-4)+a (n-5)) :
    coeff n (series a*commonDen)=0 := by
  rw [coeff_den];simp [back,show 1 ≤ n by omega,show 2 ≤ n by omega,show 3 ≤ n by omega,
    show 4 ≤ n by omega,show 5 ≤ n by omega];linarith

theorem vertex_recurrence (n : ℕ) (hn : 5 < n) :
    (V n:ℤ)=V (n-1)+2*(V (n-2):ℤ)-2*(V (n-3):ℤ)-V (n-4)+V (n-5) := by
  have h := (both_rec (n-5) (by omega)).1
  simpa only [show n-5+1=n-4 by omega,show n-5+2=n-3 by omega,show n-5+3=n-2 by omega,show n-5+4=n-1 by omega,show n-5+5=n by omega] using h

theorem vertex_gf : series V*commonDen=2*X*(1-X^2-X^3+2*X^4) := by
  have h0 : V 0=0 := by simp [V]
  have h1 : V 1=2 := by simpa using vertex_odd 0
  have h2 : V 2=2 := by simpa using vertex_even 0
  have h3 : V 3=4 := by simpa using vertex_odd 1
  have h4 : V 4=2 := by simpa using vertex_even 1
  have h5 : V 5=8 := by simpa using vertex_odd 2
  have pol : (2*X*(1-X^2-X^3+2*X^4):S)=(X^1+X^1)-(X^3+X^3)-(X^4+X^4)+(X^5+X^5+X^5+X^5) := by ring
  rw [pol];ext n;by_cases h : n ≤ 5
  · rw [coeff_den];interval_cases n <;> norm_num [back,coeff_X,coeff_X_pow,h0,h1,h2,h3,h4,h5]
  · rw [high_coeff _ _ (by omega) (vertex_recurrence n (by omega))]
    simp [coeff_X,coeff_X_pow,show n ≠ 1 by omega,show n ≠ 3 by omega,show n ≠ 4 by omega,show n ≠ 5 by omega]

theorem edge_recurrence (n : ℕ) (hn : 5 < n) :
    (E n:ℤ)=E (n-1)+2*(E (n-2):ℤ)-2*(E (n-3):ℤ)-E (n-4)+E (n-5) := by
  have h := (both_rec (n-5) (by omega)).2
  simpa only [show n-5+1=n-4 by omega,show n-5+2=n-3 by omega,show n-5+3=n-2 by omega,show n-5+4=n-1 by omega,show n-5+5=n by omega] using h

theorem edge_gf : series E*commonDen=X*(2+X+3*X^2-5*X^3+3*X^4) := by
  have h0 : E 0=0 := by simp [E]
  have h1 : E 1=2 := by simpa using edge_odd 0
  have h2 : E 2=3 := by simpa using edge_even 0
  have h3 : E 3=10 := by simpa using edge_odd 1
  have h4 : E 4=7 := by simpa using edge_even 1
  have h5 : E 5=22 := by simpa using edge_odd 2
  have pol : (X*(2+X+3*X^2-5*X^3+3*X^4):S)=(X^1+X^1)+(X^2)+(X^3+X^3+X^3)-(X^4+X^4+X^4+X^4+X^4)+(X^5+X^5+X^5) := by ring
  rw [pol];ext n;by_cases h : n ≤ 5
  · rw [coeff_den];interval_cases n <;> norm_num [back,coeff_X,coeff_X_pow,h0,h1,h2,h3,h4,h5]
  · rw [high_coeff _ _ (by omega) (edge_recurrence n (by omega))]
    simp [coeff_X,coeff_X_pow,show n ≠ 1 by omega,show n ≠ 2 by omega,show n ≠ 3 by omega,show n ≠ 4 by omega,show n ≠ 5 by omega]

def geometricCuts (n : ℕ) (left : Bool) (s : ℕ) : Set Point := {p |
  UpperCrossing n p ∧ (if left then OnRay (-1) (Real.pi-angle n s) p else OnRay 1 (angle n s) p)}

noncomputable def graphE (n : ℕ) := if n=0 then 0 else
  2+(if n%2=0 then 1 else 0)+
  2*(∑ s∈indices n,(((geometricCuts n true s).ncard+1)+((geometricCuts n false s).ncard+1)))

private lemma reflect_twice (p : Point) : reflect (reflect p)=p := by cases p;simp [reflect]

theorem vertex_set_exact (n : ℕ) : (vertices n:Set Point)=geometricVertices n := by
  classical
  ext p
  simp only [vertices,Finset.mem_coe,Finset.mem_insert,Finset.mem_union,Finset.mem_image,
    geometricVertices,Set.mem_setOf_eq,upper_crossing]
  have h : (∃ a,UpperCrossing n a ∧ reflect a=p) ↔ UpperCrossing n (reflect p) := by
    constructor
    · rintro ⟨a,ha,rfl⟩;rwa [reflect_twice]
    · intro ha;exact ⟨reflect p,ha,reflect_twice p⟩
  rw [h]

theorem cuts_exact (n : ℕ) (side : Bool) (s : ℕ) :
    (cuts n side s:Set Point)=geometricCuts n side s := by
  classical
  ext p;simp [cuts,geometricCuts,upper_crossing]

theorem geometric_vertex_count : graphV=V := by
  funext n;simp [graphV,V,←vertex_set_exact]

theorem geometric_edge_count : graphE=E := by
  funext n;simp [graphE,E,edges,←cuts_exact]

end OMA.S_oeis_a338042

open OMA.S_oeis_a338042 in
theorem OMA.solution : type_of% @OMA.S_oeis_a338042.main := by
  rw [geometric_vertex_count]
  exact ⟨vertex_closed, vertex_recurrence, vertex_gf⟩
