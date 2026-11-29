import OMAStatements.S_oeis_a357097

/-!
# A357097 · Knuth multiplication respects Wythoff row labels

Peter Munn proposed a multiplication on the rows of the extended Wythoff
array in 2022. Its labels start at zero. The conjecture identifies the row
of the Knuth circle product of two positive integers with the product of
their zero-based row labels (OEIS A019586). The circle product here is
Knuth's original double sum over Zeckendorf digit positions.

An adjacent pair (j,k) has error j−φk. Advancing one column multiplies
the error by 1−φ. The row bases are floor((r+1)φ), r. Every positive
integer occurs in column two or later in exactly one row. The proof
constructs the base by reversing the recurrence, decreasing the sum of
the coordinates at each step.

For the canonical pair P(x)=(Zeckendorf left shift of x,x), the error
is strictly between φ−2 and φ−1. The OEIS pair product multiplies
these errors. Its second coordinate is Knuth's double sum by Fibonacci
addition. The width-one strip fixes its first coordinate, so the pair
product is precisely P(x circle y). Bilinearity under a column shift
then gives the stated equality of row labels.

Sources: https://oeis.org/A357097, https://oeis.org/A019586,
https://oeis.org/A101330. Donald E. Knuth, Fibonacci multiplication,
Applied Mathematics Letters 1 (1988), 57–60.
-/

namespace Conjectures.WythoffProduct

open OMA.S_oeis_a357097
open scoped goldenRatio
noncomputable section

def gap (p : ℤ × ℤ) : ℝ := (p.1:ℝ) - φ*p.2

theorem phi_eq : φ*φ=φ+1 := by nlinarith [Real.goldenRatio_sq]
theorem phi_bounds : 1.6 < φ ∧ φ < 1.7 := by
  constructor
  · by_contra! h; nlinarith [mul_nonneg (show 0 ≤ 1.6-φ by linarith) (show 0 ≤ φ+0.6 by linarith [Real.one_lt_goldenRatio]),phi_eq]
  · by_contra! h; nlinarith [mul_nonneg (show 0 ≤ φ-1.7 by linarith) (show 0 ≤ φ+0.7 by linarith [Real.one_lt_goldenRatio]),phi_eq]

theorem gap_step (p : ℤ × ℤ) : gap (step p)=(1-φ)*gap p := by
  simp [gap,step]
  nlinarith only [congrArg (· * (p.2:ℝ)) phi_eq]

theorem gap_base (r : ℕ) : φ-1 < gap (basePair r) ∧ gap (basePair r) ≤ φ := by
  have hl := Int.floor_le (((r:ℝ)+1)*φ)
  have hu := Int.lt_floor_add_one (((r:ℝ)+1)*φ)
  simp only [gap,basePair,Int.cast_natCast]
  constructor <;> linarith

theorem same_refl (p : ℤ × ℤ) : sameRow p p := ⟨0,0,rfl⟩
theorem same_symm {p q : ℤ × ℤ} : sameRow p q → sameRow q p := fun ⟨a,b,h⟩ => ⟨b,a,h.symm⟩
theorem same_trans {p q s : ℤ × ℤ} (h₁ : sameRow p q) (h₂ : sameRow q s) : sameRow p s := by
  obtain ⟨a,b,h⟩ := h₁
  obtain ⟨c,d,g⟩ := h₂
  refine ⟨c+a,b+d,?_⟩
  rw [Function.iterate_add_apply, h, ← Function.iterate_add_apply, Nat.add_comm c b,
    Function.iterate_add_apply, g, ← Function.iterate_add_apply]

theorem step_inj : Function.Injective step := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  simp only [step] at h₁ h₂
  exact Prod.ext h₂ (by dsimp; omega)

theorem gap_band_step {p : ℤ × ℤ} (h : φ-2 ≤ gap p ∧ gap p ≤ φ-1) :
    φ-2 ≤ gap (step p) ∧ gap (step p) ≤ φ-1 := by
  rw [gap_step]
  have h₁ := mul_le_mul_of_nonpos_left h.2 (show 1-φ≤0 by linarith [phi_bounds.1])
  have h₂ := mul_le_mul_of_nonpos_left h.1 (show 1-φ≤0 by linarith [phi_bounds.1])
  constructor <;> nlinarith [phi_eq, phi_bounds.2]

theorem gap_at_two (r : ℕ) (k : ℕ) :
    φ-2 ≤ gap ((step^[k+2]) (basePair r)) ∧ gap ((step^[k+2]) (basePair r)) ≤ φ-1 := by
  induction k with
  | zero =>
    change φ-2 ≤ gap (step (step (basePair r))) ∧ gap (step (step (basePair r))) ≤ φ-1
    rw [gap_step,gap_step,← mul_assoc,show (1-φ)*(1-φ)=2-φ by nlinarith [phi_eq]]
    obtain ⟨hl,hu⟩ := gap_base r
    have h₁ := mul_le_mul_of_nonneg_left hu (show 0 ≤ 2-φ by linarith [phi_bounds.2])
    have h₂ := mul_nonneg (show 0≤2-φ by linarith [phi_bounds.2]) (show 0≤gap (basePair r) by linarith [phi_bounds.1])
    constructor <;> nlinarith [phi_eq,phi_bounds.2]
  | succ k ih =>
    rw [show k+1+2=(k+2)+1 by omega, Function.iterate_succ_apply']
    exact gap_band_step ih

theorem base_unique (r s : ℕ) (hr : sameRow (basePair r) (basePair s)) : r=s := by
  have one (r s k : ℕ) (h : (step^[k]) (basePair r) = basePair s) : r=s := by
    obtain ⟨hr,_⟩ := gap_base r
    obtain ⟨hs,_⟩ := gap_base s
    match k with
    | 0 =>
      have hh : (r:ℤ) = (s:ℤ) := congrArg Prod.snd h
      exact_mod_cast hh
    | 1 =>
      change step (basePair r)=basePair s at h
      rw [← h,gap_step] at hs
      have hneg := mul_nonpos_of_nonpos_of_nonneg (show 1-φ≤0 by linarith [phi_bounds.1])
        (show 0≤gap (basePair r) by linarith [phi_bounds.1])
      linarith [phi_bounds.1]
    | k+2 =>
      have := (gap_at_two r k).2
      rw [h] at this
      linarith
  obtain ⟨a,b,h⟩ := hr
  rcases le_total a b with hle|hle
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [Function.iterate_add_apply] at h
    exact (one _ _ _ ((step_inj.iterate a) h).symm).symm
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [Function.iterate_add_apply] at h
    exact one _ _ _ ((step_inj.iterate b) h)

end

open OMA.S_oeis_a357097
open scoped goldenRatio
noncomputable section

/-- Move backwards until the pair is in columns one and zero of its row. -/
theorem normalize (j k : ℕ) (hn : 0 < j+k) (hl : -1 ≤ (j:ℝ)-φ*k) (hu : (j:ℝ)-φ*k ≤ φ) :
    ∃ r d : ℕ, (step^[d]) (basePair r) = ((j:ℤ),(k:ℤ)) := by
  by_cases hb : φ-1 < (j:ℝ)-φ*k
  · refine ⟨k,0,Prod.ext ?_ rfl⟩
    change ⌊((k:ℝ)+1)*φ⌋=(j:ℤ)
    apply Int.floor_eq_iff.mpr
    push_cast
    constructor <;> linarith
  · have hk : 0<k := by
      by_contra! ht
      have he : k=0 := by omega
      subst k
      simp only [Nat.cast_zero,mul_zero,sub_zero] at hb
      have hj : (1:ℝ) ≤ j := by exact_mod_cast (by omega : 1≤j)
      linarith [phi_bounds.2]
    have hkj : k ≤ j := by
      by_contra! h
      have hj : (j:ℝ)+1 ≤ k := by exact_mod_cast (by omega : j+1 ≤ k)
      have ht := mul_pos (show 0<φ-1 by linarith [phi_bounds.1]) (show 0<(k:ℝ) by exact_mod_cast hk)
      nlinarith
    have he : ((j-k : ℕ):ℝ) = (j:ℝ)-k := Nat.cast_sub hkj
    have hg : (k:ℝ)-φ*(j-k) = -φ*((j:ℝ)-φ*k) := by
      nlinarith only [congrArg (· * (k:ℝ)) phi_eq]
    have h₁ := mul_le_mul_of_nonpos_left (le_of_not_gt hb) (show -φ ≤ 0 by linarith [phi_bounds.1])
    have h₂ := mul_le_mul_of_nonpos_left hl (show -φ ≤ 0 by linarith [phi_bounds.1])
    obtain ⟨r,d,h⟩ := normalize k (j-k) (by omega) (by rw [he,hg]; nlinarith [phi_eq])
      (by rw [he,hg]; linarith)
    refine ⟨r,d+1,?_⟩
    rw [Function.iterate_succ_apply',h]
    simp only [step,Nat.cast_sub hkj]
    congr 1
    omega
termination_by j+k
decreasing_by omega

theorem row_exists_of_gap (j k : ℕ) (hk : 0<k)
    (hl : φ-2 < (j:ℝ)-φ*k) (hu : (j:ℝ)-φ*k < φ-1) :
    ∃ r d : ℕ, (step^[d+2]) (basePair r) = ((j:ℤ),(k:ℤ)) := by
  obtain ⟨r,d,h⟩ := normalize j k (by omega) (by linarith [phi_bounds.1]) (by linarith)
  have hg : gap ((j:ℤ),(k:ℤ)) = (j:ℝ)-φ*k := by simp [gap]
  have h₀ := (gap_base r).1
  match d with
  | 0 =>
    change basePair r = _ at h
    rw [h,hg] at h₀
    linarith
  | 1 =>
    change step (basePair r) = _ at h
    have he := gap_step (basePair r)
    rw [h,hg] at he
    have hlt := mul_lt_mul_of_neg_left h₀ (show 1-φ<0 by linarith [phi_bounds.1])
    nlinarith [phi_eq]
  | d+2 => exact ⟨r,d,h⟩

/-- Strip width one selects at most one integer first coordinate above a
fixed second coordinate whenever one pair is strictly inside the strip. -/
theorem pair_unique {p q : ℤ × ℤ} (hs : p.2=q.2)
    (hp : φ-2 < gap p ∧ gap p < φ-1)
    (hq : φ-2 ≤ gap q ∧ gap q ≤ φ-1) : p=q := by
  apply Prod.ext _ hs
  rcases lt_trichotomy p.1 q.1 with h|h|h
  · have h' : (p.1:ℝ)+1 ≤ q.1 := by exact_mod_cast (by omega : p.1+1≤q.1)
    simp only [gap,hs] at hp hq; linarith
  · exact h
  · have h' : (q.1:ℝ)+1 ≤ p.1 := by exact_mod_cast (by omega : q.1+1≤p.1)
    simp only [gap,hs] at hp hq; linarith
end

open OMA.S_oeis_a357097
open scoped goldenRatio
noncomputable section

def digitShift (l : List ℕ) : ℕ := (l.map (fun i => Nat.fib (i+1))).sum
def digitVal (l : List ℕ) : ℕ := (l.map Nat.fib).sum
def embed (x : ℕ) : ℤ × ℤ := (digitShift x.zeckendorf,x)
def errSum (l : List ℕ) : ℝ := (l.map (fun i => ψ^i)).sum

private theorem digits_gap (l : List ℕ) :
    (digitShift l : ℝ) - φ*digitVal l = errSum l := by
  induction l with
  | nil => simp [digitShift,digitVal,errSum]
  | cons i l ih =>
    change ((Nat.fib (i+1)+digitShift l:ℕ):ℝ)-φ*((Nat.fib i+digitVal l:ℕ):ℝ)=ψ^i+errSum l
    push_cast
    linarith only [ih,Real.fib_succ_sub_goldenRatio_mul_fib i]

private theorem stable {u : ℝ} (hu : -1<u ∧ u<φ) : -1 < ψ*u ∧ ψ*u < φ := by
  have hl := mul_lt_mul_of_neg_left hu.2 Real.goldenConj_neg
  have hh := mul_lt_mul_of_neg_left hu.1 Real.goldenConj_neg
  constructor <;> nlinarith [Real.goldenRatio_mul_goldenConj, Real.goldenRatio_add_goldenConj]
private theorem stable_pow (d : ℕ) {u : ℝ} (hu : -1<u ∧ u<φ) : -1<ψ^d*u ∧ ψ^d*u<φ := by
  induction d with
  | zero => simpa using hu
  | succ d ih => simpa [pow_succ',mul_assoc] using stable ih

/-- Distinct Fibonacci exponents at least k have conjugate sum ψ^k times
a number in (-1,φ). An occupied low exponent adds one after the shift. -/
private theorem scaled_bound (l : List ℕ) (h : l.Pairwise (·<·)) (k : ℕ) (hk : ∀ i ∈ l, k ≤ i) :
    ∃ u : ℝ, (-1<u ∧ u<φ) ∧ errSum l = ψ^k*u := by
  induction l generalizing k with
  | nil =>
    exact ⟨0,⟨by norm_num,Real.goldenRatio_pos⟩,by simp [errSum]⟩
  | cons a l ih =>
    obtain ⟨hhead,htail⟩ := List.pairwise_cons.mp h
    obtain ⟨v,hv,he⟩ := ih htail (a+1) (fun i hi => hhead _ hi)
    have hka := hk a (by simp)
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hka
    have hl := mul_lt_mul_of_neg_left hv.2 Real.goldenConj_neg
    have hh := mul_lt_mul_of_neg_left hv.1 Real.goldenConj_neg
    have hb : -1 < 1+ψ*v ∧ 1+ψ*v<φ := by
      constructor <;> nlinarith [Real.goldenRatio_mul_goldenConj,Real.goldenRatio_add_goldenConj]
    refine ⟨ψ^d*(1+ψ*v),stable_pow d hb,?_⟩
    change ψ^(k+d)+errSum l = _
    rw [he,pow_succ,pow_add]
    ring

private local instance : IsTrans ℕ (fun a b => b+2≤a) where
  trans _ _ _ _ _ := by omega

theorem embed_gap (x : ℕ) : φ-2 < gap (embed x) ∧ gap (embed x) < φ-1 := by
  have h := Nat.isZeckendorfRep_zeckendorf x
  rw [List.IsZeckendorfRep, List.isChain_iff_pairwise,List.pairwise_append] at h
  have hrev : x.zeckendorf.reverse.Pairwise (·<·) :=
    List.pairwise_reverse.mpr (h.1.imp (by intro a b hab; omega))
  obtain ⟨v,hv,he⟩ := scaled_bound x.zeckendorf.reverse hrev 2 (by
    intro i hi
    have hh := h.2.2 i (by simpa using hi) 0 (by simp)
    omega)
  have hr : errSum x.zeckendorf.reverse = errSum x.zeckendorf := by
    simp [errSum,List.map_reverse]
  have gv : digitVal x.zeckendorf = x := Nat.sum_zeckendorf_fib x
  have hd := digits_gap x.zeckendorf
  rw [gv,← hr,he] at hd
  have hp : 0<ψ^2 := sq_pos_of_neg Real.goldenConj_neg
  have hlo := mul_lt_mul_of_pos_left hv.1 hp
  have hup := mul_lt_mul_of_pos_left hv.2 hp
  have hq : ψ^2=2-φ := by linarith [Real.goldenConj_sq,Real.goldenRatio_add_goldenConj]
  rw [hq] at hd hlo hup
  simp only [gap,embed,Int.cast_natCast]
  constructor <;> nlinarith [phi_eq]

theorem atom_circle (i j : ℕ) : (Nat.fib (i+j):ℤ) =
    (Nat.fib (i+1):ℤ)*Nat.fib j + (Nat.fib i:ℤ)*Nat.fib (j+1) - (Nat.fib i:ℤ)*Nat.fib j := by
  cases j with
  | zero => simp
  | succ j =>
    rw [show i+(j+1)=i+j+1 by omega, Nat.fib_add, Nat.fib_add_two (n:=j)]
    push_cast; ring

private theorem circle_line (i : ℕ) (b : List ℕ) :
    ((b.map (fun j => Nat.fib (i+j))).sum:ℤ) =
    (Nat.fib (i+1):ℤ)*digitVal b + (Nat.fib i:ℤ)*digitShift b - (Nat.fib i:ℤ)*digitVal b := by
  induction b with
  | nil => simp [digitVal,digitShift]
  | cons j b ih =>
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,digitVal,digitShift] at ih ⊢
    rw [atom_circle,ih]; ring

private theorem circle_table (a b : List ℕ) :
    ((a.map (fun i => (b.map (fun j => Nat.fib (i+j))).sum)).sum:ℤ) =
    (digitShift a:ℤ)*digitVal b + (digitVal a:ℤ)*digitShift b - (digitVal a:ℤ)*digitVal b := by
  induction a with
  | nil => simp [digitVal,digitShift]
  | cons i a ih =>
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,digitVal,digitShift] at ih ⊢
    rw [circle_line,ih]; unfold digitVal digitShift; ring

theorem circle_coord (x y : ℕ) : (multiply (embed x) (embed y)).2 = (circle x y:ℤ) := by
  simpa [multiply,embed,circle,digitVal] using (circle_table x.zeckendorf y.zeckendorf).symm

end

open OMA.S_oeis_a357097
open scoped goldenRatio
noncomputable section

theorem multiply_gap (p q : ℤ × ℤ) : gap (multiply p q)=gap p*gap q := by
  simp [gap,multiply]
  nlinarith only [congrArg (· * ((p.2:ℝ)*(q.2:ℝ))) phi_eq]

theorem multiply_embed (x y : ℕ) : multiply (embed x) (embed y)=embed (circle x y) := by
  apply pair_unique (circle_coord x y) _ ⟨(embed_gap _).1.le,(embed_gap _).2.le⟩
  rw [multiply_gap]
  have bounds (x : ℕ) : |gap (embed x)| < φ-1 := by
    apply abs_lt.mpr
    obtain ⟨hl,hu⟩ := embed_gap x
    constructor <;> linarith [phi_bounds.1]
  have h₁ := mul_le_mul_of_nonneg_right (bounds x).le (abs_nonneg (gap (embed y)))
  have h₂ := mul_lt_mul_of_pos_left (bounds y) (show 0 < φ-1 by linarith [phi_bounds.1])
  have hh := h₁.trans_lt h₂
  rw [← abs_mul,show (φ-1)*(φ-1)=2-φ by nlinarith [phi_eq],abs_lt] at hh
  constructor <;> linarith [hh.1,hh.2,phi_bounds.1]

theorem circle_pos (x y : ℕ) (hx : 0<x) (hy : 0<y) : 0<circle x y := by
  have hshift (l : List ℕ) : digitVal l ≤ digitShift l := by
    induction l with
    | nil => rfl
    | cons i l ih => exact Nat.add_le_add (Nat.fib_mono (show i ≤ i + 1 by omega)) ih
  have h (x : ℕ) : (x:ℤ)≤digitShift x.zeckendorf := by
    have hh := hshift x.zeckendorf
    simpa [digitVal] using (show (digitVal x.zeckendorf:ℤ) ≤ digitShift x.zeckendorf by exact_mod_cast hh)
  have h₁ := mul_le_mul_of_nonneg_right (h x) (show (0:ℤ) ≤ y by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (h y) (show (0:ℤ) ≤ x by positivity)
  have h₃ : 0 < (x:ℤ)*y := mul_pos (by exact_mod_cast hx) (by exact_mod_cast hy)
  have hc := circle_coord x y
  simp only [multiply,embed] at hc
  omega

theorem mul_iter_left (p q : ℤ × ℤ) (k : ℕ) :
    multiply ((step^[k]) p) q = (step^[k]) (multiply p q) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    generalize (step^[k]) p = z
    apply Prod.ext <;> simp [step,multiply] <;> ring

theorem same_mul {p q p' q' : ℤ × ℤ} (hp : sameRow p p') (hq : sameRow q q') :
    sameRow (multiply p q) (multiply p' q') := by
  have comm (p q : ℤ × ℤ) : multiply p q = multiply q p := by
    apply Prod.ext <;> simp [multiply] <;> ring
  have left {u v : ℤ × ℤ} (h : sameRow u v) (w : ℤ × ℤ) : sameRow (multiply u w) (multiply v w) := by
    obtain ⟨a,b,h⟩ := h
    exact ⟨a,b,by rw [← mul_iter_left,← mul_iter_left,h]⟩
  apply same_trans (left hp q)
  rw [comm p' q,comm p' q']
  exact left hq p'

theorem same_of_inRow {x r : ℕ} (h : inRow x r) : sameRow (embed x) (basePair r) := by
  obtain ⟨d,h⟩ := h
  exact ⟨0,d+2,pair_unique h.symm (embed_gap x) (gap_at_two r d)⟩

theorem label (x : ℕ) (hx : 0<x) : ∃! r : ℕ, inRow x r := by
  have h := embed_gap x
  simp only [gap,embed,Int.cast_natCast] at h
  obtain ⟨r,d,he⟩ := row_exists_of_gap _ x hx h.1 h.2
  have hr : inRow x r := ⟨d,congrArg Prod.snd he⟩
  exact ⟨r,hr,fun s hs => base_unique s r (same_trans (same_symm (same_of_inRow hs)) (same_of_inRow hr))⟩

theorem product_iff (x y r s t : ℕ) (hx : 0<x) (hy : 0<y)
    (hr : inRow x r) (hs : inRow y s) :
    inRow (circle x y) t ↔ sameRow (multiply (basePair r) (basePair s)) (basePair t) := by
  have h := same_mul (same_of_inRow hr) (same_of_inRow hs)
  rw [multiply_embed] at h
  constructor
  · intro ht
    exact same_trans (same_symm h) (same_of_inRow ht)
  · intro ht
    obtain ⟨z,hz,_⟩ := label _ (circle_pos _ _ hx hy)
    obtain rfl := base_unique z t (same_trans (same_symm (same_of_inRow hz)) (same_trans h ht))
    exact hz

theorem munn : conjecture := by
  refine ⟨label,?_⟩
  intro x y hx hy r s hr hs
  exact ⟨circle_pos x y hx hy,fun t => product_iff x y r s t hx hy hr hs⟩

end

end Conjectures.WythoffProduct

theorem OMA.solution : type_of% @OMA.S_oeis_a357097.main := Conjectures.WythoffProduct.munn
