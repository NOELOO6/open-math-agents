import OMAStatements.S_oeis_a022344
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Ramsey’s Wythoff determinant theorem (A022344)

The eventual positive sign of every nonzero Fibonacci sequence has a
unique Wythoff row. The determinant of two sequences has multiplicative
absolute characteristic. Advancing the index in the second factor
negates and shifts the product, giving the same row for all indices.

Source: https://oeis.org/A022344
-/

namespace Ramsey
open scoped goldenRatio
noncomputable section
/-- The pair in columns one and zero of the extended Wythoff row with label r. -/
def basePair (r : ℕ) : ℤ × ℤ := (⌊((r:ℝ)+1)*Real.goldenRatio⌋,r)

/-- Advance adjacent entries by the Fibonacci recurrence. -/
def step (p : ℤ × ℤ) : ℤ × ℤ := (p.1+p.2,p.1)

/-- Two pairs in the same bi-infinite Fibonacci row have a common forward iterate. -/
def sameRow (p q : ℤ × ℤ) : Prop := ∃ a b : ℕ, (step^[a]) p = (step^[b]) q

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


end
end Ramsey

namespace Ramsey
open OMA.S_oeis_a022344
open scoped goldenRatio
noncomputable section

def pair (F : ℤ → ℤ) (i : ℤ) : ℤ × ℤ := (F (i+1), F i)

theorem pair_succ {F : ℤ → ℤ} (hF : IsFibSeq F) (i : ℤ) :
    pair F (i+1) = step (pair F i) := by
  apply Prod.ext
  · simpa only [pair,step,show i+1+1=i+2 by omega] using hF i
  · rfl

theorem pair_iter {F : ℤ → ℤ} (hF : IsFibSeq F) (i : ℤ) (k : ℕ) :
    pair F (i+k) = (step^[k]) (pair F i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, ← add_assoc, pair_succ hF, ih, Function.iterate_succ_apply']

theorem pair_same {F : ℤ → ℤ} (hF : IsFibSeq F) (i j : ℤ) :
    sameRow (pair F i) (pair F j) := by
  let t := max i j
  have hi : i ≤ t := le_max_left _ _
  have hj : j ≤ t := le_max_right _ _
  refine ⟨(t-i).toNat,(t-j).toNat,?_⟩
  rw [← pair_iter hF, ← pair_iter hF]
  congr 1; omega

theorem fib_ext_rec (a b : ℤ) : IsFibSeq (fibExt a b) := by
  intro i
  cases i with
  | ofNat k => change fibNat a b (k+2) = fibNat a b (k+1) + fibNat a b k; rfl
  | negSucc k =>
    match k with
    | 0 => change b = a + (b-a); ring
    | 1 => change a = (b-a) + (2*a-b); ring
    | k+2 =>
      change fibNeg a b k = fibNeg a b (k+1) + fibNeg a b (k+2)
      rw [fibNeg]; ring

theorem row_rec (r : ℕ) : IsFibSeq (wythoffRow r) := fib_ext_rec _ _
theorem row_pair (r : ℕ) : pair (wythoffRow r) 0 = basePair r := by
  apply Prod.ext
  · change ⌊((r+1:ℕ):ℝ)*φ⌋ = ⌊((r:ℝ)+1)*φ⌋
    push_cast
    rfl
  · rfl

theorem agreement {F G : ℤ → ℤ} (hF : IsFibSeq F) (hG : IsFibSeq G)
    {a b : ℤ} (h : pair F a = pair G b) (i : ℤ) : F (i+a) = G (i+b) := by
  let k := max 0 (-i)
  have hk : 0 ≤ k := le_max_left _ _
  have hi : 0 ≤ i+k := by dsimp [k]; omega
  suffices hp : pair F (i+a) = pair G (i+b) by exact congrArg Prod.snd hp
  apply step_inj.iterate k.toNat
  rw [← pair_iter hF, ← pair_iter hG]
  have e (j : ℤ) : i+j+(k.toNat:ℤ) = j+((i+k).toNat:ℤ) := by omega
  rw [e a,e b,pair_iter hF,pair_iter hG,h]

theorem row_of_same {F : ℤ → ℤ} (hF : IsFibSeq F) (i : ℤ) (r : ℕ)
    (hs : sameRow (pair F i) (basePair r)) : AppearsInRow F r := by
  obtain ⟨a,b,h⟩ := hs
  rw [← row_pair,← pair_iter hF,← pair_iter (row_rec r),zero_add] at h
  refine ⟨i+a-b,fun z => ?_⟩
  have hz := agreement hF (row_rec r) h (z-b)
  convert hz using 2 <;> omega

theorem same_of_row {F : ℤ → ℤ} (hF : IsFibSeq F) {r : ℕ} (h : AppearsInRow F r) :
    sameRow (pair F 0) (basePair r) := by
  obtain ⟨s,hs⟩ := h
  have hp : pair F s = basePair r := by
    rw [← row_pair]; apply Prod.ext
    · simpa [pair,add_comm] using hs 1
    · simpa [pair] using hs 0
  rw [← hp]; exact pair_same hF 0 s

theorem row_unique {F : ℤ → ℤ} (hF : IsFibSeq F) {r s : ℕ} (hr : AppearsInRow F r)
    (hs : AppearsInRow F s) : r=s :=
  base_unique _ _ (same_trans (same_symm (same_of_row hF hr)) (same_of_row hF hs))

theorem gap_iter (p : ℤ × ℤ) (k : ℕ) :
    gap ((step^[k]) p) = (1-φ)^k*gap p := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply',gap_step,ih,pow_succ]; ring

theorem find_row {F : ℤ → ℤ} (hF : IsFibSeq F) (he : EventuallyPos F) :
    ∃ r, AppearsInRow F r := by
  obtain ⟨i,hi⟩ := he
  let v := |gap (pair F i)|
  have hv : 0 ≤ v := abs_nonneg _
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (show 0 < (v+1)⁻¹ by positivity)
    (show |1-φ| < 1 by rw [abs_lt]; constructor <;> linarith [phi_bounds.1,phi_bounds.2])
  have hh : |1-φ|^k*(v+1) < 1 := (lt_div_iff₀ (by positivity : 0<v+1)).mp (by simpa only [one_div] using hk)
  have hm : |1-φ|^k*v < 1 := by nlinarith [pow_nonneg (abs_nonneg (1-φ)) k]
  have hgap : |gap (pair F (i+k))| < 1 := by
    rw [pair_iter hF,gap_iter,abs_mul,abs_pow]; exact hm
  obtain ⟨hl,hu⟩ := abs_lt.mp hgap
  let j := i+(k:ℤ)
  have hx := hi (j+1) (by dsimp [j]; omega)
  have hy := hi j (by dsimp [j]; omega)
  have ex : (((F (j+1)).toNat:ℕ):ℝ) = (F (j+1):ℝ) := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg (by omega)]
  have ey : (((F j).toNat:ℕ):ℝ) = (F j:ℝ) := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg (by omega)]
  obtain ⟨r,d,hd⟩ := normalize (F (j+1)).toNat (F j).toNat (by omega)
    (by rw [ex,ey]; exact hl.le)
    (by rw [ex,ey]; exact hu.le.trans (by linarith [phi_bounds.1]))
  refine ⟨r,row_of_same hF j r ⟨0,d,?_⟩⟩
  rw [hd]; simp [pair,Int.toNat_of_nonneg hx.le,Int.toNat_of_nonneg hy.le]

end
end Ramsey

namespace Ramsey
open OMA.S_oeis_a022344
open scoped goldenRatio
noncomputable section

def normQ (p : ℤ × ℤ) : ℤ := p.1 ^ 2 - p.1*p.2 - p.2^2

theorem norm_step (p : ℤ × ℤ) : normQ (step p) = -normQ p := by
  simp [normQ,step]; ring

theorem norm_iter (p : ℤ × ℤ) (k : ℕ) : (normQ ((step^[k]) p)).natAbs = (normQ p).natAbs := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',norm_step,Int.natAbs_neg,ih]

theorem norm_same {p q : ℤ × ℤ} (h : sameRow p q) : (normQ p).natAbs = (normQ q).natAbs := by
  obtain ⟨a,b,h⟩ := h
  rw [← norm_iter p a,h,norm_iter]

theorem base_norm (n : ℕ) : (normQ (basePair n)).natAbs = a022344 n := by
  simp [normQ,basePair,a022344,mul_comm]

theorem base_norm_pos (n : ℕ) : 0 < normQ (basePair n) := by
  let p := basePair n
  have h₁ : 0 < gap p := by linarith [(gap_base n).1,phi_bounds.1]
  have h₂ : 0 < gap p + (2*φ-1)*p.2 := by
    have hn : 0 ≤ (p.2:ℝ) := by dsimp [p,basePair]; positivity
    have hc : 0 ≤ 2*φ-1 := by linarith [phi_bounds.1]
    linarith [mul_nonneg hc hn]
  have he : ((normQ p:ℤ):ℝ) = gap p * (gap p + (2*φ-1)*p.2) := by
    simp only [normQ,gap,Int.cast_sub,Int.cast_mul,Int.cast_pow]
    nlinarith only [congrArg (· * ((p.2:ℝ)^2)) phi_eq]
  have hh : 0 < ((normQ p:ℤ):ℝ) := he.symm ▸ mul_pos h₁ h₂
  exact_mod_cast hh

theorem neg_rec {F : ℤ → ℤ} (hF : IsFibSeq F) : IsFibSeq (fun i => -F i) := by
  intro i; simp only [hF i]; ring

theorem pos_from_pair {F : ℤ → ℤ} (hF : IsFibSeq F) (i : ℤ) (hx : 0 < F i)
    (hy : 0 < F (i+1)) : EventuallyPos F := by
  refine ⟨i,fun t ht => ?_⟩
  have h (k : ℕ) : 0 < F (i+k) ∧ 0 < F (i+k+1) := by
    induction k with
    | zero => simpa using And.intro hx hy
    | succ k ih =>
      rw [Nat.cast_succ,← add_assoc]
      exact ⟨ih.2,by rw [show i+(k:ℤ)+1+1=i+k+2 by omega,hF]; omega⟩
  have e : i+((t-i).toNat:ℤ) = t := by omega
  simpa only [e] using (h (t-i).toNat).1

theorem sign_exclusive {F : ℤ → ℤ} (h : EventuallyPos F) (hn : EventuallyPos (fun i => -F i)) :
    False := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := hn
  have hp := ha (max a b) (le_max_left _ _)
  have hm := hb (max a b) (le_max_right _ _)
  dsimp at hm; omega

theorem orientation_aux {F : ℤ → ℤ} (hF : IsFibSeq F) (i : ℤ)
    (nonzero : F i ≠ 0 ∨ F (i+1) ≠ 0) : EventuallyPos F ∨ EventuallyPos (fun j => -F j) := by
  by_cases hp : 0 ≤ F i ∧ 0 ≤ F (i+1)
  · left
    have h₂ := hF i
    have h₃ : F (i+3) = F (i+2)+F (i+1) := by simpa only [show i+1+1=i+2 by omega,show i+1+2=i+3 by omega] using hF (i+1)
    apply pos_from_pair hF (i+2) <;> (try simp only [show i+2+1=i+3 by omega]) <;> omega
  by_cases hn : F i ≤ 0 ∧ F (i+1) ≤ 0
  · right
    have h₂ := hF i
    have h₃ : F (i+3) = F (i+2)+F (i+1) := by simpa only [show i+1+1=i+2 by omega,show i+1+2=i+3 by omega] using hF (i+1)
    apply pos_from_pair (neg_rec hF) (i+2) <;> (try simp only [show i+2+1=i+3 by omega]) <;> omega
  have h₂ := hF i
  by_cases hp' : 0 ≤ F (i+1) ∧ 0 ≤ F (i+2)
  · left
    have h₃ : F (i+3) = F (i+2)+F (i+1) := by simpa only [show i+1+1=i+2 by omega,show i+1+2=i+3 by omega] using hF (i+1)
    have h₄ : F (i+4) = F (i+3)+F (i+2) := by simpa only [show i+2+1=i+3 by omega,show i+2+2=i+4 by omega] using hF (i+2)
    apply pos_from_pair hF (i+3) <;> (try simp only [show i+3+1=i+4 by omega]) <;> omega
  by_cases hn' : F (i+1) ≤ 0 ∧ F (i+2) ≤ 0
  · right
    have h₃ : F (i+3) = F (i+2)+F (i+1) := by simpa only [show i+1+1=i+2 by omega,show i+1+2=i+3 by omega] using hF (i+1)
    have h₄ : F (i+4) = F (i+3)+F (i+2) := by simpa only [show i+2+1=i+3 by omega,show i+2+2=i+4 by omega] using hF (i+2)
    apply pos_from_pair (neg_rec hF) (i+3) <;> (try simp only [show i+3+1=i+4 by omega]) <;> omega
  exact orientation_aux hF (i+1) (by omega)
termination_by (F i).natAbs
decreasing_by
  have h : (F (i+1)).natAbs < (F i).natAbs := by omega
  exact h

end
end Ramsey

namespace Ramsey
open OMA.S_oeis_a022344
open scoped goldenRatio
noncomputable section

theorem char_pair {F : ℤ → ℤ} (hF : IsFibSeq F) : fibChar F = (normQ (pair F 0)).natAbs := by
  change (F 1 ^ 2 - F 0 * F 2).natAbs = (F 1 ^ 2 - F 1 * F 0 - F 0 ^ 2).natAbs
  rw [show F 2 = F 1 + F 0 from hF 0]
  congr 1; ring

theorem char_row {F : ℤ → ℤ} (hF : IsFibSeq F) {r : ℕ} (h : AppearsInRow F r) :
    fibChar F = a022344 r := by rw [char_pair hF,norm_same (same_of_row hF h),base_norm]

def detSeq (F G : ℤ → ℤ) (j i : ℤ) : ℤ := F i*G (j+1)-F (i+1)*G j

theorem det_rec {F : ℤ → ℤ} (hF : IsFibSeq F) (G : ℤ → ℤ) (j : ℤ) : IsFibSeq (detSeq F G j) := by
  intro i
  have h₂ := hF i
  have h₃ := hF (i+1)
  unfold detSeq
  rw [show i+2+1=i+1+2 by omega,h₃,h₂]; ring

theorem det_step {F G : ℤ → ℤ} (hF : IsFibSeq F) (hG : IsFibSeq G) (j i : ℤ) :
    detSeq F G (j+1) (i+1) = -detSeq F G j i := by
  unfold detSeq
  rw [show i+1+1=i+2 by omega,show j+1+1=j+2 by omega]
  rw [hF i,hG j]; ring

theorem det_char {F G : ℤ → ℤ} (hF : IsFibSeq F) (hG : IsFibSeq G) (j : ℤ) :
    fibChar (detSeq F G j) = fibChar F * fibChar G := by
  rw [char_pair (det_rec hF G j),char_pair hF,char_pair hG,
    norm_same (pair_same hG 0 j),← Int.natAbs_mul]
  congr 1
  simp only [normQ,pair,detSeq,zero_add]
  rw [show F (1+1) = F 1 + F 0 from hF 0]; ring

theorem row_positive (n : ℕ) : EventuallyPos (wythoffRow n) := by
  have hn : 0 < (basePair n).1 := by
    have hb := (gap_base n).1
    have hc : 0 ≤ (φ:ℝ)*(basePair n).2 := by
      unfold basePair; dsimp; positivity
    unfold gap at hb
    have hh : (0:ℝ) < (basePair n).1 := by linarith [phi_bounds.1]
    exact_mod_cast hh
  have h₁ : 0 < wythoffRow n 1 := by
    change 0 < (pair (wythoffRow n) 0).1; rwa [row_pair]
  have h₀ : 0 ≤ wythoffRow n 0 := by change 0 ≤ (n:ℤ); positivity
  exact pos_from_pair (row_rec n) 1 h₁ (by
    change 0 < wythoffRow n 2; rw [show wythoffRow n 2 = wythoffRow n 1 + wythoffRow n 0 from row_rec n 0]; omega)

theorem positive_of_row {F : ℤ → ℤ} {n : ℕ} (h : AppearsInRow F n) : EventuallyPos F := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := row_positive n
  refine ⟨b+a,fun t ht => ?_⟩
  have hh := ha (t-a)
  rw [show t-a+a=t by omega] at hh
  rw [hh]; apply hb; omega

theorem signed_transport {F G : ℤ → ℤ} {r : ℕ} {d : ℤ} (e : ∀ i, G (i+d) = -F i)
    (h : AppearsInRow F r ∨ AppearsInRow (fun i => -F i) r) :
    AppearsInRow G r ∨ AppearsInRow (fun i => -G i) r := by
  rcases h with ⟨s,hs⟩|⟨s,hs⟩
  · right; refine ⟨s+d,fun i => ?_⟩
    change -G (i+(s+d)) = _
    rw [← add_assoc,e,neg_neg,hs]
  · left; refine ⟨s+d,fun i => ?_⟩
    rw [← add_assoc,e]; exact hs i

theorem all_signed {F G : ℤ → ℤ} (hF : IsFibSeq F) (hG : IsFibSeq G) (j₀ : ℤ) (r : ℕ)
    (h : AppearsInRow (detSeq F G j₀) r) (j : ℤ) :
    AppearsInRow (detSeq F G j) r ∨ AppearsInRow (fun i => -detSeq F G j i) r := by
  induction j using Int.inductionOn' (b := j₀) with
  | zero => exact Or.inl h
  | succ j _ ih => exact signed_transport (det_step hF hG j) ih
  | pred j _ ih =>
    apply signed_transport (d := -1) _ ih
    intro i
    have hh := det_step hF hG (j-1) (i-1)
    rw [show j-1+1=j by omega,show i-1+1=i by omega] at hh
    change detSeq F G (j-1) (i-1) = -detSeq F G j i
    omega

end
end Ramsey

namespace Ramsey
open OMA.S_oeis_a022344
noncomputable section

theorem ramsey_classification {F : ℤ → ℤ} (hF : IsFibSeq F) (he : EventuallyPos F) :
    ∃! r, AppearsInRow F r ∧ fibChar F = a022344 r := by
  obtain ⟨r,hr⟩ := find_row hF he
  exact ⟨r,⟨hr,char_row hF hr⟩,fun s hs => row_unique hF hs.1 hr⟩

theorem ramsey_product {F G : ℤ → ℤ} (hF : IsFibSeq F) (hG : IsFibSeq G) {n m : ℕ}
    (hn : AppearsInRow F n) (hm : AppearsInRow G m) :
    ∃! p, a022344 p = a022344 n * a022344 m ∧
      (∃ j : ℤ, IsFibSeq (detSeq F G j) ∧ EventuallyPos (detSeq F G j) ∧
        AppearsInRow (detSeq F G j) p ∧ fibChar (detSeq F G j) = a022344 p) ∧
      (∀ j : ℤ, IsFibSeq (detSeq F G j) ∧ fibChar (detSeq F G j) = a022344 p ∧
        (AppearsInRow (detSeq F G j) p ∨ AppearsInRow (fun i => -detSeq F G j i) p)) := by
  let K := detSeq F G
  have hK (j : ℤ) : IsFibSeq (K j) := det_rec hF G j
  have hprod (j : ℤ) : fibChar (K j) = a022344 n * a022344 m := by
    rw [show fibChar (K j) = _ from det_char hF hG j,char_row hF hn,char_row hG hm]
  have a_pos (r : ℕ) : 0 < a022344 r := by
    rw [← base_norm,Int.natAbs_pos]; exact ne_of_gt (base_norm_pos r)
  have hc : 0 < fibChar (K 0) := (hprod 0).symm ▸ Nat.mul_pos (a_pos n) (a_pos m)
  have nz : K 0 0 ≠ 0 ∨ K 0 (0+1) ≠ 0 := by
    by_contra! hz
    change K 0 0 = 0 ∧ K 0 1 = 0 at hz
    simp [fibChar,hz.1,hz.2] at hc
  have pos : ∃ j, EventuallyPos (K j) := by
    rcases orientation_aux (hK 0) 0 nz with h|⟨t,ht⟩
    · exact ⟨0,h⟩
    · refine ⟨1,t+1,fun i hi => ?_⟩
      have he := det_step hF hG 0 (i-1)
      change K 1 (i-1+1) = -K 0 (i-1) at he
      rw [show i-1+1=i by omega] at he
      rw [he]; exact ht _ (by omega)
  obtain ⟨j,hj⟩ := pos
  obtain ⟨p,hp⟩ := find_row (hK j) hj
  have hcₚ := char_row (hK j) hp
  have hmₚ : a022344 p = a022344 n * a022344 m := hcₚ.symm.trans (hprod j)
  have hs := all_signed hF hG j p hp
  refine ⟨p,⟨hmₚ,⟨j,hK j,hj,hp,hcₚ⟩,fun l => ⟨hK l,(hprod l).trans hmₚ.symm,hs l⟩⟩,?_⟩
  rintro q ⟨_,⟨l,_,hl,hq,_⟩,_⟩
  rcases hs l with h|h
  · exact row_unique (hK l) hq h
  · exact (sign_exclusive hl (positive_of_row h)).elim

end
end Ramsey

theorem OMA.solution : type_of% @OMA.S_oeis_a022344.main :=
  ⟨fun _ hF he => Ramsey.ramsey_classification hF he,
   fun _ _ hF _ hG _ _ _ hn hm => Ramsey.ramsey_product hF hG hn hm⟩
