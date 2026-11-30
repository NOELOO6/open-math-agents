import OMAReductions.R_oeis_a258022_R1

/-! A kernel-checked bound through ten billion. The certificate partitions the input range and checks short integer coefficient rectangles in unimodular bases. -/
namespace TangentFixed
open Real

theorem pole (x : ℝ) (hn : 2 ≤ x) (ht : x-1 < tan x) (hu : tan x ≤ x+1) :
    ∃ j : ℤ, 0 ≤ j ∧
      1/(x+2) < (2*(j:ℝ)+1)*π/2-x ∧ (2*(j:ℝ)+1)*π/2-x < 1/(x-1) := by
  let j : ℤ := ⌊x/π + 1/2⌋
  have hj₁ : (j:ℝ) ≤ x/π+1/2 := Int.floor_le _
  have hj₂ : x/π+1/2 < (j:ℝ)+1 := Int.lt_floor_add_one _
  have h₁ : ((j:ℝ)-1/2)*π ≤ x := (le_div_iff₀ pi_pos).mp (by linarith)
  have h₂ : x < ((j:ℝ)+1/2)*π := (div_lt_iff₀ pi_pos).mp (by linarith)
  let y := x-(j:ℝ)*π
  have hty : tan y=tan x := Real.tan_sub_int_mul_pi ..
  have hpos : 0 < tan x := by linarith
  have hyl : -(π/2) < y := by
    have hl : -(π/2) ≤ y := by dsimp [y]; linarith
    refine lt_of_le_of_ne hl ?_
    intro he
    rw [←he] at hty
    simp at hty
    linarith
  have hyu : y < π/2 := by dsimp [y]; linarith
  have hy : arctan (tan x)=y := by rw [←hty]; exact arctan_tan hyl hyu
  let d := arctan ((tan x)⁻¹)
  have hd : 0 < d := arctan_pos.mpr (inv_pos.mpr hpos)
  have he : (2*(j:ℝ)+1)*π/2-x=d := by
    dsimp [d]
    rw [arctan_inv_of_pos hpos,hy]
    dsimp [y];ring
  have hsin : sin d = 1/√(1+tan x^2) := by
    dsimp [d]
    rw [arctan_inv_of_pos hpos,sin_pi_div_two_sub,cos_arctan,one_div]
  have hs : √(1+tan x^2) < x+2 := by
    apply (Real.sqrt_lt' (by linarith)).mpr
    nlinarith [sq_le_sq' (show -(x+1) ≤ tan x by linarith) hu]
  have hbound := Real.sin_lt hd
  rw [hsin] at hbound
  have hj : 0 ≤ j := Int.floor_nonneg.mpr (by positivity)
  refine ⟨j,hj,?_,?_⟩
  · rw [he]
    exact (one_div_lt_one_div_of_lt (by positivity) hs).trans hbound
  · rw [he]
    have hh := lt_tan hd (arctan_lt_pi_div_two _)
    rw [show tan d = (tan x)⁻¹ from tan_arctan _] at hh
    exact hh.trans (by rw [←one_div]; exact one_div_lt_one_div_of_lt (by linarith) ht)

theorem floor_band (n : ℕ) (hn : 2 ≤ n)
    (h : ⌊tan (n:ℝ)⌋=(n:ℤ) ∨ ⌊tan (-(n:ℝ))⌋= -(n:ℤ)) :
    ∃ j : ℤ, 0 ≤ j ∧ 1/((n:ℝ)+2) < (2*(j:ℝ)+1)*π/2-n ∧
      (2*(j:ℝ)+1)*π/2-n < 1/((n:ℝ)-1) := by
  apply pole _ (by exact_mod_cast hn)
  · rcases h with h|h
    · have := Int.floor_le (tan (n:ℝ)); rw [h] at this; push_cast at this; linarith
    · have := Int.lt_floor_add_one (tan (-(n:ℝ))); rw [h,tan_neg] at this; push_cast at this; linarith
  · rcases h with h|h
    · have := Int.lt_floor_add_one (tan (n:ℝ)); rw [h] at this; push_cast at this; linarith
    · have := Int.floor_le (tan (-(n:ℝ))); rw [h,tan_neg] at this; push_cast at this; linarith
end TangentFixed
namespace TangentFixed
open Real
def S : ℤ := 10^20
def A : ℤ := 314159265358979323846
def B : ℤ := 314159265358979323847

def Box (l h p q : ℤ) : Prop :=
  2*l ≤ p ∧ p ≤ 2*h ∧ 0 < q ∧ q ≤ h ∧ p % 2=0 ∧ q % 2=1 ∧
  2*S < (B*q-S*p)*(h+2) ∧ (A*q-S*p)*(l-1) < 2*S
instance (l h p q : ℤ) : Decidable (Box l h p q) := by unfold Box; infer_instance

theorem box_of_pole {n : ℕ} {j l h : ℤ} (hn : 2 ≤ n) (hj : 0 ≤ j)
    (hl : 2 ≤ l) (hln : l ≤ n) (hnh : (n:ℤ) ≤ h)
    (hlo : 1/((n:ℝ)+2) < (2*(j:ℝ)+1)*π/2-n)
    (hhi : (2*(j:ℝ)+1)*π/2-n < 1/((n:ℝ)-1)) : Box l h (2*n) (2*j+1) := by
  let q : ℤ := 2*j+1
  have hq : 0 < q := by dsimp [q]; omega
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  have hnR : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hlR : (2:ℝ) ≤ l := by exact_mod_cast hl
  have hlnR : (l:ℝ) ≤ n := by exact_mod_cast hln
  have hnhR : (n:ℝ) ≤ h := by exact_mod_cast hnh
  have hn1 : (0:ℝ) < n-1 := by linarith
  have hn2 : (0:ℝ) < n+2 := by linarith
  have eq : (q:ℝ)=2*(j:ℝ)+1 := by simp [q]
  rw [←eq] at hlo hhi
  have hd : (0:ℝ) < (q:ℝ)*π/2-n := (by positivity : (0:ℝ) < 1/((n:ℝ)+2)).trans hlo
  have hsmall : (q:ℝ)*π/2-n < 1 := hhi.trans_le ((div_le_one hn1).mpr (by linarith))
  have hqleR : (q:ℝ) ≤ n := by
    by_contra! h
    have h' : (n:ℤ) < q := by exact_mod_cast h
    have hz : (n:ℤ)+1 ≤ q := by omega
    have hr : (n:ℝ)+1 ≤ q := by exact_mod_cast hz
    nlinarith [mul_pos hqR (sub_pos.mpr pi_gt_three)]
  have hqle : q ≤ (n:ℤ) := by exact_mod_cast hqleR
  have loPi : (A:ℝ) < (S:ℝ)*π := by
    norm_num [A,S]; linarith [pi_gt_d20]
  have hiPi : (S:ℝ)*π < (B:ℝ) := by
    norm_num [B,S]; linarith [pi_lt_d20]
  have hS : (0:ℝ) < (S:ℝ) := by norm_num [S]
  have lo' := (div_lt_iff₀ hn2).mp hlo
  have hi' := (lt_div_iff₀ hn1).mp hhi
  have hloB : 2*(S:ℝ) < ((B:ℝ)*(q:ℝ)-(S:ℝ)*(2*n))*((h:ℝ)+2) := by
    have step := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hiPi hqR) hn2
    have step' := mul_nonneg (le_of_lt (show 0 < (B:ℝ)*q-(S:ℝ)*(2*n) by
      nlinarith [mul_pos hS hd,mul_lt_mul_of_pos_right hiPi hqR])) (sub_nonneg.mpr hnhR)
    nlinarith [mul_lt_mul_of_pos_left lo' hS]
  have hhiA : ((A:ℝ)*(q:ℝ)-(S:ℝ)*(2*n))*((l:ℝ)-1) < 2*(S:ℝ) := by
    have hl1 : (0:ℝ) < l-1 := by linarith
    have step := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right loPi hqR) hl1
    have step' := mul_nonneg (le_of_lt (mul_pos hS hd)) (sub_nonneg.mpr hlnR)
    nlinarith [mul_lt_mul_of_pos_left hi' hS]
  change Box l h (2*n) q
  refine ⟨by omega,by omega,hq,by omega,by omega,by dsimp [q]; omega,?_,?_⟩
  · exact_mod_cast hloB
  · exact_mod_cast hhiA

noncomputable def clears (l h u v w f sign loA hiA loB hiB : ℤ) : Bool :=
  decide (∀ a ∈ Finset.Icc loA hiA, ∀ b ∈ Finset.Icc loB hiB,
    ¬ Box l h (sign*(w*b-u*a)) (sign*(f*b-v*a)))

theorem clear {l h p q u v w f sign loA hiA loB hiB : ℤ}
    (hc : clears l h u v w f sign loA hiA loB hiB = true)
    (hab : loA ≤ w*q-f*p ∧ w*q-f*p ≤ hiA)
    (hbb : loB ≤ u*q-v*p ∧ u*q-v*p ≤ hiB)
    (hp : sign*(w*(u*q-v*p)-u*(w*q-f*p))=p)
    (hq : sign*(f*(u*q-v*p)-v*(w*q-f*p))=q) : ¬ Box l h p q := by
  simp only [clears,decide_eq_true_eq] at hc
  simpa only [hp,hq] using hc _ (Finset.mem_Icc.mpr hab) _ (Finset.mem_Icc.mpr hbb)
end TangentFixed
namespace TangentFixed
private theorem block_2 (p q : ℤ) : ¬ Box 2 3 p q := by
  intro hx
  have ⟨_,_,hq0,hq1,_,_,hlo,hhi⟩ := hx
  norm_num [A,B,S] at hlo hhi
  have ha : (-1) ≤ 3*q-1*p ∧ 3*q-1*p ≤ 2 := by
    constructor <;> linarith only [hq0,hq1,hlo,hhi]
  have hb : 0 ≤ 22*q-7*p ∧ 22*q-7*p ≤ 15 := by
    constructor <;> linarith only [hq0,hq1,hlo,hhi]
  exact clear (by decide +kernel : clears 2 3 22 7 3 1 1 (-1) 2 0 15=true) ha hb (by ring) (by ring) hx

private theorem block_4 (p q : ℤ) : ¬ Box 4 7 p q := by
  intro hx
  have ⟨_,_,hq0,hq1,_,_,hlo,hhi⟩ := hx
  norm_num [A,B,S] at hlo hhi
  have ha : (-1) ≤ 3*q-1*p ∧ 3*q-1*p ≤ 1 := by
    constructor <;> linarith only [hq0,hq1,hlo,hhi]
  have hb : 0 ≤ 22*q-7*p ∧ 22*q-7*p ≤ 5 := by
    constructor <;> linarith only [hq0,hq1,hlo,hhi]
  exact clear (by decide +kernel : clears 4 7 22 7 3 1 1 (-1) 1 0 5=true) ha hb (by ring) (by ring) hx

private theorem block_8 (p q : ℤ) : ¬ Box 8 11 p q := by
  intro hx
  have ⟨_,_,hq0,hq1,_,_,hlo,hhi⟩ := hx
  norm_num [A,B,S] at hlo hhi
  have ha : (-2) ≤ 3*q-1*p ∧ 3*q-1*p ≤ 1 := by
    constructor <;> linarith only [hq0,hq1,hlo,hhi]
  have hb : 0 ≤ 22*q-7*p ∧ 22*q-7*p ≤ 3 := by
    constructor <;> linarith only [hq0,hq1,hlo,hhi]
  exact clear (by decide +kernel : clears 8 11 22 7 3 1 1 (-2) 1 0 3=true) ha hb (by ring) (by ring) hx

private theorem block_12 (p q : ℤ) : ¬ Box 12 15 p q := by
  intro hx
  have ⟨_,_,hq0,hq1,_,_,hlo,hhi⟩ := hx
  norm_num [A,B,S] at hlo hhi
  have ha : (-3) ≤ 3*q-1*p ∧ 3*q-1*p ≤ 1 := by
    constructor <;> linarith only [hq0,hq1,hlo,hhi]
  have hb : 0 ≤ 22*q-7*p ∧ 22*q-7*p ≤ 2 := by
    constructor <;> linarith only [hq0,hq1,hlo,hhi]
  exact clear (by decide +kernel : clears 12 15 22 7 3 1 1 (-3) 1 0 2=true) ha hb (by ring) (by ring) hx

private theorem block_16 (p q : ℤ) : ¬ Box 16 31 p q := by
  intro hx
  have ⟨_,_,hq0,hq1,_,_,hlo,hhi⟩ := hx
  norm_num [A,B,S] at hlo hhi
  have ha : (-5) ≤ 3*q-1*p ∧ 3*q-1*p ≤ 1 := by
    constructor <;> linarith only [hq0,hq1,hlo,hhi]
  have hb : 0 ≤ 22*q-7*p ∧ 22*q-7*p ≤ 2 := by
    constructor <;> linarith only [hq0,hq1,hlo,hhi]
  exact clear (by decide +kernel : clears 16 31 22 7 3 1 1 (-5) 1 0 2=true) ha hb (by ring) (by ring) hx

private theorem block_32 (p q : ℤ) : ¬ Box 32 63 p q := by
  intro hx
  have ⟨_,_,hq0,hq1,_,_,hlo,hhi⟩ := hx
  norm_num [A,B,S] at hlo hhi
  have ha : 0 ≤ 22*q-7*p ∧ 22*q-7*p ≤ 2 := by
    constructor <;> linarith only [hq0,hq1,hlo,hhi]
  have hb : (-1) ≤ 333*q-106*p ∧ 333*q-106*p ≤ 7 := by
    constructor <;> linarith only [hq0,hq1,hlo,hhi]
  exact clear (by decide +kernel : clears 32 63 333 106 22 7 (-1) 0 2 (-1) 7=true) ha hb (by ring) (by ring) hx

private theorem block_64 (p q : ℤ) : ¬ Box 64 127 p q := by
  intro hx
  have ⟨_,_,hq0,hq1,_,_,hlo,hhi⟩ := hx
  norm_num [A,B,S] at hlo hhi
  have ha : 0 ≤ 22*q-7*p ∧ 22*q-7*p ≤ 2 := by
    constructor <;> linarith only [hq0,hq1,hlo,hhi]
  have hb : (-2) ≤ 333*q-106*p ∧ 333*q-106*p ≤ 4 := by
    constructor <;> linarith only [hq0,hq1,hlo,hhi]
  exact clear (by decide +kernel : clears 64 127 333 106 22 7 (-1) 0 2 (-2) 4=true) ha hb (by ring) (by ring) hx

private theorem block_128 (p q : ℤ) : ¬ Box 128 255 p q := by
  intro hx
  have ⟨_,_,hq0,hq1,_,_,hlo,hhi⟩ := hx
  norm_num [A,B,S] at hlo hhi
  have ha : (-3) ≤ 333*q-106*p ∧ 333*q-106*p ≤ 2 := by
    constructor <;> linarith only [hq0,hq1,hlo,hhi]
  have hb : 0 ≤ 355*q-113*p ∧ 355*q-113*p ≤ 2 := by
    constructor <;> linarith only [hq0,hq1,hlo,hhi]
  exact clear (by decide +kernel : clears 128 255 355 113 333 106 1 (-3) 2 0 2=true) ha hb (by ring) (by ring) hx

private theorem block_256 (p q : ℤ) : ¬ Box 256 511 p q := by
  intro hx
  have ⟨_,_,hq0,hq1,_,_,hlo,hhi⟩ := hx
  norm_num [A,B,S] at hlo hhi
  have ha : (-5) ≤ 333*q-106*p ∧ 333*q-106*p ≤ 1 := by
    constructor <;> linarith only [hq0,hq1,hlo,hhi]
  have hb : 0 ≤ 355*q-113*p ∧ 355*q-113*p ≤ 1 := by
    constructor <;> linarith only [hq0,hq1,hlo,hhi]
  exact clear (by decide +kernel : clears 256 511 355 113 333 106 1 (-5) 1 0 1=true) ha hb (by ring) (by ring) hx

private theorem block_512 (p q : ℤ) : ¬ Box 512 1023 p q := by
  intro hx
  have ⟨_,_,hq0,hq1,_,_,hlo,hhi⟩ := hx
  norm_num [A,B,S] at hlo hhi
  have ha : (-10) ≤ 333*q-106*p ∧ 333*q-106*p ≤ 1 := by
    constructor <;> linarith only [hq0,hq1,hlo,hhi]
  have hb : 0 ≤ 355*q-113*p ∧ 355*q-113*p ≤ 1 := by
    constructor <;> linarith only [hq0,hq1,hlo,hhi]
  exact clear (by decide +kernel : clears 512 1023 355 113 333 106 1 (-10) 1 0 1=true) ha hb (by ring) (by ring) hx

private theorem block_1024 (p q : ℤ) : ¬ Box 1024 2047 p q := by
  intro hx
  have ⟨_,_,hq0,hq1,_,_,hlo,hhi⟩ := hx
  norm_num [A,B,S] at hlo hhi
  have ha : (-19) ≤ 333*q-106*p ∧ 333*q-106*p ≤ 1 := by
    constructor <;> linarith only [hq0,hq1,hlo,hhi]
  have hb : 0 ≤ 355*q-113*p ∧ 355*q-113*p ≤ 1 := by
    constructor <;> linarith only [hq0,hq1,hlo,hhi]
  exact clear (by decide +kernel : clears 1024 2047 355 113 333 106 1 (-19) 1 0 1=true) ha hb (by ring) (by ring) hx

private theorem block_2048 (p q : ℤ) : ¬ Box 2048 4095 p q := by
  intro hx
  have ⟨_,_,hq0,hq1,_,_,hlo,hhi⟩ := hx
  norm_num [A,B,S] at hlo hhi
  have ha : 0 ≤ 355*q-113*p ∧ 355*q-113*p ≤ 1 := by
    constructor <;> linarith only [hq0,hq1,hlo,hhi]
  have hb : (-1) ≤ 103993*q-33102*p ∧ 103993*q-33102*p ≤ 33 := by
    constructor <;> linarith only [hq0,hq1,hlo,hhi]
  exact clear (by decide +kernel : clears 2048 4095 103993 33102 355 113 (-1) 0 1 (-1) 33=true) ha hb (by ring) (by ring) hx

private theorem block_4096 (p q : ℤ) : ¬ Box 4096 8191 p q := by
  intro hx
  have ⟨_,_,hq0,hq1,_,_,hlo,hhi⟩ := hx
  norm_num [A,B,S] at hlo hhi
  have ha : 0 ≤ 355*q-113*p ∧ 355*q-113*p ≤ 1 := by
    constructor <;> linarith only [hq0,hq1,hlo,hhi]
  have hb : (-1) ≤ 103993*q-33102*p ∧ 103993*q-33102*p ≤ 17 := by
    constructor <;> linarith only [hq0,hq1,hlo,hhi]
  exact clear (by decide +kernel : clears 4096 8191 103993 33102 355 113 (-1) 0 1 (-1) 17=true) ha hb (by ring) (by ring) hx

private theorem block_8192 (p q : ℤ) : ¬ Box 8192 16383 p q := by
  intro hx
  have ⟨_,_,hq0,hq1,_,_,hlo,hhi⟩ := hx
  norm_num [A,B,S] at hlo hhi
  have ha : 0 ≤ 355*q-113*p ∧ 355*q-113*p ≤ 1 := by
    constructor <;> linarith only [hq0,hq1,hlo,hhi]
  have hb : (-1) ≤ 103993*q-33102*p ∧ 103993*q-33102*p ≤ 9 := by
    constructor <;> linarith only [hq0,hq1,hlo,hhi]
  exact clear (by decide +kernel : clears 8192 16383 103993 33102 355 113 (-1) 0 1 (-1) 9=true) ha hb (by ring) (by ring) hx

private theorem block_16384 (p q : ℤ) : ¬ Box 16384 32767 p q := by
  intro hx
  have ⟨_,_,hq0,hq1,_,_,hlo,hhi⟩ := hx
  norm_num [A,B,S] at hlo hhi
  have ha : 0 ≤ 355*q-113*p ∧ 355*q-113*p ≤ 2 := by
    constructor <;> linarith only [hq0,hq1,hlo,hhi]
  have hb : (-1) ≤ 103993*q-33102*p ∧ 103993*q-33102*p ≤ 5 := by
    constructor <;> linarith only [hq0,hq1,hlo,hhi]
  exact clear (by decide +kernel : clears 16384 32767 103993 33102 355 113 (-1) 0 2 (-1) 5=true) ha hb (by ring) (by ring) hx

private theorem block_32768 (p q : ℤ) : ¬ Box 32768 49151 p q := by
  intro hx
  have ⟨_,_,hq0,hq1,_,_,hlo,hhi⟩ := hx
  norm_num [A,B,S] at hlo hhi
  have ha : 0 ≤ 355*q-113*p ∧ 355*q-113*p ≤ 2 := by
    constructor <;> linarith only [hq0,hq1,hlo,hhi]
  have hb : (-1) ≤ 103993*q-33102*p ∧ 103993*q-33102*p ≤ 3 := by
    constructor <;> linarith only [hq0,hq1,hlo,hhi]
  exact clear (by decide +kernel : clears 32768 49151 103993 33102 355 113 (-1) 0 2 (-1) 3=true) ha hb (by ring) (by ring) hx

private theorem block_49152 (p q : ℤ) : ¬ Box 49152 65535 p q := by
  intro hx
  have ⟨_,_,hq0,hq1,_,_,hlo,hhi⟩ := hx
  norm_num [A,B,S] at hlo hhi
  have ha : 0 ≤ 355*q-113*p ∧ 355*q-113*p ≤ 2 := by
    constructor <;> linarith only [hq0,hq1,hlo,hhi]
  have hb : (-2) ≤ 103993*q-33102*p ∧ 103993*q-33102*p ≤ 2 := by
    constructor <;> linarith only [hq0,hq1,hlo,hhi]
  exact clear (by decide +kernel : clears 49152 65535 103993 33102 355 113 (-1) 0 2 (-2) 2=true) ha hb (by ring) (by ring) hx

private theorem block_65536 (p q : ℤ) : ¬ Box 65536 131071 p q := by
  intro hx
  have ⟨_,_,hq0,hq1,_,_,hlo,hhi⟩ := hx
  norm_num [A,B,S] at hlo hhi
  have ha : (-3) ≤ 103993*q-33102*p ∧ 103993*q-33102*p ≤ 2 := by
    constructor <;> linarith only [hq0,hq1,hlo,hhi]
  have hb : 0 ≤ 104348*q-33215*p ∧ 104348*q-33215*p ≤ 3 := by
    constructor <;> linarith only [hq0,hq1,hlo,hhi]
  exact clear (by decide +kernel : clears 65536 131071 104348 33215 103993 33102 1 (-3) 2 0 3=true) ha hb (by ring) (by ring) hx

private theorem block_131072 (p q : ℤ) : ¬ Box 131072 262143 p q := by
  intro hx
  have ⟨_,_,hq0,hq1,_,_,hlo,hhi⟩ := hx
  norm_num [A,B,S] at hlo hhi
  have ha : (-3) ≤ 208341*q-66317*p ∧ 208341*q-66317*p ≤ 2 := by
    constructor <;> linarith only [hq0,hq1,hlo,hhi]
  have hb : 0 ≤ 312689*q-99532*p ∧ 312689*q-99532*p ≤ 3 := by
    constructor <;> linarith only [hq0,hq1,hlo,hhi]
  exact clear (by decide +kernel : clears 131072 262143 312689 99532 208341 66317 1 (-3) 2 0 3=true) ha hb (by ring) (by ring) hx

private theorem block_262144 (p q : ℤ) : ¬ Box 262144 524287 p q := by
  intro hx
  have ⟨_,_,hq0,hq1,_,_,hlo,hhi⟩ := hx
  norm_num [A,B,S] at hlo hhi
  have ha : 0 ≤ 312689*q-99532*p ∧ 312689*q-99532*p ≤ 3 := by
    constructor <;> linarith only [hq0,hq1,hlo,hhi]
  have hb : (-2) ≤ 833719*q-265381*p ∧ 833719*q-265381*p ≤ 3 := by
    constructor <;> linarith only [hq0,hq1,hlo,hhi]
  exact clear (by decide +kernel : clears 262144 524287 833719 265381 312689 99532 (-1) 0 3 (-2) 3=true) ha hb (by ring) (by ring) hx

private theorem block_524288 (p q : ℤ) : ¬ Box 524288 1048575 p q := by
  intro hx
  have ⟨_,_,hq0,hq1,_,_,hlo,hhi⟩ := hx
  norm_num [A,B,S] at hlo hhi
  have ha : (-3) ≤ 833719*q-265381*p ∧ 833719*q-265381*p ≤ 2 := by
    constructor <;> linarith only [hq0,hq1,hlo,hhi]
  have hb : 0 ≤ 1146408*q-364913*p ∧ 1146408*q-364913*p ≤ 3 := by
    constructor <;> linarith only [hq0,hq1,hlo,hhi]
  exact clear (by decide +kernel : clears 524288 1048575 1146408 364913 833719 265381 1 (-3) 2 0 3=true) ha hb (by ring) (by ring) hx

private theorem block_1048576 (p q : ℤ) : ¬ Box 1048576 2097151 p q := by
  intro hx
  have ⟨_,_,hq0,hq1,_,_,hlo,hhi⟩ := hx
  norm_num [A,B,S] at hlo hhi
  have ha : 0 ≤ 1146408*q-364913*p ∧ 1146408*q-364913*p ≤ 2 := by
    constructor <;> linarith only [hq0,hq1,hlo,hhi]
  have hb : (-2) ≤ 4272943*q-1360120*p ∧ 4272943*q-1360120*p ≤ 3 := by
    constructor <;> linarith only [hq0,hq1,hlo,hhi]
  exact clear (by decide +kernel : clears 1048576 2097151 4272943 1360120 1146408 364913 (-1) 0 2 (-2) 3=true) ha hb (by ring) (by ring) hx

private theorem block_2097152 (p q : ℤ) : ¬ Box 2097152 4194303 p q := by
  intro hx
  have ⟨_,_,hq0,hq1,_,_,hlo,hhi⟩ := hx
  norm_num [A,B,S] at hlo hhi
  have ha : (-3) ≤ 4272943*q-1360120*p ∧ 4272943*q-1360120*p ≤ 2 := by
    constructor <;> linarith only [hq0,hq1,hlo,hhi]
  have hb : 0 ≤ 5419351*q-1725033*p ∧ 5419351*q-1725033*p ≤ 2 := by
    constructor <;> linarith only [hq0,hq1,hlo,hhi]
  exact clear (by decide +kernel : clears 2097152 4194303 5419351 1725033 4272943 1360120 1 (-3) 2 0 2=true) ha hb (by ring) (by ring) hx

private theorem block_4194304 (p q : ℤ) : ¬ Box 4194304 8388607 p q := by
  intro hx
  have ⟨_,_,hq0,hq1,_,_,hlo,hhi⟩ := hx
  norm_num [A,B,S] at hlo hhi
  have ha : (-5) ≤ 4272943*q-1360120*p ∧ 4272943*q-1360120*p ≤ 1 := by
    constructor <;> linarith only [hq0,hq1,hlo,hhi]
  have hb : 0 ≤ 5419351*q-1725033*p ∧ 5419351*q-1725033*p ≤ 2 := by
    constructor <;> linarith only [hq0,hq1,hlo,hhi]
  exact clear (by decide +kernel : clears 4194304 8388607 5419351 1725033 4272943 1360120 1 (-5) 1 0 2=true) ha hb (by ring) (by ring) hx

private theorem block_8388608 (p q : ℤ) : ¬ Box 8388608 16777215 p q := by
  intro hx
  have ⟨_,_,hq0,hq1,_,_,hlo,hhi⟩ := hx
  norm_num [A,B,S] at hlo hhi
  have ha : 0 ≤ 5419351*q-1725033*p ∧ 5419351*q-1725033*p ≤ 2 := by
    constructor <;> linarith only [hq0,hq1,hlo,hhi]
  have hb : (-1) ≤ 80143857*q-25510582*p ∧ 80143857*q-25510582*p ≤ 7 := by
    constructor <;> linarith only [hq0,hq1,hlo,hhi]
  exact clear (by decide +kernel : clears 8388608 16777215 80143857 25510582 5419351 1725033 (-1) 0 2 (-1) 7=true) ha hb (by ring) (by ring) hx

private theorem block_16777216 (p q : ℤ) : ¬ Box 16777216 33554431 p q := by
  intro hx
  have ⟨_,_,hq0,hq1,_,_,hlo,hhi⟩ := hx
  norm_num [A,B,S] at hlo hhi
  have ha : 0 ≤ 5419351*q-1725033*p ∧ 5419351*q-1725033*p ≤ 2 := by
    constructor <;> linarith only [hq0,hq1,hlo,hhi]
  have hb : (-1) ≤ 80143857*q-25510582*p ∧ 80143857*q-25510582*p ≤ 4 := by
    constructor <;> linarith only [hq0,hq1,hlo,hhi]
  exact clear (by decide +kernel : clears 16777216 33554431 80143857 25510582 5419351 1725033 (-1) 0 2 (-1) 4=true) ha hb (by ring) (by ring) hx

private theorem block_33554432 (p q : ℤ) : ¬ Box 33554432 37748735 p q := by
  intro hx
  have ⟨_,_,hq0,hq1,_,_,hlo,hhi⟩ := hx
  norm_num [A,B,S] at hlo hhi
  have ha : 0 ≤ 5419351*q-1725033*p ∧ 5419351*q-1725033*p ≤ 2 := by
    constructor <;> linarith only [hq0,hq1,hlo,hhi]
  have hb : (-1) ≤ 80143857*q-25510582*p ∧ 80143857*q-25510582*p ≤ 2 := by
    constructor <;> linarith only [hq0,hq1,hlo,hhi]
  exact clear (by decide +kernel : clears 33554432 37748735 80143857 25510582 5419351 1725033 (-1) 0 2 (-1) 2=true) ha hb (by ring) (by ring) hx

private theorem block_37748736 (p q : ℤ) : ¬ Box 37748736 41943039 p q := by
  intro hx
  have ⟨_,_,hq0,hq1,_,_,hlo,hhi⟩ := hx
  norm_num [A,B,S] at hlo hhi
  have ha : 0 ≤ 5419351*q-1725033*p ∧ 5419351*q-1725033*p ≤ 2 := by
    constructor <;> linarith only [hq0,hq1,hlo,hhi]
  have hb : (-1) ≤ 80143857*q-25510582*p ∧ 80143857*q-25510582*p ≤ 2 := by
    constructor <;> linarith only [hq0,hq1,hlo,hhi]
  exact clear (by decide +kernel : clears 37748736 41943039 80143857 25510582 5419351 1725033 (-1) 0 2 (-1) 2=true) ha hb (by ring) (by ring) hx

private theorem block_41943040 (p q : ℤ) : ¬ Box 41943040 50331647 p q := by
  intro hx
  have ⟨_,_,hq0,hq1,_,_,hlo,hhi⟩ := hx
  norm_num [A,B,S] at hlo hhi
  have ha : 0 ≤ 5419351*q-1725033*p ∧ 5419351*q-1725033*p ≤ 3 := by
    constructor <;> linarith only [hq0,hq1,hlo,hhi]
  have hb : (-1) ≤ 80143857*q-25510582*p ∧ 80143857*q-25510582*p ≤ 2 := by
    constructor <;> linarith only [hq0,hq1,hlo,hhi]
  exact clear (by decide +kernel : clears 41943040 50331647 80143857 25510582 5419351 1725033 (-1) 0 3 (-1) 2=true) ha hb (by ring) (by ring) hx

private theorem block_50331648 (p q : ℤ) : ¬ Box 50331648 67108863 p q := by
  intro hx
  have ⟨_,_,hq0,hq1,_,_,hlo,hhi⟩ := hx
  norm_num [A,B,S] at hlo hhi
  have ha : 0 ≤ 5419351*q-1725033*p ∧ 5419351*q-1725033*p ≤ 3 := by
    constructor <;> linarith only [hq0,hq1,hlo,hhi]
  have hb : (-1) ≤ 80143857*q-25510582*p ∧ 80143857*q-25510582*p ≤ 2 := by
    constructor <;> linarith only [hq0,hq1,hlo,hhi]
  exact clear (by decide +kernel : clears 50331648 67108863 80143857 25510582 5419351 1725033 (-1) 0 3 (-1) 2=true) ha hb (by ring) (by ring) hx

private theorem block_67108864 (p q : ℤ) : ¬ Box 67108864 134217727 p q := by
  intro hx
  have ⟨_,_,hq0,hq1,_,_,hlo,hhi⟩ := hx
  norm_num [A,B,S] at hlo hhi
  have ha : (-2) ≤ 80143857*q-25510582*p ∧ 80143857*q-25510582*p ≤ 1 := by
    constructor <;> linarith only [hq0,hq1,hlo,hhi]
  have hb : 0 ≤ 165707065*q-52746197*p ∧ 165707065*q-52746197*p ≤ 3 := by
    constructor <;> linarith only [hq0,hq1,hlo,hhi]
  exact clear (by decide +kernel : clears 67108864 134217727 165707065 52746197 80143857 25510582 1 (-2) 1 0 3=true) ha hb (by ring) (by ring) hx

private theorem block_134217728 (p q : ℤ) : ¬ Box 134217728 268435455 p q := by
  intro hx
  have ⟨_,_,hq0,hq1,_,_,hlo,hhi⟩ := hx
  norm_num [A,B,S] at hlo hhi
  have ha : (-2) ≤ 245850922*q-78256779*p ∧ 245850922*q-78256779*p ≤ 2 := by
    constructor <;> linarith only [hq0,hq1,hlo,hhi]
  have hb : 0 ≤ 411557987*q-131002976*p ∧ 411557987*q-131002976*p ≤ 3 := by
    constructor <;> linarith only [hq0,hq1,hlo,hhi]
  exact clear (by decide +kernel : clears 134217728 268435455 411557987 131002976 245850922 78256779 1 (-2) 2 0 3=true) ha hb (by ring) (by ring) hx

private theorem block_268435456 (p q : ℤ) : ¬ Box 268435456 536870911 p q := by
  intro hx
  have ⟨_,_,hq0,hq1,_,_,hlo,hhi⟩ := hx
  norm_num [A,B,S] at hlo hhi
  have ha : 0 ≤ 411557987*q-131002976*p ∧ 411557987*q-131002976*p ≤ 3 := by
    constructor <;> linarith only [hq0,hq1,hlo,hhi]
  have hb : (-1) ≤ 1068966896*q-340262731*p ∧ 1068966896*q-340262731*p ≤ 3 := by
    constructor <;> linarith only [hq0,hq1,hlo,hhi]
  exact clear (by decide +kernel : clears 268435456 536870911 1068966896 340262731 411557987 131002976 (-1) 0 3 (-1) 3=true) ha hb (by ring) (by ring) hx

private theorem block_536870912 (p q : ℤ) : ¬ Box 536870912 1073741823 p q := by
  intro hx
  have ⟨_,_,hq0,hq1,_,_,hlo,hhi⟩ := hx
  norm_num [A,B,S] at hlo hhi
  have ha : 0 ≤ 411557987*q-131002976*p ∧ 411557987*q-131002976*p ≤ 4 := by
    constructor <;> linarith only [hq0,hq1,hlo,hhi]
  have hb : (-2) ≤ 1068966896*q-340262731*p ∧ 1068966896*q-340262731*p ≤ 2 := by
    constructor <;> linarith only [hq0,hq1,hlo,hhi]
  exact clear (by decide +kernel : clears 536870912 1073741823 1068966896 340262731 411557987 131002976 (-1) 0 4 (-2) 2=true) ha hb (by ring) (by ring) hx

private theorem block_1073741824 (p q : ℤ) : ¬ Box 1073741824 2147483647 p q := by
  intro hx
  have ⟨_,_,hq0,hq1,_,_,hlo,hhi⟩ := hx
  norm_num [A,B,S] at hlo hhi
  have ha : (-3) ≤ 1068966896*q-340262731*p ∧ 1068966896*q-340262731*p ≤ 1 := by
    constructor <;> linarith only [hq0,hq1,hlo,hhi]
  have hb : 0 ≤ 2549491779*q-811528438*p ∧ 2549491779*q-811528438*p ≤ 3 := by
    constructor <;> linarith only [hq0,hq1,hlo,hhi]
  exact clear (by decide +kernel : clears 1073741824 2147483647 2549491779 811528438 1068966896 340262731 1 (-3) 1 0 3=true) ha hb (by ring) (by ring) hx

private theorem block_2147483648 (p q : ℤ) : ¬ Box 2147483648 4294967295 p q := by
  intro hx
  have ⟨_,_,hq0,hq1,_,_,hlo,hhi⟩ := hx
  norm_num [A,B,S] at hlo hhi
  have ha : 0 ≤ 2549491779*q-811528438*p ∧ 2549491779*q-811528438*p ≤ 3 := by
    constructor <;> linarith only [hq0,hq1,hlo,hhi]
  have hb : (-1) ≤ 6167950454*q-1963319607*p ∧ 6167950454*q-1963319607*p ≤ 2 := by
    constructor <;> linarith only [hq0,hq1,hlo,hhi]
  exact clear (by decide +kernel : clears 2147483648 4294967295 6167950454 1963319607 2549491779 811528438 (-1) 0 3 (-1) 2=true) ha hb (by ring) (by ring) hx

private theorem block_4294967296 (p q : ℤ) : ¬ Box 4294967296 8589934591 p q := by
  intro hx
  have ⟨_,_,hq0,hq1,_,_,hlo,hhi⟩ := hx
  norm_num [A,B,S] at hlo hhi
  have ha : 0 ≤ 2549491779*q-811528438*p ∧ 2549491779*q-811528438*p ≤ 5 := by
    constructor <;> linarith only [hq0,hq1,hlo,hhi]
  have hb : (-2) ≤ 6167950454*q-1963319607*p ∧ 6167950454*q-1963319607*p ≤ 1 := by
    constructor <;> linarith only [hq0,hq1,hlo,hhi]
  exact clear (by decide +kernel : clears 4294967296 8589934591 6167950454 1963319607 2549491779 811528438 (-1) 0 5 (-2) 1=true) ha hb (by ring) (by ring) hx

private theorem block_8589934592 (p q : ℤ) : ¬ Box 8589934592 10000000000 p q := by
  intro hx
  have ⟨_,_,hq0,hq1,_,_,hlo,hhi⟩ := hx
  norm_num [A,B,S] at hlo hhi
  have ha : (-2) ≤ 6167950454*q-1963319607*p ∧ 6167950454*q-1963319607*p ≤ 1 := by
    constructor <;> linarith only [hq0,hq1,hlo,hhi]
  have hb : (-1) ≤ 21053343141*q-6701487259*p ∧ 21053343141*q-6701487259*p ≤ 2 := by
    constructor <;> linarith only [hq0,hq1,hlo,hhi]
  exact clear (by decide +kernel : clears 8589934592 10000000000 21053343141 6701487259 6167950454 1963319607 1 (-2) 1 (-1) 2=true) ha hb (by ring) (by ring) hx

theorem finite_band {n : ℕ} (hn : 2 ≤ n) (hN : n ≤ 10000000000) (j : ℤ) (hj : 0 ≤ j)
    (h₁ : 1/((n:ℝ)+2) < (2*(j:ℝ)+1)*Real.pi/2-n)
    (h₂ : (2*(j:ℝ)+1)*Real.pi/2-n < 1/((n:ℝ)-1)) : False := by
  by_cases hcut : (n:ℤ) ≤ 3
  · exact block_2 _ _ (box_of_pole hn hj (by decide) (by omega) hcut h₁ h₂)
  by_cases hcut : (n:ℤ) ≤ 7
  · exact block_4 _ _ (box_of_pole hn hj (by decide) (by omega) hcut h₁ h₂)
  by_cases hcut : (n:ℤ) ≤ 11
  · exact block_8 _ _ (box_of_pole hn hj (by decide) (by omega) hcut h₁ h₂)
  by_cases hcut : (n:ℤ) ≤ 15
  · exact block_12 _ _ (box_of_pole hn hj (by decide) (by omega) hcut h₁ h₂)
  by_cases hcut : (n:ℤ) ≤ 31
  · exact block_16 _ _ (box_of_pole hn hj (by decide) (by omega) hcut h₁ h₂)
  by_cases hcut : (n:ℤ) ≤ 63
  · exact block_32 _ _ (box_of_pole hn hj (by decide) (by omega) hcut h₁ h₂)
  by_cases hcut : (n:ℤ) ≤ 127
  · exact block_64 _ _ (box_of_pole hn hj (by decide) (by omega) hcut h₁ h₂)
  by_cases hcut : (n:ℤ) ≤ 255
  · exact block_128 _ _ (box_of_pole hn hj (by decide) (by omega) hcut h₁ h₂)
  by_cases hcut : (n:ℤ) ≤ 511
  · exact block_256 _ _ (box_of_pole hn hj (by decide) (by omega) hcut h₁ h₂)
  by_cases hcut : (n:ℤ) ≤ 1023
  · exact block_512 _ _ (box_of_pole hn hj (by decide) (by omega) hcut h₁ h₂)
  by_cases hcut : (n:ℤ) ≤ 2047
  · exact block_1024 _ _ (box_of_pole hn hj (by decide) (by omega) hcut h₁ h₂)
  by_cases hcut : (n:ℤ) ≤ 4095
  · exact block_2048 _ _ (box_of_pole hn hj (by decide) (by omega) hcut h₁ h₂)
  by_cases hcut : (n:ℤ) ≤ 8191
  · exact block_4096 _ _ (box_of_pole hn hj (by decide) (by omega) hcut h₁ h₂)
  by_cases hcut : (n:ℤ) ≤ 16383
  · exact block_8192 _ _ (box_of_pole hn hj (by decide) (by omega) hcut h₁ h₂)
  by_cases hcut : (n:ℤ) ≤ 32767
  · exact block_16384 _ _ (box_of_pole hn hj (by decide) (by omega) hcut h₁ h₂)
  by_cases hcut : (n:ℤ) ≤ 49151
  · exact block_32768 _ _ (box_of_pole hn hj (by decide) (by omega) hcut h₁ h₂)
  by_cases hcut : (n:ℤ) ≤ 65535
  · exact block_49152 _ _ (box_of_pole hn hj (by decide) (by omega) hcut h₁ h₂)
  by_cases hcut : (n:ℤ) ≤ 131071
  · exact block_65536 _ _ (box_of_pole hn hj (by decide) (by omega) hcut h₁ h₂)
  by_cases hcut : (n:ℤ) ≤ 262143
  · exact block_131072 _ _ (box_of_pole hn hj (by decide) (by omega) hcut h₁ h₂)
  by_cases hcut : (n:ℤ) ≤ 524287
  · exact block_262144 _ _ (box_of_pole hn hj (by decide) (by omega) hcut h₁ h₂)
  by_cases hcut : (n:ℤ) ≤ 1048575
  · exact block_524288 _ _ (box_of_pole hn hj (by decide) (by omega) hcut h₁ h₂)
  by_cases hcut : (n:ℤ) ≤ 2097151
  · exact block_1048576 _ _ (box_of_pole hn hj (by decide) (by omega) hcut h₁ h₂)
  by_cases hcut : (n:ℤ) ≤ 4194303
  · exact block_2097152 _ _ (box_of_pole hn hj (by decide) (by omega) hcut h₁ h₂)
  by_cases hcut : (n:ℤ) ≤ 8388607
  · exact block_4194304 _ _ (box_of_pole hn hj (by decide) (by omega) hcut h₁ h₂)
  by_cases hcut : (n:ℤ) ≤ 16777215
  · exact block_8388608 _ _ (box_of_pole hn hj (by decide) (by omega) hcut h₁ h₂)
  by_cases hcut : (n:ℤ) ≤ 33554431
  · exact block_16777216 _ _ (box_of_pole hn hj (by decide) (by omega) hcut h₁ h₂)
  by_cases hcut : (n:ℤ) ≤ 37748735
  · exact block_33554432 _ _ (box_of_pole hn hj (by decide) (by omega) hcut h₁ h₂)
  by_cases hcut : (n:ℤ) ≤ 41943039
  · exact block_37748736 _ _ (box_of_pole hn hj (by decide) (by omega) hcut h₁ h₂)
  by_cases hcut : (n:ℤ) ≤ 50331647
  · exact block_41943040 _ _ (box_of_pole hn hj (by decide) (by omega) hcut h₁ h₂)
  by_cases hcut : (n:ℤ) ≤ 67108863
  · exact block_50331648 _ _ (box_of_pole hn hj (by decide) (by omega) hcut h₁ h₂)
  by_cases hcut : (n:ℤ) ≤ 134217727
  · exact block_67108864 _ _ (box_of_pole hn hj (by decide) (by omega) hcut h₁ h₂)
  by_cases hcut : (n:ℤ) ≤ 268435455
  · exact block_134217728 _ _ (box_of_pole hn hj (by decide) (by omega) hcut h₁ h₂)
  by_cases hcut : (n:ℤ) ≤ 536870911
  · exact block_268435456 _ _ (box_of_pole hn hj (by decide) (by omega) hcut h₁ h₂)
  by_cases hcut : (n:ℤ) ≤ 1073741823
  · exact block_536870912 _ _ (box_of_pole hn hj (by decide) (by omega) hcut h₁ h₂)
  by_cases hcut : (n:ℤ) ≤ 2147483647
  · exact block_1073741824 _ _ (box_of_pole hn hj (by decide) (by omega) hcut h₁ h₂)
  by_cases hcut : (n:ℤ) ≤ 4294967295
  · exact block_2147483648 _ _ (box_of_pole hn hj (by decide) (by omega) hcut h₁ h₂)
  by_cases hcut : (n:ℤ) ≤ 8589934591
  · exact block_4294967296 _ _ (box_of_pole hn hj (by decide) (by omega) hcut h₁ h₂)
  by_cases hcut : (n:ℤ) ≤ 10000000000
  · exact block_8589934592 _ _ (box_of_pole hn hj (by decide) (by omega) hcut h₁ h₂)
  omega
end TangentFixed

namespace TangentFixed
open Real

theorem small (k : ℤ) (hb : k.natAbs ≤ 10000000000) (hk : ⌊tan (k:ℝ)⌋=k) :
    k=0 ∨ k=1 := by
  by_cases hn : 2 ≤ k.natAbs
  · obtain ⟨j,hj,h₁,h₂⟩ := floor_band _ hn (sign_case k hk)
    exact (finite_band hn hb j hj h₁ h₂).elim
  · have hsmall : k=(-1) ∨ k=0 ∨ k=1 := by omega
    rcases hsmall with rfl|h
    · have ht := lt_tan (by norm_num : (0:ℝ) < 1) (by linarith [pi_gt_three])
      have hle := Int.floor_le (tan (((-1:ℤ):ℝ)))
      rw [hk] at hle
      norm_num [tan_neg] at hle
      linarith
    · exact h
end TangentFixed

theorem OMA.solution : OMA.R_oeis_a258022_R1.H1 := TangentFixed.small
