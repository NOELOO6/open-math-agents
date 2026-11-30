import OMAStatements.S_oeis_a081278

namespace TriwordMoments
open Finset

def cheb : ℕ → ℤ
  | 0 => 1
  | 1 => 5
  | k+2 => ((k:ℤ)+3)*(k+6)*2^k

def bin (n : ℕ) (f : ℕ → ℤ) := ∑ i∈range (n+1),(n.choose i:ℤ)*f i

private theorem cheb_scale (k : ℕ) : 4*cheb k=((k:ℤ)^2+5*k+4)*2^k := by
  cases k with
  | zero => decide
  | succ k => cases k with
    | zero => decide
    | succ k => simp [cheb,pow_succ];ring

private lemma bin_next (n : ℕ) (f : ℕ → ℤ) :
    bin (n+1) f=bin n (fun i => f (i+1)+f i) := by
  unfold bin
  have h := Finset.sum_choose_succ_mul (fun i _ => f i) n
  rw [h,←sum_add_distrib]
  apply sum_congr rfl;intro i _;ring

private def moments (j n : ℕ) := bin n (fun i => (i:ℤ)^j*2^i)

private theorem moment_step (n : ℕ) :
    moments 0 (n+1)=3*moments 0 n ∧
    moments 1 (n+1)=3*moments 1 n+2*moments 0 n ∧
    moments 2 (n+1)=3*moments 2 n+4*moments 1 n+2*moments 0 n := by
  simp only [moments,bin_next]
  unfold bin
  simp only [mul_sum,←sum_add_distrib]
  refine ⟨?_,?_,?_⟩ <;> apply sum_congr rfl <;> intro k hk <;> push_cast <;> rw [pow_succ (2:ℤ)] <;> ring

private theorem moment_form (n : ℕ) :
    moments 0 n=3^n ∧ 3*moments 1 n=2*n*3^n ∧
    9*moments 2 n=(4*(n:ℤ)^2+2*n)*3^n := by
  induction n with
  | zero => norm_num [moments,bin]
  | succ n ih =>
    obtain ⟨h0,h1,h2⟩ := ih
    obtain ⟨e0,e1,e2⟩ := moment_step n
    rw [e0,e1,e2,pow_succ,Nat.cast_succ]
    refine ⟨?_,?_,?_⟩
    · linear_combination 3*h0
    · linear_combination 3*h1+6*h0
    · linear_combination 3*h2+12*h1+18*h0


private theorem summand (k : ℕ) :
    ((2 ^ k * (k + 1) * (k + 4) / 4 : ℕ) : ℤ) = cheb k := by
  cases k with
  | zero => decide
  | succ k => cases k with
    | zero => decide
    | succ k =>
      have eqn : 2 ^ (k+2) * (k+2+1) * (k+2+4) = ((k+3)*(k+6)*2^k)*4 := by ring
      rw [eqn, Nat.mul_div_cancel _ (by decide : 0 < 4)]
      simp [cheb]

end TriwordMoments

open OMA.S_oeis_a081278 TriwordMoments Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a081278.main := by
  intro n
  have transfer : (a n : ℤ) = bin n cheb := by
    simp only [a, bin, Nat.cast_sum, Nat.cast_mul, TriwordMoments.summand]
  have h : 4 * bin n cheb = moments 2 n + 5 * moments 1 n + 4 * moments 0 n := by
    unfold moments bin
    simp only [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro k _
    linear_combination (n.choose k : ℤ) * cheb_scale k
  obtain ⟨h0, h1, h2⟩ := moment_form n
  have r : 9 * (a n : ℤ) = ((n : ℤ)^2 + 8*n + 9) * 3^n := by
    rw [transfer]
    have scaled : 4 * (9 * bin n cheb - ((n : ℤ)^2 + 8*n + 9) * 3^n) = 0 := by
      linear_combination 9*h + h2 + 15*h1 + 36*h0
    omega
  exact_mod_cast r
