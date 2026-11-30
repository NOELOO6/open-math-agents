import OMAReductions.R_oeis_a163511_R2

namespace OMA.R_oeis_a163511_R2_H1_R1
open OMA.S_oeis_a163511

/-- The residual bases outside the equal-end-gap interval. -/
def H1 : Prop := ∀ p u j y : ℕ, p.Prime → 5 ≤ p → 3 ≤ u → Odd u →
    (∀ s w : ℕ, 2 ≤ s → u+1 ≠ 2^s*(2^(p-1)*w+1)) →
    (∀ s : ℕ, 2 ≤ s → u ≠ 2^s+1) →
    (∀ s v : ℕ, 1 ≤ s → Odd v → u = 2^s*v+1 → p ∣ s-1) →
    (∀ s v d : ℕ, 2 ≤ s → Odd v → u = 2^s*v+1 → 2^s*2^d+2^d ≤ u →
      2^s*(2^s*2^d) < (2^s-1)*u) →
    a ((2^j*u)^p) ≠ y^p


/-- A matching low gap and bounded leading tail exclude the normalized odd base. -/
def H2 : Prop := ∀ p s v d j y : ℕ, 5 ≤ p → Odd p → 2 ≤ s → Odd v →
    2^s*2^d+2^d ≤ 2^s*v+1 → (2^s-1)*(2^s*v+1) ≤ 2^s*(2^s*2^d) →
    a ((2^j*(2^s*v+1))^p) ≠ y^p

theorem main : H1 → H2 → OMA.R_oeis_a163511_R2.H1 := by
  classical
  intro residual family p u j y hp h5 hu3 hu hm hf hg
  by_cases inside : ∃ s v d : ℕ, 2 ≤ s ∧ Odd v ∧ u = 2^s*v+1 ∧
    2^s*2^d+2^d ≤ u ∧ (2^s-1)*u ≤ 2^s*(2^s*2^d)
  · obtain ⟨s,v,d,hs,hv,rfl,hl,hh⟩ := inside
    exact family p s v d j y h5 (hp.odd_of_ne_two (by omega)) hs hv hl hh
  · push Not at inside
    exact residual p u j y hp h5 hu3 hu hm hf hg inside
end OMA.R_oeis_a163511_R2_H1_R1
