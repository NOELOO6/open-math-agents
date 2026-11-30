import OMAReductions.R_oeis_a177900_R1
import Mathlib
/-!
The distinct-prime Goldbach implication is credited to T. D. Noe in OEIS A177900.
The formalization uses the bounded inverse test for arbitrary nontrivial aliquot sums.
-/
namespace Aliquot
open OMA.S_oeis_a177900 Finset

theorem sum_eq (k : ℕ) : properDivSum k = ∑ d ∈ k.properDivisors, d := by
  by_cases hk : k=0
  · simp [hk,properDivSum]
  · simp [properDivSum,←Nat.insert_self_properDivisors hk,Nat.self_notMem_properDivisors]

theorem two_divisors {a k : ℕ} (h1 : 1<a) (h : a∣k) (hlt : a<k) :
    a+1≤properDivSum k := by
  have sub : ({a,1} : Finset ℕ) ⊆ k.properDivisors := by
    intro d hd
    rcases (by simpa using hd : d=a ∨ d=1) with rfl|rfl
    · exact Nat.mem_properDivisors.mpr ⟨h,hlt⟩
    · exact Nat.mem_properDivisors.mpr ⟨one_dvd _,by omega⟩
  have he := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i : ℕ => i) sub (fun i _ _ => Nat.zero_le i)
  simpa [sum_eq,id_def,show a≠1 by omega] using he

/-- Every preimage of a nontrivial aliquot sum belongs to an explicit finite interval. -/
theorem inverse_bound {k : ℕ} (h : 2≤properDivSum k) : k≤(properDivSum k-1)^2 := by
  have hk : 2≤k := by
    by_contra! hh
    interval_cases k <;> norm_num [properDivSum] at h
  have hc : ¬ k.Prime := by
    intro hp
    rw [sum_eq,hp.properDivisors] at h
    simp at h
  obtain ⟨a,⟨b,rfl⟩,ha,ha'⟩ := (Nat.not_prime_iff_exists_dvd_lt hk).mp hc
  have hb : 1<b := by by_contra! hn;interval_cases b <;> simp_all
  have hb' : b<a*b := by nlinarith
  have ba := two_divisors (a:=a) (by omega) (dvd_mul_right a b) ha'
  have bb := two_divisors hb (dvd_mul_left b a) hb'
  rw [pow_two]
  exact Nat.mul_le_mul (by omega) (by omega)

theorem avoid_two_five (k : ℕ) : properDivSum k≠2 ∧ properDivSum k≠5 := by
  constructor <;> intro h
  all_goals
    have hb := inverse_bound (k:=k) (by omega)
    rw [h] at hb
    norm_num at hb
    interval_cases k <;> revert h <;> decide +kernel

theorem distinct_product {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hd : p≠q) :
    properDivSum (p*q) = 1+p+q := by
  have cop := (Nat.coprime_primes hp hq).mpr hd
  have sig := ArithmeticFunction.isMultiplicative_sigma (k:=1) |>.map_mul_of_coprime cop
  have one (z : ℕ) (hz : z.Prime) : ArithmeticFunction.sigma 1 z = 1+z := by
    simp [ArithmeticFunction.sigma_one_apply,hz.divisors,hz.ne_one.symm]
  rw [one _ hp,one _ hq,ArithmeticFunction.sigma_one_apply,
    Nat.sum_divisors_eq_sum_properDivisors_add_self,←sum_eq] at sig
  nlinarith

/-- For these three small prime values the exact aliquot witnesses are 4 and 8, and 5 is impossible. -/
theorem small_witnesses : properDivSum 4 = 3 ∧ properDivSum 8 = 7 := by decide +kernel

end Aliquot
namespace Aliquot
open OMA.S_oeis_a177900

theorem zero_iff (n : ℕ) :
    a n=0 ↔ ¬∃ k, 0<k ∧ properDivSum k=Nat.nth Nat.Prime n := by
  classical
  let s := {k : ℕ | 0<k ∧ properDivSum k=Nat.nth Nat.Prime n}
  change sInf s=0 ↔ ¬s.Nonempty
  constructor
  · intro hz hs
    have hh := Nat.sInf_mem hs
    rw [hz] at hh
    exact Nat.lt_irrefl 0 hh.1
  · intro hn
    rw [Set.not_nonempty_iff_eq_empty.mp hn]
    simp

theorem classify (n : ℕ) : let p := Nat.nth Nat.Prime n
    a n=0 ↔ p=2 ∨ p=5 ∨
    (11≤p ∧ ¬(∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q≠r ∧ 1+q+r=p) ∧
      ∀ k : ℕ, 0<k → k≤(p-1)^2 → properDivSum k≠p) := by
  let p := Nat.nth Nat.Prime n
  have prime : p.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n
  change a n=0 ↔ p=2 ∨ p=5 ∨ _
  rw [zero_iff]
  constructor
  · intro hn
    by_cases h2 : p=2
    · exact Or.inl h2
    by_cases h5 : p=5
    · exact Or.inr (Or.inl h5)
    have h3 : p≠3 := fun e => hn ⟨4,by decide,small_witnesses.1.trans e.symm⟩
    have h7 : p≠7 := fun e => hn ⟨8,by decide,small_witnesses.2.trans e.symm⟩
    have big : 11≤p := by
      by_contra! ht
      interval_cases p <;> norm_num at *
    refine Or.inr (Or.inr ⟨big,?_,?_⟩)
    · rintro ⟨q,r,hq,hr,hd,h⟩
      exact hn ⟨q*r,Nat.mul_pos hq.pos hr.pos,(distinct_product hq hr hd).trans h⟩
    · exact fun k hk _ he => hn ⟨k,hk,he⟩
  · rintro (h|h|⟨hl,_,h⟩) ⟨k,hk,he⟩
    · exact (avoid_two_five k).1 (he.trans h)
    · exact (avoid_two_five k).2 (he.trans h)
    · have eq : properDivSum k=p := he
      have size := inverse_bound (k:=k) (by omega)
      rw [eq] at size
      exact h k hk size eq

end Aliquot
theorem OMA.solution : OMA.R_oeis_a177900_R1.H2 := Aliquot.classify
