import OMAReductions.R_oeis_a364297_R1
import Mathlib

/-!
A364297, Antti Karttunen's normalized binary prime walk. The prime case follows
from the binary expansion of a Mersenne number. For an odd composite prime
power the shift operations force one zero block of a prescribed length.
The cofactor of x+1 in x^(2j+1)+1 excludes the resulting equation.
-/

namespace NormalizedWalk

open OMA.S_oeis_a364297

/-- The next-prime map used by the registered shift. -/
noncomputable def up (p : ℕ) := Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1)

private theorem up_prime (p : ℕ) : (up p).Prime := Nat.prime_nth_prime _

private theorem two_lt_up (p : ℕ) : 2 < up p :=
  lt_of_lt_of_le (by omega : 2 < (Nat.count Nat.Prime p+1)+2) (Nat.add_two_le_nth_prime _)

private theorem up_injective {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : up p = up q) : p=q := by
  have hi := Nat.nth_injective Nat.infinite_setOfPred_prime h
  exact Nat.count_injective hp hq (Nat.add_right_cancel hi)

theorem shift_prime_pow {p e : ℕ} (hp : p.Prime) : shift (p^e) = (up p)^e := by
  rw [shift, hp.factorization_pow]
  exact Finsupp.prod_single_index (by exact pow_zero _)

private theorem up_dvd_shift {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hd : p ∣ n) :
    up p ∣ shift n := by
  have he := hp.factorization_pos_of_dvd hn hd
  apply (dvd_pow_self (up p) he.ne').trans
  exact Finset.dvd_prod_of_mem (fun r => (up r)^(n.factorization r)) (Finsupp.mem_support_iff.mpr he.ne')

theorem shift_odd (n : ℕ) : Odd (shift n) := by
  unfold shift Finsupp.prod
  apply Finset.prod_induction _ Odd (fun _ _ ha hb => ha.mul hb) odd_one
  exact fun r _ => ((up_prime r).odd_of_ne_two (two_lt_up r).ne').pow

theorem shift_gt_one {n : ℕ} (hn : 1 < n) : 1 < shift n := by
  have hd := up_dvd_shift (by omega : n ≠ 0) (Nat.minFac_prime (by omega : n ≠ 1)) (Nat.minFac_dvd n)
  apply (two_lt_up n.minFac).le.trans
  exact Nat.le_of_dvd (by
    unfold shift Finsupp.prod
    exact Finset.prod_pos fun p _ => pow_pos (up_prime p).pos _) hd

/-- The positive prime-power exponent is invariant under every shift. -/
def Pure (e n : ℕ) := ∃ p : ℕ, p.Prime ∧ n=p^e

theorem pure_shift_iff {e n : ℕ} (he : 0 < e) : Pure e (shift n) ↔ Pure e n := by
  constructor
  · rintro ⟨q, hq, h⟩
    have hlarge : 1 < q^e := one_lt_pow₀ hq.one_lt he.ne'
    have hzero : n ≠ 0 := by rintro rfl; simp [shift] at h; omega
    have hone : n ≠ 1 := by rintro rfl; simp [shift] at h; omega
    have hmap {d : ℕ} (hd : d.Prime) (hdn : d ∣ n) : up d = q := by
      have hdiv := up_dvd_shift hzero hd hdn
      rw [h] at hdiv
      exact (Nat.prime_dvd_prime_iff_eq (up_prime d) hq).mp ((up_prime d).dvd_of_dvd_pow hdiv)
    let p := n.minFac
    have hp : p.Prime := Nat.minFac_prime hone
    have hpq := hmap hp (Nat.minFac_dvd n)
    have hrep := Nat.eq_prime_pow_of_unique_prime_dvd hzero (p := p)
      (fun hd hdv => up_injective hd hp ((hmap hd hdv).trans hpq.symm))
    have hshift : shift n = (up p) ^ n.primeFactorsList.length := by
      nth_rw 1 [hrep]
      exact shift_prime_pow hp
    rw [hpq, h] at hshift
    have hexp := Nat.pow_right_injective hq.two_le hshift
    exact ⟨p, hp, hexp ▸ hrep⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨up p, up_prime p, shift_prime_pow hp⟩

theorem pure_iterate_iff {e n : ℕ} (he : 0 < e) (i : ℕ) : Pure e (shift^[i] n) ↔ Pure e n := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', pure_shift_iff he, ih]

private theorem b_reaches (n : ℕ) : ∃ i : ℕ, shift^[i] (b n) = n := by
  apply Nat.sInf_mem (s := {z : ℕ | ∃ i : ℕ, shift^[i] z = n})
  exact ⟨n, 0, rfl⟩

theorem pure_b_iff {e n : ℕ} (he : 0 < e) : Pure e (b n) ↔ Pure e n := by
  obtain ⟨i, hi⟩ := b_reaches n
  have hh := (pure_iterate_iff (n := b n) he i).symm
  simpa only [hi] using hh

private theorem iterate_two_pow (e i : ℕ) : shift^[i] (2^e) = (Nat.nth Nat.Prime i)^e := by
  induction i with
  | zero => simp [Nat.nth_prime_zero_eq_two]
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, shift_prime_pow (Nat.prime_nth_prime i)]
    simp only [up, Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime]

theorem b_prime_pow {p e : ℕ} (hp : p.Prime) (he : 0 < e) : b (p^e) = 2^e := by
  apply le_antisymm
  · apply Nat.sInf_le (s := {z : ℕ | ∃ i : ℕ, shift^[i] z = p^e})
    exact ⟨Nat.count Nat.Prime p, by rw [iterate_two_pow, Nat.nth_count hp]⟩
  · obtain ⟨q, hq, h⟩ := (pure_b_iff he).mpr (show Pure e (p^e) from ⟨p,hp,rfl⟩)
    rw [h]
    exact Nat.pow_le_pow_left hq.two_le _

end NormalizedWalk

namespace NormalizedWalk

/-- The odd cofactor of x+1 in x^(2j+1)+1, written without subtraction of powers. -/
def cofactor (x : ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 => x^(2*j+1)*(x-1) + cofactor x j

theorem cofactor_mul {x : ℕ} (hx : 1 ≤ x) (j : ℕ) :
    (x+1)*cofactor x j = x^(2*j+1)+1 := by
  induction j with
  | zero => simp [cofactor]
  | succ j ih =>
    rw [cofactor, Nat.mul_add, ih]
    have hp : 2*(j+1)+1 = (2*j+1)+2 := by omega
    rw [hp, pow_add]
    obtain ⟨w,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x ≠ 0)
    simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
    ring

theorem cofactor_odd {x : ℕ} (hx : Odd x) (j : ℕ) : Odd (cofactor x j) := by
  induction j with
  | zero => exact odd_one
  | succ j ih =>
    rw [cofactor]
    obtain ⟨w,hw⟩ := hx
    obtain ⟨v,hv⟩ := ih
    refine ⟨x^(2*j+1)*w+v, ?_⟩
    have hs : x-1 = 2*w := by omega
    rw [hs,hv]
    ring

theorem cofactor_large {x : ℕ} (hx : 3 ≤ x) (j : ℕ) :
    2^(2*(j+1))+1 < cofactor x (j+1) := by
  rw [cofactor]
  have cp : 0 < cofactor x j := by
    induction j with
    | zero => simp [cofactor]
    | succ j ih => simpa only [cofactor] using Nat.add_pos_right (x^(2*j+1)*(x-1)) ih
  have ep : 2^(2*j+1) < x^(2*j+1) := by
    exact Nat.pow_lt_pow_left (by omega) (by omega)
  have lower := Nat.mul_le_mul_left (x^(2*j+1)) (by omega : 2 ≤ x-1)
  rw [show 2*(j+1) = (2*j+1)+1 by omega, pow_succ]
  omega

/-- No odd prime power with exponent at least two can have the one-block
binary form forced by equality in the normalized prime walk. -/
theorem no_odd_power {x e t : ℕ} (hx : 3 ≤ x) (ho : Odd x) (he : 2 ≤ e) :
    x^e+1 ≠ (2^(e-1)+1)*2^t := by
  intro h
  rcases Nat.even_or_odd e with even | odd
  · obtain ⟨j,hj⟩ := even
    have xe : x^e % 4 = 1 := by
      have xs : x^2 % 4 = 1 := by
        obtain ⟨u,hu⟩ := ho
        obtain ⟨d,hd⟩ : ∃ d, x^2 = 4*d + 1 := by
          refine ⟨u*u+u, ?_⟩
          rw [hu]; ring
        omega
      rw [show e=2*j by omega, pow_mul, Nat.pow_mod, xs]; simp
    have tox : 2 ∣ x^e+1 := by omega
    have factorodd : Odd (2^(e-1)+1) := by
      have hv : 2 ∣ (2:ℕ)^(e-1) := dvd_pow_self _ (by omega)
      rcases hv with ⟨v,hv⟩
      exact ⟨v,by omega⟩
    have ht : t=1 := by
      by_cases ht0 : t=0
      · rw [ht0,pow_zero,mul_one] at h
        obtain ⟨v,hv⟩ := factorodd
        omega
      · by_contra hne
        have dvd4 : 4 ∣ 2^t := by
          exact pow_dvd_pow 2 (by omega : 2 ≤ t)
        have hd4 : 4 ∣ x^e+1 := h ▸ dvd_mul_of_dvd_right dvd4 _
        omega
    have eq : 2^(e-1)*2 = 2^e := by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1≤e)]
    rw [ht,pow_one,Nat.add_mul,eq] at h
    have gap : 2^e+1 < x^e := by
      obtain ⟨s,hs⟩ : ∃ s, e=s+1 := ⟨e-1, by omega⟩
      have hp : 2^s < x^s := Nat.pow_lt_pow_left (by omega) (by omega)
      have hm := Nat.mul_le_mul_left (x^s) hx
      rw [hs,pow_succ,pow_succ]
      omega
    omega
  · obtain ⟨j,hj⟩ := odd
    have hjpos : 1 ≤ j := by omega
    obtain ⟨u,hu⟩ : ∃ u, j = u+1 := ⟨j-1,by omega⟩
    subst j
    let d := cofactor x (u+1)
    have hd : d ∣ x^e+1 := by
      rw [hj, ← cofactor_mul (by omega : 1 ≤ x)]
      exact dvd_mul_left _ _
    have hc : Nat.Coprime d 2 := (Nat.coprime_two_right).mpr (cofactor_odd ho _)
    rw [h] at hd
    have hh := (hc.pow_right t).dvd_of_dvd_mul_right hd
    have hup := Nat.le_of_dvd (by positivity : 0 < 2^(e-1)+1) hh
    have hl := cofactor_large hx u
    dsimp [d] at hup
    rw [show e-1=2*(u+1) by omega] at hup
    omega

end NormalizedWalk


namespace NormalizedWalk

open OMA.S_oeis_a364297

private theorem g_step {n : ℕ} (hn : 2 ≤ n) :
    g n = if n%2 = 0 then 2*g (n/2) else shift (g (n/2)) := by
  obtain _ | _ | n := n
  · omega
  · omega
  · rw [g]

private theorem g_one : g 1 = 2 := by rw [g]

theorem g_gt_one {n : ℕ} (hn : 0 < n) : 1 < g n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n=1
    · simp [h, g_one]
    · have hhalf := ih (n/2) (by omega) (by omega)
      rw [g_step (by omega)]
      split
      · omega
      · exact shift_gt_one hhalf

/-- A pure power of the smallest prime can only have come from the all-zero suffix
below the leading bit. -/
private theorem two_power_index {n e : ℕ} (hn : 0 < n) (h : g n = 2^e) : 2*n = 2^e := by
  induction n using Nat.strong_induction_on generalizing e with
  | h n ih =>
    by_cases hone : n=1
    · simpa only [hone, g_one, mul_one] using h
    have hpos : 0 < e := by
      by_contra! hz
      have hlarge := g_gt_one hn
      simp [show e=0 by omega] at h
      omega
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    rw [g_step (by omega), pow_succ'] at h
    split at h
    next hev =>
      have hnext := ih (n/2) (by omega) (by omega)
        (show g (n/2) = 2^s by omega)
      rw [pow_succ']
      omega
    next hodd =>
      obtain ⟨u, hu⟩ := shift_odd (g (n/2))
      omega

/-- A positive index whose walk value is a prime power has initial binary digits 1
followed by e−1 zeros, followed by t ones. -/
theorem pure_index {n e : ℕ} (hn : 0 < n) (he : 0 < e) (h : Pure e (g n)) :
    ∃ t : ℕ, n+1 = (2^(e-1)+1)*2^t := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases htwo : g n = 2^e
    · have hn2 := two_power_index hn htwo
      obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
      refine ⟨0, ?_⟩
      simp only [pow_zero, mul_one, Nat.succ_sub_one, pow_succ'] at *
      omega
    have hne : ¬ 2 ∣ g n := by
      obtain ⟨q, hq, hrep⟩ := h
      intro hd
      rw [hrep] at hd
      have hh := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp (Nat.prime_two.dvd_of_dvd_pow hd)
      exact htwo (hh ▸ hrep)
    have hlarge : 2 ≤ n := by
      by_contra! hh
      have hn1 : n=1 := by omega
      simp [hn1, g_one] at hne
    rw [g_step hlarge] at hne h
    split at hne
    next hev => exact False.elim (hne (dvd_mul_right ..))
    next hodd =>
      rw [if_neg hodd] at h
      obtain ⟨t, ht⟩ := ih (n/2) (by omega) (by omega) ((pure_shift_iff he).mp h)
      refine ⟨t+1, ?_⟩
      rw [pow_succ, ← mul_assoc, ← ht]
      omega

/-- The exact registered equality forces the binary shape on every prime power. -/
theorem normalized_prime_power_index {n p e : ℕ} (hn : 0 < n) (hp : p.Prime) (he : 0 < e)
    (hnp : n = p^e) (h : a n = b n) :
    ∃ t : ℕ, n+1 = (2^(e-1)+1)*2^t := by
  have hpure : Pure e n := ⟨p, hp, hnp⟩
  apply pure_index hn he
  apply (pure_b_iff he).mp
  change Pure e (a n)
  rw [h]
  exact (pure_b_iff he).mpr hpure

theorem odd_prime_power_excluded {p e : ℕ} (hp : p.Prime) (ho : Odd p) (he : 2 ≤ e) :
    a (p^e) ≠ b (p^e) := by
  intro h
  obtain ⟨t, ht⟩ := normalized_prime_power_index (pow_pos hp.pos _) hp (by omega) rfl h
  exact no_odd_power (by have := hp.two_le; obtain ⟨v, hv⟩ := ho; omega) ho he ht

private theorem mersenne_walk_is_prime {m : ℕ} (hm : 0 < m) : (g (2^m-1)).Prime := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  clear hm
  induction j with
  | zero => simpa only [pow_one, Nat.reduceSub, g_one] using Nat.prime_two
  | succ j ih =>
    have hpow : 2 ≤ 2^(j+1) := by rw [pow_succ]; have := Nat.two_pow_pos j; omega
    have hg : g (2^(j+1+1)-1) = shift (g (2^(j+1)-1)) := by
      rw [pow_succ, g_step (by omega), if_neg (by omega)]
      rw [show (2^(j+1)*2-1)/2 = 2^(j+1)-1 by omega]
    rw [hg]
    obtain ⟨q, hq, he⟩ := (pure_shift_iff (by decide : 0 < 1)).mpr
      (show Pure 1 (g (2^(j+1)-1)) from ⟨_, ih, (pow_one _).symm⟩)
    rw [pow_one] at he
    rw [he]
    exact hq

/-- At 1, the registered minimum permits the ancestor 0 because shift 0 = 1. -/
theorem one_excluded : a 1 ≠ b 1 := by
  have h1 : b 1 = 0 := by
    apply Nat.eq_zero_of_le_zero
    apply Nat.sInf_le (s := {z : ℕ | ∃ i : ℕ, shift^[i] z = 1})
    exact ⟨1, by simp [shift]⟩
  have h2 : b 2 = 2 := by
    simpa only [pow_one] using b_prime_pow (e := 1) Nat.prime_two (by decide)
  rw [a, g_one, h1, h2]
  decide

/-- The registered claim holds on the entire set of prime inputs. -/
theorem prime_case {p : ℕ} (hp : p.Prime) :
    a p = b p ↔ ∃ m : ℕ, p=2^m-1 := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := normalized_prime_power_index hp.pos hp (by decide : 0<1)
      (pow_one _).symm h
    refine ⟨t+1, ?_⟩
    simp only [Nat.reduceSub, pow_zero, Nat.reduceAdd] at ht
    rw [pow_succ']
    omega
  · rintro ⟨m, hm⟩
    have hmpos : 0 < m := by
      by_contra! hh
      have := hp.pos
      simp [show m=0 by omega] at hm
      omega
    have hg : (g p).Prime := hm ▸ mersenne_walk_is_prime hmpos
    have hb {q : ℕ} (hq : q.Prime) : b q=2 := by
      simpa only [pow_one] using b_prime_pow (e := 1) hq (by decide)
    exact (hb hg).trans (hb hp).symm

end NormalizedWalk
theorem OMA.solution : OMA.R_oeis_a364297_R1.H2 := by
  exact ⟨fun _ hp => NormalizedWalk.prime_case hp, fun _ _ hp ho he =>
    NormalizedWalk.odd_prime_power_excluded hp ho he⟩
