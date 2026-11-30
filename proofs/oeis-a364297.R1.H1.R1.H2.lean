import OMAReductions.R_oeis_a364297_R1_H1_R1
import Mathlib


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


end NormalizedWalk


namespace BitPowers

/-- The binary indices of kth powers in Karttunen's prime walk. -/
inductive Shape (k : ℕ) : ℕ → Prop
  | base : Shape k (2 ^ (k - 1))
  | odd {t : ℕ} : Shape k t → Shape k (2 * t + 1)
  | shift {t : ℕ} : Shape k t → Shape k (2 ^ k * t)

end BitPowers

namespace BitPowers

/-- The exponent records how many of the odd transitions have occurred. -/
theorem shape_residue {k n : ℕ} (hk : 1 < k) (h : Shape k n) :
    ∃ j : ℕ, ∀ q : ℕ, 2^k ≡ 1 [MOD q] → n+1 ≡ 3*2^j [MOD q] := by
  induction h with
  | base =>
    refine ⟨k-1, fun q hq => ?_⟩
    have e : 2^(k-1)*2 = 2^k := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
    calc
      2^(k-1)+1 ≡ 2^(k-1)+2^k [MOD q] := hq.symm.add_left _
      _ = 3*2^(k-1) := by rw [← e]; ring
  | @odd t h ih =>
    obtain ⟨j,hj⟩ := ih
    refine ⟨j+1, fun q hq => ?_⟩
    convert (hj q hq).mul_left 2 using 1 <;> ring
  | @shift t h ih =>
    obtain ⟨j,hj⟩ := ih
    refine ⟨j, fun q hq => ?_⟩
    have e := (hq.mul_right t).add_right 1
    simpa using e.trans (by simpa using hj q hq)

theorem reduce_exponent {k j q : ℕ} (hq : 2^k ≡ 1 [MOD q]) :
    2^j ≡ 2^(j%k) [MOD q] := by
  have e := hq.pow (j/k)
  calc
    2^j = 2^(j%k) * (2^k)^(j/k) := by
      rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    _ ≡ 2^(j%k) * 1^(j/k) [MOD q] := e.mul_left _
    _ = _ := by simp

/-- Repeated squaring. Each recursive call halves the exponent. -/
def powResidue (q b e : ℕ) : ℕ :=
  if h : e = 0 then 1 % q else
    let v := powResidue q b (e/2)
    if e%2 = 0 then (v*v)%q else (v*v*b)%q
termination_by e
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

theorem powResidue_spec (q b e : ℕ) : powResidue q b e = b^e % q := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    rw [powResidue]
    split_ifs with hz h2
    · simp [hz]
    · rw [ih _ (Nat.div_lt_self (Nat.pos_of_ne_zero hz) (by decide))]
      rw [← Nat.mul_mod, ← pow_add]
      congr 2
      omega
    · rw [ih _ (Nat.div_lt_self (Nat.pos_of_ne_zero hz) (by decide))]
      rw [show b^(e/2)%q * (b^(e/2)%q) * b % q =
          (b^(e/2)*b^(e/2)*b)%q by simp [Nat.mul_mod]]
      rw [← pow_add, ← pow_succ]
      congr 2
      omega

/-- q rejects this residue if it violates the prime-field power test. -/
def rejects (k j q : ℕ) : Bool :=
  let v := (3*2^j-1)%q
  v != 0 && powResidue q v ((q-1)/k) != 1

theorem excludes_power {k : ℕ} (hk : 1 < k) (qs : List ℕ)
    (valid : ∀ q ∈ qs, q.Prime ∧ k ∣ q-1 ∧ 2^k ≡ 1 [MOD q])
    (cover : (List.range k).all (fun j => qs.any (rejects k j)) = true)
    (b : ℕ) : ¬ Shape k (b^k) := by
  intro h
  obtain ⟨j,hj⟩ := shape_residue hk h
  let t := j%k
  have ht : t < k := Nat.mod_lt _ (by omega)
  obtain ⟨q,hmem,he⟩ := List.any_eq_true.mp (List.all_eq_true.mp cover t (List.mem_range.mpr ht))
  obtain ⟨hq,hd,hpow⟩ := valid q hmem
  have hs : b^k+1 ≡ 3*2^t [MOD q] :=
    (hj q hpow).trans ((reduce_exponent (j:=j) hpow).mul_left 3)
  have hv : b^k ≡ 3*2^t-1 [MOD q] := by
    apply Nat.ModEq.add_right_cancel' 1
    have hp : 0 < 2^t := by positivity
    rw [Nat.sub_add_cancel (by omega : 1 ≤ 3*2^t)]
    exact hs
  simp only [rejects, Bool.and_eq_true, bne_iff_ne] at he
  have hb : ¬ q ∣ b := by
    intro hdvd
    have hdiv : q ∣ b^k := hdvd.pow (by omega)
    exact he.1 (hv.symm.trans (Nat.modEq_zero_iff_dvd.mpr hdiv))
  have fermat := Nat.ModEq.pow_totient ((hq.coprime_iff_not_dvd.mpr hb).symm)
  rw [Nat.totient_prime hq] at fermat
  apply he.2
  rw [powResidue_spec]
  have hr : (b^k)^((q-1)/k) = b^(q-1) := by rw [← pow_mul, Nat.mul_div_cancel' hd]
  calc
    ((3*2^t-1)%q)^((q-1)/k)%q = (3*2^t-1)^((q-1)/k)%q := (Nat.pow_mod _ _ _).symm
    _ = (b^k)^((q-1)/k)%q := hv.symm.pow _
    _ = b^(q-1)%q := by rw [hr]
    _ = 1%q := fermat
    _ = 1 := Nat.mod_eq_of_lt hq.one_lt

end BitPowers

namespace BitPowers

set_option maxRecDepth 200000 in
theorem noPower2 (b : ℕ) : ¬ Shape 2 (b^2) := by
  apply excludes_power (by decide) [3]
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst q
    all_goals exact ⟨by norm_num, by decide +kernel, by decide +kernel⟩
  · decide +kernel

set_option maxRecDepth 200000 in
theorem noPower3 (b : ℕ) : ¬ Shape 3 (b^3) := by
  apply excludes_power (by decide) [7]
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst q
    all_goals exact ⟨by norm_num, by decide +kernel, by decide +kernel⟩
  · decide +kernel

set_option maxRecDepth 200000 in
theorem noPower7 (b : ℕ) : ¬ Shape 7 (b^7) := by
  apply excludes_power (by decide) [127]
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst q
    all_goals exact ⟨by norm_num, by decide +kernel, by decide +kernel⟩
  · decide +kernel

set_option maxRecDepth 200000 in
theorem noPower11 (b : ℕ) : ¬ Shape 11 (b^11) := by
  apply excludes_power (by decide) [23, 89]
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    all_goals exact ⟨by norm_num, by decide +kernel, by decide +kernel⟩
  · decide +kernel

set_option maxRecDepth 200000 in
theorem noPower19 (b : ℕ) : ¬ Shape 19 (b^19) := by
  apply excludes_power (by decide) [524287]
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst q
    all_goals exact ⟨by norm_num, by decide +kernel, by decide +kernel⟩
  · decide +kernel

set_option maxRecDepth 200000 in
theorem noPower23 (b : ℕ) : ¬ Shape 23 (b^23) := by
  apply excludes_power (by decide) [47, 178481]
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    all_goals exact ⟨by norm_num, by decide +kernel, by decide +kernel⟩
  · decide +kernel

set_option maxRecDepth 200000 in
theorem noPower29 (b : ℕ) : ¬ Shape 29 (b^29) := by
  apply excludes_power (by decide) [233, 1103, 2089]
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    all_goals exact ⟨by norm_num, by decide +kernel, by decide +kernel⟩
  · decide +kernel

set_option maxRecDepth 200000 in
theorem noPower37 (b : ℕ) : ¬ Shape 37 (b^37) := by
  apply excludes_power (by decide) [223, 616318177]
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    all_goals exact ⟨by norm_num, by decide +kernel, by decide +kernel⟩
  · decide +kernel

set_option maxRecDepth 200000 in
theorem noPower41 (b : ℕ) : ¬ Shape 41 (b^41) := by
  apply excludes_power (by decide) [13367, 164511353]
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    all_goals exact ⟨by norm_num, by decide +kernel, by decide +kernel⟩
  · decide +kernel

set_option maxRecDepth 200000 in
theorem noPower43 (b : ℕ) : ¬ Shape 43 (b^43) := by
  apply excludes_power (by decide) [431, 9719]
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    all_goals exact ⟨by norm_num, by decide +kernel, by decide +kernel⟩
  · decide +kernel

set_option maxRecDepth 200000 in
theorem noPower47 (b : ℕ) : ¬ Shape 47 (b^47) := by
  apply excludes_power (by decide) [2351]
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst q
    all_goals exact ⟨by norm_num, by decide +kernel, by decide +kernel⟩
  · decide +kernel

set_option maxRecDepth 200000 in
theorem noPower53 (b : ℕ) : ¬ Shape 53 (b^53) := by
  apply excludes_power (by decide) [6361]
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst q
    all_goals exact ⟨by norm_num, by decide +kernel, by decide +kernel⟩
  · decide +kernel

set_option maxRecDepth 200000 in
theorem noPower73 (b : ℕ) : ¬ Shape 73 (b^73) := by
  apply excludes_power (by decide) [439]
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst q
    all_goals exact ⟨by norm_num, by decide +kernel, by decide +kernel⟩
  · decide +kernel

set_option maxRecDepth 200000 in
theorem noPower113 (b : ℕ) : ¬ Shape 113 (b^113) := by
  apply excludes_power (by decide) [3391, 23279]
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    all_goals exact ⟨by norm_num, by decide +kernel, by decide +kernel⟩
  · decide +kernel

set_option maxRecDepth 200000 in
theorem noPower151 (b : ℕ) : ¬ Shape 151 (b^151) := by
  apply excludes_power (by decide) [18121, 55871]
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    all_goals exact ⟨by norm_num, by decide +kernel, by decide +kernel⟩
  · decide +kernel

set_option maxRecDepth 200000 in
theorem noPower163 (b : ℕ) : ¬ Shape 163 (b^163) := by
  apply excludes_power (by decide) [150287]
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst q
    all_goals exact ⟨by norm_num, by decide +kernel, by decide +kernel⟩
  · decide +kernel

set_option maxRecDepth 200000 in
theorem noPower173 (b : ℕ) : ¬ Shape 173 (b^173) := by
  apply excludes_power (by decide) [730753, 1505447]
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    all_goals exact ⟨by norm_num, by decide +kernel, by decide +kernel⟩
  · decide +kernel

set_option maxRecDepth 200000 in
theorem noPower179 (b : ℕ) : ¬ Shape 179 (b^179) := by
  apply excludes_power (by decide) [359, 1433]
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    all_goals exact ⟨by norm_num, by decide +kernel, by decide +kernel⟩
  · decide +kernel

set_option maxRecDepth 200000 in
theorem noPower181 (b : ℕ) : ¬ Shape 181 (b^181) := by
  apply excludes_power (by decide) [43441]
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst q
    all_goals exact ⟨by norm_num, by decide +kernel, by decide +kernel⟩
  · decide +kernel

def certifiedExponents : List ℕ := [2, 3, 7, 11, 19, 23, 29, 37, 41, 43, 47, 53, 73, 113, 151, 163, 173, 179, 181]

theorem noPower_of_mem {k : ℕ} (h : k ∈ certifiedExponents) (b : ℕ) : ¬ Shape k (b^k) := by
  simp only [certifiedExponents, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact noPower2 b
  · exact noPower3 b
  · exact noPower7 b
  · exact noPower11 b
  · exact noPower19 b
  · exact noPower23 b
  · exact noPower29 b
  · exact noPower37 b
  · exact noPower41 b
  · exact noPower43 b
  · exact noPower47 b
  · exact noPower53 b
  · exact noPower73 b
  · exact noPower113 b
  · exact noPower151 b
  · exact noPower163 b
  · exact noPower173 b
  · exact noPower179 b
  · exact noPower181 b

end BitPowers


namespace NormalizedWalk

open OMA.S_oeis_a364297
open BitPowers

/-- Divisibility of every prime multiplicity by k. -/
def Multiplicities (k n : ℕ) : Prop := ∀ p : ℕ, k ∣ n.factorization p

private theorem shifted_factors (n q : ℕ) :
    (shift n).factorization q =
      ∑ p ∈ n.primeFactors, if up p = q then n.factorization p else 0 := by
  have hprime (p : ℕ) : (up p).Prime := Nat.prime_nth_prime _
  change (∏ p ∈ n.primeFactors, (up p)^(n.factorization p)).factorization q = _
  rw [Nat.factorization_prod (S := n.primeFactors) (g := fun p => (up p)^(n.factorization p))
    (fun p _ => pow_ne_zero _ (hprime p).ne_zero)]
  simp only [Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro p _
  rw [(hprime p).factorization_pow, Finsupp.single_apply]

private theorem shifted_at_prime (n : ℕ) {p : ℕ} (hp : p.Prime) :
    (shift n).factorization (up p) = n.factorization p := by
  rw [shifted_factors, Finset.sum_eq_single p, if_pos rfl]
  · intro q hq hqp
    apply if_neg
    intro heq
    have hi := Nat.nth_injective Nat.infinite_setOfPred_prime heq
    exact hqp (Nat.count_injective (Nat.prime_of_mem_primeFactors hq) hp (Nat.add_right_cancel hi))
  · intro hn
    have he : n.factorization p = 0 := Finsupp.notMem_support_iff.mp
      (show p ∉ n.factorization.support from hn)
    simp [he]

theorem multiplicities_shift_iff {k n : ℕ} :
    Multiplicities k (shift n) ↔ Multiplicities k n := by
  constructor
  · intro h p
    by_cases hp : p.Prime
    · simpa only [shifted_at_prime n hp] using h (up p)
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  · intro h q
    rw [shifted_factors]
    apply Finset.dvd_sum
    intro p hp
    split
    · exact h p
    · simp

theorem multiplicities_b_iff {k n : ℕ} : Multiplicities k (b n) ↔ Multiplicities k n := by
  have hx : ∃ i : ℕ, shift^[i] (b n) = n := Nat.sInf_mem
    (s := {z : ℕ | ∃ i : ℕ, shift^[i] z = n}) ⟨n, 0, rfl⟩
  obtain ⟨i, hi⟩ := hx
  have heq (x j : ℕ) : Multiplicities k (shift^[j] x) ↔ Multiplicities k x := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', multiplicities_shift_iff, ih]
  have h := (heq (b n) i).symm
  simpa only [hi] using h

private theorem zeros_block {k t : ℕ} (h : Shape k t) (b : ℕ) : Shape k (2^(k*b)*t) := by
  induction b with
  | zero => simpa using h
  | succ b ih =>
    simpa only [Nat.mul_succ, pow_add, mul_assoc, mul_left_comm, mul_comm] using ih.shift

private theorem parse_multiplicities {n k : ℕ} (hn : 0 < n) (hk : 1 < k) (r : ℕ)
    (h : Multiplicities k (2^r*g n)) : Shape k (2^r*n) := by
  induction n using Nat.strong_induction_on generalizing r with
  | h n ih =>
    by_cases h1 : n=1
    · subst n
      have hdiv := h 2
      rw [show g 1=2 by rw [g], ← pow_succ, Nat.prime_two.factorization_pow,
        Finsupp.single_eq_same] at hdiv
      obtain ⟨v, hv⟩ := hdiv
      cases v with
      | zero => omega
      | succ v =>
        have hr : r=k*v+(k-1) := by rw [Nat.mul_succ] at hv; omega
        simpa only [hr, pow_add, mul_one] using zeros_block (Shape.base (k := k)) v
    have hstep : g n = if n%2=0 then 2*g (n/2) else shift (g (n/2)) := by
      obtain _ | _ | j := n <;> first | omega | rw [g]
    have hh : 0 < n/2 := by omega
    rw [hstep] at h
    split at h
    next hev =>
      have hh' : Multiplicities k (2^(r+1)*g (n/2)) := by simpa only [pow_succ, mul_assoc] using h
      have hs := ih (n/2) (by omega) hh (r+1) hh'
      simpa only [pow_succ, mul_assoc, show 2*(n/2)=n by omega] using hs
    next hodd =>
      have hnz : shift (g (n/2)) ≠ 0 := by have := shift_gt_one (g_gt_one hh); omega
      have hmult (p : ℕ) : k ∣ (Finsupp.single 2 r : ℕ →₀ ℕ) p + (shift (g (n/2))).factorization p := by
        simpa only [Nat.factorization_mul (pow_ne_zero _ (by decide : (2:ℕ)≠0)) hnz,
          Nat.prime_two.factorization_pow, Finsupp.add_apply] using h p
      have hnot : ¬2 ∣ shift (g (n/2)) := by
        obtain ⟨u, hu⟩ := shift_odd (g (n/2))
        omega
      have hf2 := Nat.factorization_eq_zero_of_not_dvd hnot
      have hr : k ∣ r := by simpa only [Finsupp.single_eq_same, hf2, add_zero] using hmult 2
      have hnext : Multiplicities k (shift (g (n/2))) := by
        intro p
        by_cases h2 : p=2
        · simp [h2, hf2]
        · simpa only [Finsupp.single_eq_of_ne h2, zero_add] using hmult p
      have hs : Shape k (n/2) := by
        have hval := multiplicities_shift_iff.mp hnext
        simpa only [pow_zero, one_mul] using ih (n/2) (by omega) hh 0 (by simpa using hval)
      obtain ⟨b, rfl⟩ := hr
      simpa only [show 2*(n/2)+1=n by omega] using zeros_block hs.odd b

/-- A normalized equality at a positive kth-power index forces that same kth power into the
binary language for A163511. -/
theorem power_collision_forces_shape {x k : ℕ} (hx : 0 < x) (hk : 1 < k)
    (h : a (x^k) = b (x^k)) : Shape k (x^k) := by
  have hpow : Multiplicities k (x^k) := by
    intro p
    rw [Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul]
    exact dvd_mul_right k _
  apply (by simpa using parse_multiplicities (n := x^k) (pow_pos hx _) hk 0 :
    Multiplicities k (g (x^k)) → Shape k (x^k))
  apply multiplicities_b_iff.mp
  change Multiplicities k (a (x^k))
  rw [h]
  exact multiplicities_b_iff.mpr hpow

/-- All composite bases are covered for every exponent in the certified prime list. -/
theorem normalized_powers_excluded {k : ℕ}
    (hk : k ∈ certifiedExponents)
    {x : ℕ} (hx : 0 < x) : a (x^k) ≠ b (x^k) := by
  intro h
  apply noPower_of_mem hk x
  have hk' : 1 < k := by simp only [certifiedExponents, List.mem_cons, List.not_mem_nil, or_false] at hk; omega
  exact power_collision_forces_shape hx hk' h

/-- A composite exponent is covered whenever it has any certified prime factor. -/
theorem normalized_powers_excluded_of_dvd {k p x : ℕ} (hp : p ∈ certifiedExponents)
    (hd : p ∣ k) (hx : 0 < x) : a (x^k) ≠ b (x^k) := by
  obtain ⟨j, rfl⟩ := hd
  rw [Nat.mul_comm p j, pow_mul]
  exact normalized_powers_excluded hp (pow_pos hx _)

end NormalizedWalk

theorem OMA.solution : OMA.R_oeis_a364297_R1_H1_R1.H2 := by
  intro x e hx he
  exact NormalizedWalk.normalized_powers_excluded he hx
