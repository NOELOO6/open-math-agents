import OMAReductions.R_oeis_a330777_R1

namespace TwiceLucasFoundation
open OMA.S_oeis_a330777
open scoped goldenRatio

private theorem positive (n : ℕ) : 0 < lucas n := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n ih jh => change 0 < lucas (n+1)+lucas n; omega

private theorem rising : StrictMono (fun n => lucas (n+1)) := by
  apply strictMono_nat_of_lt_succ
  intro n
  change lucas (n+1) < lucas (n+1)+lucas n
  exact Nat.lt_add_of_pos_right (positive n)

private theorem rise {a b : ℕ} (a1 : 1 ≤ a) (ab : a < b) : lucas a < lucas b := by
  obtain ⟨x,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show a ≠ 0 by omega)
  obtain ⟨y,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b ≠ 0 by omega)
  exact rising (by omega : x < y)

private theorem gap {a b : ℕ} (ab : a+2 ≤ b) : lucas a < lucas b := by
  by_cases h : a=0
  · subst a
    rcases Nat.eq_or_lt_of_le ab with e|e
    · subst b; decide
    · exact (by decide : lucas 0 < lucas 2).trans (rise (by decide) e)
  · exact rise (by omega) (by omega)

private theorem binet (n : ℕ) : (lucas n : ℝ) = φ^n+ψ^n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [lucas]
  | one => simpa [lucas] using Real.goldenRatio_add_goldenConj.symm
  | more n ih jh =>
    change ((lucas (n+1)+lucas n : ℕ) : ℝ) = _
    rw [Nat.cast_add, jh, ih, pow_add φ n 2, pow_add ψ n 2, Real.goldenRatio_sq,
      Real.goldenConj_sq, pow_succ φ n, pow_succ ψ n]
    ring

end TwiceLucasFoundation

namespace TwiceLucas

open OMA.S_oeis_a330777
open scoped goldenRatio

private theorem even_product (a r : ℕ) (ha : Even a) :
    lucas a * lucas (a+r) = lucas (a+a+r) + lucas r := by
  have cross : φ^a*ψ^a = 1 := by rw [← mul_pow, Real.goldenRatio_mul_goldenConj, ha.neg_one_pow]
  have alg : (lucas a : ℝ)*(lucas (a+r) : ℝ) = (lucas (a+a+r) : ℝ)+(lucas r : ℝ) := by
    simp only [TwiceLucasFoundation.binet, pow_add]
    linear_combination (φ^r+ψ^r)*cross
  exact_mod_cast alg

private theorem odd_multiple (a k : ℕ) (ha : Even a) : lucas a ∣ lucas ((2*k+1)*a) := by
  induction k with
  | zero => simp
  | succ k ih =>
    let r := (2*k+1)*a
    have idx : (2*(k+1)+1)*a = a+a+r := by dsimp [r]; ring
    have mult := even_product a r ha
    rw [idx]
    apply (Nat.dvd_add_iff_left ih).mpr
    rw [←mult]
    exact dvd_mul_right _ _

private theorem even_index_map {d m : ℕ} (hm : Odd m) (h : d ∣ m) :
    lucas (2*d) ∣ lucas (2*m) := by
  obtain ⟨v,rfl⟩ := h
  obtain ⟨k,hk⟩ := (Nat.odd_mul.mp hm).2
  rw [hk,show 2*(d*(2*k+1))=(2*k+1)*(2*d) by ring]
  exact odd_multiple _ _ ⟨d,by omega⟩

private theorem separated (j : ℕ) (jp : 1 ≤ j) : 3*lucas j < lucas (j+4) := by
  have lt := TwiceLucasFoundation.rise jp (by omega : j < j+1)
  change 3*lucas j < (lucas (j+1)+lucas j+lucas (j+1))+(lucas (j+1)+lucas j)
  omega

private theorem square_small {e m : ℕ} (hm : Odd m) (he : e ∈ m.properDivisors) :
    lucas (2*e)*lucas (2*e) < lucas (2*m) := by
  obtain ⟨hd,lt⟩ := Nat.mem_properDivisors.mp he
  have hp := Nat.pos_of_mem_properDivisors he
  obtain ⟨q,hq⟩ := hd
  have oq := (Nat.odd_mul.mp (hq ▸ hm : Odd (e*q))).2
  have qbig : 3 ≤ q := by
    obtain ⟨v,hv⟩ := oq
    by_contra! hsmall
    have : q=1 := by omega
    simp [hq,this] at lt
  have bound : e*3 ≤ m := hq ▸ Nat.mul_le_mul_left e qbig
  have prod := even_product (2*e) 0 ⟨e,by omega⟩
  simp only [Nat.add_zero,show lucas 0=2 by rfl] at prod
  have l := TwiceLucasFoundation.rise (show 1 ≤ 2*e+2*e+2 by omega)
    (show 2*e+2*e+2 < 2*m+1 by omega)
  have above : lucas (2*e+2*e)+2 < lucas (2*e+2*e+2) := by
    change lucas (2*e+2*e)+2 < lucas (2*e+2*e+1)+lucas (2*e+2*e)
    have v := TwiceLucasFoundation.rise (a:=2) (by decide) (by omega : 2 < 2*e+2*e+1)
    have c : lucas 2=3 := rfl
    omega
  rcases Nat.eq_or_lt_of_le (show 2*e+2*e+2 ≤ 2*m by omega) with h|h
  · rwa [prod,←h]
  · exact prod.trans_lt (above.trans (TwiceLucasFoundation.rise (by omega) h))

private theorem reflect {N : ℕ} (hN : 0 < N) (s : Finset ℕ)
    (mem : s ⊆ N.divisors) (small : ∀ x ∈ s, x*x < N) :
    2*s.card ≤ N.divisors.card := by
  let f := fun x => N/x
  have hd (x : ℕ) (hx : x ∈ s) : x ∣ N := (Nat.mem_divisors.mp (mem hx)).1
  have inv (x : ℕ) (hx : x ∈ s) : N/(f x)=x := Nat.div_div_self (hd x hx) hN.ne'
  have inj : Set.InjOn f (↑s) := by
    intro x hx y hy h
    calc x = N/(f x) := (inv x hx).symm
         _ = N/(f y) := by rw [h]
         _ = y := inv y hy
  have disj : Disjoint s (s.image f) := by
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx'
    have ex : f y*y=N := Nat.div_mul_cancel (hd y hy)
    have a := small y hy
    have b := small _ hx
    rcases le_total (f y) y with h|h
    · have v := Nat.mul_le_mul_right y h; omega
    · have v := Nat.mul_le_mul_left (f y) h; omega
  have sub : s ∪ s.image f ⊆ N.divisors := by
    intro x hx
    rcases Finset.mem_union.mp hx with h|h
    · exact mem h
    · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp h
      exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (hd v hv),hN.ne'⟩
  have count := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint disj, Finset.card_image_of_injOn inj] at count
  omega

theorem twice_composite {m : ℕ} (hm : Odd m) (m2 : 2 ≤ m) (np : ¬ m.Prime) :
    (2*m).divisors.card < (lucas (2*m)).divisors.card := by
  let s := m.properDivisors
  let A := fun e => lucas (2*e)
  let B := fun e => A e / 3
  have Mpos := TwiceLucasFoundation.positive (2*m)
  have pos (e : ℕ) (he : e ∈ s) : 0 < e := Nat.pos_of_mem_properDivisors he
  have odd (e : ℕ) (he : e ∈ s) : Odd e := by
    obtain ⟨d,eq⟩ := (Nat.mem_properDivisors.mp he).1
    exact (Nat.odd_mul.mp (eq ▸ hm : Odd (e*d))).1
  have dv (e : ℕ) (he : e ∈ s) : A e ∣ lucas (2*m) :=
    even_index_map hm (Nat.mem_properDivisors.mp he).1
  have three (e : ℕ) (he : e ∈ s) : 3 ∣ A e := by
    have h := even_index_map (d:=1) (odd e he) (one_dvd e)
    exact h
  have fac (e : ℕ) (he : e ∈ s) : B e * 3 = A e := Nat.div_mul_cancel (three e he)
  have below (e : ℕ) (he : e ∈ s) : B e < A e := by
    have h := TwiceLucasFoundation.positive (2*e)
    dsimp [A,B]
    exact Nat.div_lt_self h (by decide)
  have sep {e d : ℕ} (he : e ∈ s) (hd : d ∈ s) (lt : e < d) : A e < B d := by
    have a := odd e he
    have b := odd d hd
    obtain ⟨u,hu⟩ := a
    obtain ⟨v,hv⟩ := b
    have step : 2*e+4 ≤ 2*d := by omega
    have growth := separated (2*e) (by have := pos e he; omega)
    have ed : lucas (2*e+4) ≤ lucas (2*d) := by
      rcases step.eq_or_lt with h|h
      · rw [h]
      · exact (TwiceLucasFoundation.rise (by omega) h).le
    have f := fac d hd
    change 3*A e < lucas (2*e+4) at growth
    change lucas (2*e+4) ≤ A d at ed
    omega
  have injA : Set.InjOn A (↑s) := by
    intro e he d hd eq
    rcases lt_trichotomy e d with h|h|h
    · have := (sep he hd h).trans (below d hd); omega
    · exact h
    · have := (sep hd he h).trans (below e he); omega
  have injB : Set.InjOn B (↑s) := by
    intro e he d hd h
    exact injA he hd (by rw [←fac e he,←fac d hd,h])
  have disj : Disjoint (s.image A) (s.image B) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨d,hd,eq⟩ := Finset.mem_image.mp hy
    rcases lt_trichotomy e d with h|h|h
    · have := sep he hd h; omega
    · subst d; have := below e he; omega
    · have := ((below d hd).trans (sep hd he h)).trans (below e he); omega
  let small := s.image A ∪ s.image B
  have sub : small ⊆ (lucas (2*m)).divisors := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx|hx
    · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hx
      exact Nat.mem_divisors.mpr ⟨dv e he,Mpos.ne'⟩
    · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hx
      exact Nat.mem_divisors.mpr ⟨(Nat.div_dvd_of_dvd (three e he)).trans (dv e he),Mpos.ne'⟩
  have sq (x : ℕ) (hx : x ∈ small) : x*x < lucas (2*m) := by
    rcases Finset.mem_union.mp hx with hx|hx
    · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hx
      exact square_small hm he
    · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hx
      exact (Nat.mul_le_mul (below e he).le (below e he).le).trans_lt (square_small hm he)
  have lower := reflect Mpos small sub sq
  have sz : small.card=s.card+s.card := by
    simp only [small,Finset.card_union_of_disjoint disj,Finset.card_image_of_injOn injA,
      Finset.card_image_of_injOn injB]
  have bm : m.divisors.card=s.card+1 := by
    rw [← Nat.cons_self_properDivisors (show m ≠ 0 by omega), Finset.card_cons]
  have cp : Nat.Coprime 2 m := Nat.coprime_two_left.mpr hm
  have value := cp.card_divisors_mul
  have two : (2:ℕ).divisors.card=2 := by decide
  obtain ⟨v,vd,v2,vm⟩ := Nat.exists_dvd_of_not_prime2 m2 np
  have sh : ({1,v} : Finset ℕ) ⊆ s := by
    intro e he
    simp only [Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl|rfl
    · exact Nat.one_mem_properDivisors_iff_one_lt.mpr m2
    · exact Nat.mem_properDivisors.mpr ⟨vd,vm⟩
  have sc := Finset.card_le_card sh
  have w : ({1,v} : Finset ℕ).card=2 := by simp [show (1:ℕ) ≠ v by omega]
  rw [w] at sc
  rw [value,two]
  omega

end TwiceLucas

theorem OMA.solution : OMA.R_oeis_a330777_R1.H1 := by
  intro m odd two composite
  exact (TwiceLucas.twice_composite odd two composite).ne
