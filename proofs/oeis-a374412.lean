import OMAStatements.S_oeis_a374412
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Squarefree
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Power sums of all primitive roots of squarefree order -/
namespace Conjectures.RadicalCyclotomics
open Finset Polynomial
noncomputable section

def ram (n k : ℕ) : ℂ := ∑ z∈primitiveRoots n ℂ,z^k

theorem primitive_card {n : ℕ} (hn : n≠0) : (primitiveRoots n ℂ).card=n.totient :=
  (Complex.isPrimitiveRoot_exp n hn).card_primitiveRoots

theorem ram_one (k : ℕ) : ram 1 k=1 := by simp [ram,IsPrimitiveRoot.primitiveRoots_one]

theorem ram_mul (a b k : ℕ) (ha : a≠0) (hb : b≠0) (hab : a.Coprime b) :
    ram (a*b) k=ram a k*ram b k := by
  classical
  let P := primitiveRoots a ℂ ×ˢ primitiveRoots b ℂ
  let f : ℂ × ℂ → ℂ := fun v => v.1*v.2
  have roots {p : ℂ × ℂ} (hp : p∈P) : IsPrimitiveRoot p.1 a ∧ IsPrimitiveRoot p.2 b :=
    ⟨isPrimitiveRoot_of_mem_primitiveRoots (mem_product.mp hp).1,isPrimitiveRoot_of_mem_primitiveRoots (mem_product.mp hp).2⟩
  have sub : P.image f⊆primitiveRoots (a*b) ℂ := by
    intro z hz;obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    have h := roots hv
    rw [mem_primitiveRoots (Nat.mul_pos (by omega) (by omega)),IsPrimitiveRoot.iff_orderOf]
    change orderOf (v.1*v.2)=_
    rw [(Commute.all _ _).orderOf_mul_eq_mul_orderOf_of_coprime (by rwa [←h.1.eq_orderOf,←h.2.eq_orderOf]),←h.1.eq_orderOf,←h.2.eq_orderOf]
  have inj : Set.InjOn f P := by
    intro u hu v hv eqn
    obtain ⟨xa,xb⟩ := roots hu
    obtain ⟨ya,yb⟩ := roots hv
    change u.1*u.2=v.1*v.2 at eqn
    have ev := congrArg (·^b) eqn
    simp only [mul_pow,xb.pow_eq_one,yb.pow_eq_one,mul_one] at ev
    have aa : (u.1/v.1)^a=1 := by rw [div_pow,xa.pow_eq_one,ya.pow_eq_one,div_one]
    have bb : (u.1/v.1)^b=1 := by rw [div_pow,ev,div_self (pow_ne_zero _ (ya.ne_zero ha))]
    have g := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one aa) (orderOf_dvd_of_pow_eq_one bb)
    have z := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one (hab.gcd_eq_one ▸ g))
    have first : u.1=v.1 := (div_eq_one_iff_eq (ya.ne_zero ha)).mp z
    rw [first] at eqn;exact Prod.ext first (mul_left_cancel₀ (ya.ne_zero ha) eqn)
  have eqn := eq_of_subset_of_card_le sub (show (primitiveRoots (a*b) ℂ).card≤(P.image f).card by
    rw [card_image_of_injOn inj,primitive_card (Nat.mul_ne_zero ha hb),Nat.totient_mul hab]
    simp [P,primitive_card ha,primitive_card hb])
  rw [ram,←eqn,sum_image inj]
  simp only [P,f,mul_pow,ram,mul_sum,sum_mul]
  rw [sum_product];rw [sum_comm]

theorem ram_prime (p k : ℕ) (hp : p.Prime) :
    ram p k=if p∣k then (p:ℂ)-1 else -1 := by
  classical
  let z := Complex.exp (2*Real.pi*Complex.I/p)
  have hz : IsPrimitiveRoot z p := Complex.isPrimitiveRoot_exp p hp.ne_zero
  have hsum : (∑ u∈nthRootsFinset p (1:ℂ),u^k)=1+ram p k := by
    rw [IsPrimitiveRoot.nthRoots_one_eq_biUnion_primitiveRoots,sum_biUnion (fun i _ j _ h => IsPrimitiveRoot.disjoint h),
      Nat.Prime.divisors hp]
    simp [ram,IsPrimitiveRoot.primitiveRoots_one,hp.ne_one.symm]
  have rangeEq : nthRootsFinset p (1:ℂ)=(range p).image (z^·) := by
    ext u
    rw [nthRootsFinset,Multiset.mem_toFinset,hz.nthRoots_eq (show (1:ℂ)^p=1 by simp)]
    simp [Multiset.mem_map]
  rw [rangeEq,sum_image (fun i hi j hj e => hz.pow_inj (mem_range.mp hi) (mem_range.mp hj) e)] at hsum
  simp_rw [←pow_mul,Nat.mul_comm _ k,pow_mul] at hsum
  by_cases hd : p∣k
  · rw [if_pos hd];rw [(hz.pow_eq_one_iff_dvd k).mpr hd] at hsum;simp at hsum;linear_combination -hsum
  · rw [if_neg hd]
    have nz : z^k≠1 := fun h => hd ((hz.pow_eq_one_iff_dvd k).mp h)
    have zero := geom_sum_mul (z^k) p
    rw [←pow_mul,Nat.mul_comm k p,pow_mul,hz.pow_eq_one,one_pow,sub_self] at zero
    have hh := (mul_eq_zero.mp zero).resolve_right (sub_ne_zero.mpr nz)
    rw [hh] at hsum;linear_combination -hsum

end
end Conjectures.RadicalCyclotomics

/-! # The Dirichlet-inverse totient weights as finite Fourier sums -/
namespace Conjectures.RadicalCyclotomics
open Finset Polynomial
noncomputable section

export OMA.S_oeis_a374412 (radical)

export OMA.S_oeis_a374412 (weight)

export OMA.S_oeis_a374412 (parity)

theorem rad_pos (n : ℕ) : 0<radical n := prod_pos (fun _ h => (Nat.prime_of_mem_primeFactors h).pos)

theorem rad_dvd (n : ℕ) : radical n∣n := Nat.prod_primeFactors_dvd n

theorem ram_primes (s : Finset ℕ) (hs : ∀ p∈s,p.Prime) (k : ℕ) :
    ram (∏ p∈s,p) k=∏ p∈s,(if p∣k then (p:ℂ)-1 else -1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ram_one]
  | @insert p s hp ih =>
    have pp := hs p (mem_insert_self ..)
    have ss : ∀ q∈s,q.Prime := fun q h => hs q (mem_insert_of_mem h)
    have cop : p.Coprime (∏ q∈s,q) := Nat.coprime_prod_right_iff.mpr fun q hq =>
      (Nat.coprime_primes pp (ss q hq)).mpr (fun he => hp (he ▸ hq))
    rw [prod_insert hp,prod_insert hp,ram_mul _ _ _ pp.ne_zero (prod_ne_zero_iff.mpr fun q hq => (ss q hq).ne_zero) cop,
      ram_prime _ _ pp,ih ss]

theorem primes_gcd (n k : ℕ) (hn : n≠0) : (n.gcd k).primeFactors=n.primeFactors.filter (·∣k) := by
  ext p
  rw [Nat.mem_primeFactors,mem_filter,Nat.mem_primeFactors]
  have hne : n.gcd k≠0 := (Nat.gcd_pos_of_pos_left k (by omega)).ne'
  simp only [Nat.dvd_gcd_iff,hne,and_true,hn,not_false_eq_true];tauto

theorem ram_weight (n k : ℕ) (hn : n≠0) : ram (radical n) k=(parity n:ℂ)*(weight (n.gcd k):ℂ) := by
  rw [radical,ram_primes _ (fun _ hp => Nat.prime_of_mem_primeFactors hp),weight,parity,primes_gcd _ _ hn]
  push_cast
  rw [prod_filter,←prod_const,←prod_mul_distrib]
  apply prod_congr rfl;intro p _;split <;> ring

theorem parity_sq (n : ℕ) : (parity n:ℂ)*(parity n:ℂ)=1 := by
  simp only [parity,Int.cast_pow,Int.cast_neg,Int.cast_one,←mul_pow];norm_num

theorem weight_ram (n k : ℕ) (hn : n≠0) : (weight (n.gcd k):ℂ)=(parity n:ℂ)*ram (radical n) k := by
  rw [ram_weight n k hn,←mul_assoc,parity_sq,one_mul]

end
end Conjectures.RadicalCyclotomics

/-! # Fourier spectrum of one period of the source power series -/
namespace Conjectures.RadicalCyclotomics
open Finset Polynomial
open scoped Classical
noncomputable section

export OMA.S_oeis_a374412 (periodPoly)

export OMA.S_oeis_a374412 (periodDen)

export OMA.S_oeis_a374412 (seriesRat)

/- The OEIS gives P(1,x)=1-x. For n>1 its listed denominator is monic. -/
export OMA.S_oeis_a374412 (sourcePoly)

theorem geom_period (n : ℕ) (v : ℂ) (hv : v^n=1) :
    (∑ j∈range n,v^(j+1))=if v=1 then (n:ℂ) else 0 := by
  by_cases h : v=1
  · simp [h]
  · rw [if_neg h]
    have eqn := geom_sum_mul v n
    rw [hv,sub_self] at eqn
    have z := (mul_eq_zero.mp eqn).resolve_right (sub_ne_zero.mpr h)
    simp_rw [pow_succ];rw [←sum_mul,z,zero_mul]

theorem spectrum (n : ℕ) (hn : n≠0) (z : ℂ) (hz : z^n=1) :
    (periodPoly n).eval z=if IsPrimitiveRoot z (radical n) then (parity n:ℂ)*n else 0 := by
  classical
  let R := primitiveRoots (radical n) ℂ
  have zz : z≠0 := by intro he;rw [he,zero_pow hn] at hz;exact zero_ne_one hz
  have un (u : ℂ) (hu : u∈R) : u^n=1 := by
    exact ((isPrimitiveRoot_of_mem_primitiveRoots hu).pow_eq_one_iff_dvd n).mpr (rad_dvd n)
  simp only [periodPoly,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
  simp_rw [weight_ram n _ hn,ram,mul_assoc]
  rw [←mul_sum]
  simp_rw [sum_mul,←mul_pow]
  rw [sum_comm]
  have geom (u : ℂ) (hu : u∈R) : (∑ j∈range n,(u*z)^(j+1))=if u=z⁻¹ then (n:ℂ) else 0 := by
    rw [geom_period _ _ (by rw [mul_pow,un _ hu,hz,one_mul])]
    simp only [mul_eq_one_iff_eq_inv₀ zz]
  rw [sum_congr rfl geom]
  have inv : z⁻¹∈R ↔ IsPrimitiveRoot z (radical n) := by
    rw [mem_primitiveRoots (rad_pos n),IsPrimitiveRoot.inv_iff]
  by_cases hp : IsPrimitiveRoot z (radical n) <;> simp [hp,inv]

end
end Conjectures.RadicalCyclotomics

/-! # Exactly the primitive spectral modes survive reduction -/
namespace Conjectures.RadicalCyclotomics
open Finset Polynomial
open scoped Classical
noncomputable section

theorem den_ne {n : ℕ} (hn : n≠0) : periodDen n≠0 := by
  intro h
  have e := congrArg (Polynomial.eval (0:ℂ)) h
  simpa [periodDen,hn] using e

theorem eval_den (n : ℕ) (hn : n≠0) (z : ℂ) : (seriesRat n).denom.eval z=0 ↔
    IsPrimitiveRoot z (radical n) := by
  let F := seriesRat n
  have cross : F.num*periodDen n=periodPoly n*F.denom := (RatFunc.num_mul_eq_mul_denom_iff (den_ne hn)).2 rfl
  have denom_dvd : F.denom∣periodDen n := RatFunc.denom_div_dvd _ _
  have crossAt := congrArg (Polynomial.eval z) cross
  simp only [eval_mul,periodDen,eval_sub,eval_one,eval_pow,eval_X] at crossAt
  change F.denom.eval z=0 ↔ _
  have coeff : (parity n:ℂ)*(n:ℂ)≠0 := by simp [parity,hn]
  constructor
  · intro hd
    have qz : (periodDen n).eval z=0 := by obtain ⟨q,eqn⟩ := denom_dvd;rw [eqn,eval_mul,hd,zero_mul]
    have hz : z^n=1 := by
      simp only [periodDen,eval_sub,eval_one,eval_pow,eval_X,sub_eq_zero] at qz
      exact qz.symm
    by_contra hp
    have az : (periodPoly n).eval z=0 := by rw [spectrum _ hn _ hz,if_neg hp]
    obtain ⟨a,b,bez⟩ := F.isCoprime_num_denom
    have nz : F.num.eval z≠0 := by
      intro hh
      have e := congrArg (Polynomial.eval z) bez;simp [hd,hh] at e
    have zd : z≠0 := by intro h;rw [h,zero_pow hn] at hz;exact zero_ne_one hz
    have de := congrArg (fun p : ℂ[X] => (derivative p).eval z) cross
    simp only [derivative_mul,eval_add,eval_mul,hd,az,qz,mul_zero,zero_mul,zero_add,add_zero] at de
    have dval : (periodDen n).derivative.eval z≠0 := by simp [periodDen,derivative_X_pow,hn,zd]
    exact (mul_ne_zero nz dval) de
  · intro hp
    have hz := (hp.pow_eq_one_iff_dvd n).mpr (rad_dvd n)
    rw [hz,sub_self,mul_zero,spectrum _ hn _ hz,if_pos hp] at crossAt
    exact (mul_eq_zero.mp crossAt.symm).resolve_left coeff

theorem denom_eq (n : ℕ) (hn : n≠0) : (seriesRat n).denom=cyclotomic (radical n) ℂ := by
  let F := seriesRat n
  have hnC : (n:ℂ)≠0 := by exact_mod_cast hn
  have hsep : F.denom.Separable := by
    apply (separable_X_pow_sub_C (1:ℂ) hnC one_ne_zero).of_dvd
    have h : F.denom∣periodDen n := RatFunc.denom_div_dvd _ _
    simpa only [periodDen,neg_sub,C_1] using (dvd_neg.mpr h)
  haveI : NeZero (radical n:ℂ) := ⟨by exact_mod_cast (rad_pos n).ne'⟩
  have eqroots : F.denom.roots=(cyclotomic (radical n) ℂ).roots := by
    apply (Multiset.Nodup.ext (nodup_roots hsep) roots_cyclotomic_nodup).2
    intro z
    rw [mem_roots F.denom_ne_zero,mem_roots (cyclotomic_ne_zero (radical n) ℂ),isRoot_cyclotomic_iff]
    exact eval_den n hn z
  have a := (IsAlgClosed.splits F.denom).eq_prod_roots_of_monic F.monic_denom
  have b := (IsAlgClosed.splits (cyclotomic (radical n) ℂ)).eq_prod_roots_of_monic (cyclotomic.monic ..)
  rw [eqroots] at a
  exact a.trans b.symm

theorem radical_eval_one (n : ℕ) (hn : 0<n) :
    (cyclotomic (radical n) ℂ).eval 1=(cyclotomic n ℂ).eval 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsq : Squarefree n
    · rw [radical,Nat.prod_primeFactors_of_squarefree hsq]
    · rw [Nat.squarefree_iff_prime_squarefree] at hsq
      push_neg at hsq
      obtain ⟨p,hp,q,hq⟩ := hsq
      let m := p*q
      have eqn : n=m*p := by dsimp [m];rw [hq];ring
      have hm : 0<m := by
        by_contra! h
        have zm : m=0 := by omega
        rw [eqn,zm,zero_mul] at hn
        exact (Nat.lt_irrefl 0) hn
      have small : m<n := eqn ▸ (by simpa using Nat.mul_lt_mul_of_pos_left hp.one_lt hm)
      have dv : p∣m := dvd_mul_right .. 
      have rad : radical n=radical m := by
        rw [eqn];simp [radical,Nat.primeFactors_mul hm.ne' hp.ne_zero,hp.primeFactors,
          insert_eq_of_mem (Nat.mem_primeFactors.mpr ⟨hp,dv,hm.ne'⟩)]
      rw [rad,ih m small hm,eqn,←cyclotomic_expand_eq_cyclotomic hp dv ℂ,expand_eval,one_pow]

end
end Conjectures.RadicalCyclotomics

/-! # The three divisor-weight denominator conjectures of OEIS A374385 -/
namespace Conjectures.RadicalCyclotomics
open Finset Polynomial
noncomputable section

theorem source_roots (n : ℕ) (hn : n≠0) :
    (sourcePoly n).roots=(primitiveRoots (radical n) ℂ).val := by
  haveI : NeZero (radical n:ℂ) := ⟨by exact_mod_cast (rad_pos n).ne'⟩
  unfold sourcePoly
  split <;> simp only [roots_neg,denom_eq n hn,cyclotomic.roots_eq_primitiveRoots_val]

theorem main : ∀ n : ℕ,0<n →
    (∀ k : ℕ,((sourcePoly n).roots.map (·^k)).sum=(parity n:ℂ)*(weight (n.gcd k):ℂ)) ∧
    (sourcePoly n).eval 1=(cyclotomic n ℂ).eval 1 ∧
    (1<n → Squarefree n → sourcePoly n=cyclotomic n ℂ) ∧
    (1<n → sourcePoly n=cyclotomic (radical n) ℂ) ∧
    (((sourcePoly n).roots.card:ℕ):ℂ)=(parity n:ℂ)*(weight n:ℂ) := by
  intro n hn
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro k;rw [source_roots n hn.ne'];exact ram_weight n k hn.ne'
  · by_cases h : n=1
    · subst n;simp [sourcePoly,denom_eq,radical]
    · simpa [sourcePoly,h,denom_eq n hn.ne'] using radical_eval_one n hn
  · intro h hs;rw [sourcePoly,if_neg (by omega),denom_eq n hn.ne',radical,Nat.prod_primeFactors_of_squarefree hs]
  · intro h;rw [sourcePoly,if_neg (by omega),denom_eq n hn.ne']
  · rw [source_roots n hn.ne']
    simpa [ram] using ram_weight n 0 hn.ne'

end
end Conjectures.RadicalCyclotomics

/-! # Sum of the original doubly indexed geometric series -/
namespace Conjectures.RadicalCyclotomics
open Finset Polynomial
noncomputable section

theorem original_series (n : ℕ) (hn : 0<n) (x : ℂ) (hx : ‖x‖<1) :
    HasSum (fun h : ℕ => ∑ j∈range n,
      (weight (n.gcd (j+1)):ℂ)*x^(n*h+(j+1)))
      ((periodPoly n).eval x/(periodDen n).eval x) := by
  have hpow : ‖x^n‖<1 := by rw [norm_pow];exact pow_lt_one₀ (norm_nonneg _) hx hn.ne'
  have g := (hasSum_geometric_of_norm_lt_one hpow).mul_left ((periodPoly n).eval x)
  have block (h : ℕ) : (periodPoly n).eval x*(x^n)^h =
      ∑ j∈range n,(weight (n.gcd (j+1)):ℂ)*x^(n*h+(j+1)) := by
    simp only [periodPoly,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,sum_mul,pow_add,pow_mul]
    apply sum_congr rfl;intro j _;ring
  simpa only [block,periodDen,eval_sub,eval_one,eval_pow,eval_X,div_eq_mul_inv] using g

end
end Conjectures.RadicalCyclotomics

/-! # Granvik's signed roots, with one-based reduced exponents -/
namespace Conjectures.RadicalCyclotomics.RootIndices
open Finset Polynomial
noncomputable section

export OMA.S_oeis_a374412 (oddRad)

export OMA.S_oeis_a374412 (listed)

theorem oddRad_odd (n : ℕ) : Odd (oddRad n) := by
  apply Nat.coprime_two_left.mp
  apply Nat.coprime_prod_right_iff.mpr
  intro p hp
  exact Nat.coprime_two_left.mpr ((Nat.prime_of_mem_primeFactors (mem_erase.mp hp).2).odd_of_ne_two (mem_erase.mp hp).1)

theorem rad_split (n : ℕ) (hn : n≠0) :
    radical n=if 2∣n then 2*oddRad n else oddRad n := by
  by_cases h : 2∣n
  · rw [if_pos h,radical,oddRad]
    exact (Finset.mul_prod_erase _ (fun x : ℕ => x) (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h,hn⟩)).symm
  · have h2 : 2∉n.primeFactors := fun he => h (Nat.mem_primeFactors.mp he).2.1
    simp [h,radical,oddRad,erase_eq_of_notMem h2]

def gen (q : ℕ) : ℂ := -Complex.exp (Real.pi*Complex.I/q)

theorem gen_prim (q : ℕ) (ho : Odd q) : IsPrimitiveRoot (gen q) q := by
  obtain ⟨k,hk⟩ := ho
  have hq : q≠0 := by omega
  have hqC : (q:ℂ)≠0 := by exact_mod_cast hq
  have eqn : 2*(k+1)=q+1 := by omega
  have hc : (k+1).Coprime q := by
    apply Nat.Coprime.of_dvd_left (dvd_mul_left (k+1) 2)
    rw [eqn,Nat.coprime_comm];simp
  have ec : (2:ℂ)*((k:ℂ)+1)=(q:ℂ)+1 := by exact_mod_cast eqn
  rw [gen,←Complex.exp_add_pi_mul_I]
  convert Complex.isPrimitiveRoot_exp_of_coprime (k+1) q hq hc using 2
  push_cast
  field_simp
  rw [show (q:ℂ)=2*((k:ℂ)+1)-1 by linear_combination -ec]
  ring

theorem neg_prim (q : ℕ) (ho : Odd q) (z : ℂ) :
    IsPrimitiveRoot z (2*q) ↔ IsPrimitiveRoot (-z) q := by
  classical
  have hq : 0<q := by obtain ⟨_,hk⟩ := ho;omega
  have cop := Nat.coprime_two_left.mpr ho
  let R := primitiveRoots q ℂ
  have sub : R.image Neg.neg ⊆ primitiveRoots (2*q) ℂ := by
    intro u hu;obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    have hp := isPrimitiveRoot_of_mem_primitiveRoots hv
    have hh : IsPrimitiveRoot (-1:ℂ) 2 := IsPrimitiveRoot.neg_one 0 (by decide)
    rw [mem_primitiveRoots (by omega),IsPrimitiveRoot.iff_orderOf,←neg_one_mul]
    rw [(Commute.all _ _).orderOf_mul_eq_mul_orderOf_of_coprime (by rwa [←hh.eq_orderOf,←hp.eq_orderOf]),←hh.eq_orderOf,←hp.eq_orderOf]
  have eqn := eq_of_subset_of_card_le sub (show (primitiveRoots (2*q) ℂ).card≤(R.image Neg.neg).card by
    rw [card_image_of_injective _ neg_injective,primitive_card (by omega),Nat.totient_mul cop]
    simp [R,primitive_card hq.ne'])
  rw [←mem_primitiveRoots (by omega),←eqn,←mem_primitiveRoots hq]
  simp [R,mem_image,neg_eq_iff_eq_neg]

theorem listed_eq (n j : ℕ) : listed n j=if 2∣n then -(gen (oddRad n)^j) else gen (oddRad n)^j := by
  have ej : Complex.exp (Real.pi*Complex.I*((j:ℂ)/oddRad n))=
      Complex.exp (Real.pi*Complex.I/oddRad n)^j := by
    rw [←Complex.exp_nat_mul];congr 1;ring
  rw [listed,ej,gen,pow_add,←neg_one_mul (Complex.exp _),mul_pow]
  by_cases h : 2∣n
  · rw [if_pos h,(even_iff_two_dvd.mpr h).neg_one_pow];ring
  · rw [if_neg h,(Nat.not_even_iff_odd.mp (fun he => h (even_iff_two_dvd.mp he))).neg_one_pow];ring

theorem one_based {q : ℕ} (ho : Odd q) (z : ℂ) :
    IsPrimitiveRoot z q ↔ ∃ j : ℕ, 1≤j ∧ j≤q ∧ j.Coprime q ∧ gen q^j=z := by
  have hq : 0<q := by obtain ⟨_,hk⟩ := ho;omega
  letI : NeZero q := ⟨hq.ne'⟩
  have g := gen_prim q ho
  constructor
  · intro h; obtain ⟨j,hj,cj,eqn⟩ := g.isPrimitiveRoot_iff.mp h
    by_cases h0 : j=0
    · subst j;have eq1 : q=1 := by simpa using cj
      exact ⟨q,hq,le_rfl,by simp [eq1],by simpa [g.pow_eq_one] using eqn⟩
    · exact ⟨j,by omega,hj.le,cj,eqn⟩
  · rintro ⟨j,_,_,hj,rfl⟩;exact g.pow_of_coprime j hj

theorem roots_iff : ∀ n : ℕ, 0<n → ∀ z : ℂ, z∈(sourcePoly n).roots ↔
    ∃ j : ℕ, 1≤j ∧ j≤oddRad n ∧ j.Coprime (oddRad n) ∧ listed n j=z := by
  intro n hn z;rw [source_roots n hn.ne',Finset.mem_val,mem_primitiveRoots (rad_pos n),rad_split n hn.ne']
  by_cases h : 2∣n
  · rw [if_pos h,neg_prim _ (oddRad_odd n),one_based (oddRad_odd n)]
    simp only [listed_eq,if_pos h,neg_eq_iff_eq_neg]
  · rw [if_neg h,one_based (oddRad_odd n)]
    simp only [listed_eq,if_neg h]

theorem listed_inj (n i j : ℕ) (hi : 1 ≤ i) (hi' : i ≤ oddRad n)
    (hj : 1≤j) (hj' : j≤oddRad n) (h : listed n i=listed n j) : i=j := by
  let q := oddRad n
  have gp := gen_prim q (oddRad_odd n)
  have hq : 0<q := by change 0 < oddRad n; omega
  have hp : gen q^i=gen q^j := by
    by_cases he : 2∣n <;> simpa [listed_eq,he,q] using h
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i≠0 by omega)
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j≠0 by omega)
  simp only [pow_succ] at hp
  exact congrArg Nat.succ (gp.pow_inj (by omega) (by omega) (mul_right_cancel₀ (gp.ne_zero hq.ne') hp))

theorem fraction (j q : ℕ) (hq : 0<q) (hc : j.Coprime q) :
    ((j:ℚ)/q).num=j ∧ ((j:ℚ)/q).den=q := by
  have pos : 0<(q:ℤ) := by exact_mod_cast hq
  have cop : (j:ℤ).natAbs.Coprime (q:ℤ).natAbs := hc
  exact ⟨by simpa using Rat.num_div_eq_of_coprime pos cop,by simpa using Rat.den_div_eq_of_coprime pos cop⟩

theorem main : ∀ n : ℕ, 0<n → ∀ z : ℂ, z∈(sourcePoly n).roots ↔
    ∃! j : ℕ, 1≤j ∧ j≤oddRad n ∧ j.Coprime (oddRad n) ∧ listed n j=z ∧
      ((j:ℚ)/oddRad n).num=j ∧ ((j:ℚ)/oddRad n).den=oddRad n := by
  intro n hn z;rw [roots_iff n hn z]
  constructor
  · rintro ⟨j,lo,hi,cj,eqn⟩
    refine ⟨j,⟨lo,hi,cj,eqn,fraction j _ (by omega) cj⟩,?_⟩
    rintro k ⟨kl,kh,_,ek,_⟩
    exact listed_inj n k j kl kh lo hi (ek.trans eqn.symm)
  · rintro ⟨j,⟨lo,hi,cj,eqn,_⟩,_⟩
    exact ⟨j,lo,hi,cj,eqn⟩

end
end Conjectures.RadicalCyclotomics.RootIndices

theorem OMA.solution : type_of% @OMA.S_oeis_a374412.main := Conjectures.RadicalCyclotomics.RootIndices.main
