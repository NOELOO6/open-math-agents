import OMAStatements.S_oeis_a295607
import Mathlib

namespace Archive295607

/-- A composite integer passing the base-two Fermat congruence. -/
def BaseTwoPseudoprime (n : ℕ) := 1 < n ∧ ¬n.Prime ∧ 2^(n-1) ≡ 1 [MOD n]

def offset (n : ℕ) := n-2^(Nat.log 2 n)
def start : ℕ := 137803200435570871
def stride : ℕ := 325089121192977960



end Archive295607


/-! # Periodic modular certificates for a Fermat witness

Once two powers a full period apart agree, every later power reduces
to the corresponding exponent in the first block. Applying this
twice reduces both the candidate number and the exponent in the
Fermat congruence to finite data.
-/

namespace Conjectures.PseudoprimeGap

theorem repeat_blocks {b s L m : ℕ} (h : b^(s+L) ≡ b^s [MOD m]) (r u : ℕ) :
    b^(s+r+L*u) ≡ b^(s+r) [MOD m] := by
  induction u with
  | zero => simp only [Nat.mul_zero,Nat.add_zero];rfl
  | succ u ih =>
    apply Nat.ModEq.trans _ ih
    calc b^(s+r+L*(u+1)) = b^(s+L)*b^(r+L*u) := by
           rw [←pow_add,Nat.mul_succ];congr 1 <;> omega
         _ ≡ b^s*b^(r+L*u) [MOD m] := h.mul_right _
         _ = b^(s+r+L*u) := by rw [←pow_add,Nat.add_assoc]

theorem reduce_power {b s L m : ℕ} (h : b^(s+L) ≡ b^s [MOD m]) (k : ℕ) :
    b^(s+k) ≡ b^(s+k%L) [MOD m] := by
  have t:=repeat_blocks h (k%L) (k/L)
  rwa [Nat.add_assoc,Nat.mod_add_div] at t

theorem reduce_exponent {b t q : ℕ} (h : b^t ≡ 1 [MOD q]) (v : ℕ) :
    b^v ≡ b^(v%t) [MOD q] := by
  have h₀ : b^(0+t) ≡ b^0 [MOD q] := by simpa using h
  simpa only [Nat.zero_add] using reduce_power h₀ v

theorem fermat_obstruction {D M k s L q t : ℕ} (i : ℕ) (hD : 0 < D)
    (hqM : q∣M) (htM : t∣M)
    (hq : 2^(s+L) ≡ 2^s [MOD q]) (ht : 2^(s+L) ≡ 2^s [MOD t])
    (ord : 2^t ≡ 1 [MOD q])
    (factor : 2^(s+k%L)+D ≡ 0 [MOD q])
    (bad : ¬ 2^((2^(s+k%L)+(D-1))%t) ≡ 1 [MOD q]) :
    ¬2^(2^(s+k)+(D+M*i)-1) ≡ 1 [MOD 2^(s+k)+(D+M*i)] := by
  intro f
  have qm : M*i ≡ 0 [MOD q] := Nat.modEq_zero_iff_dvd.mpr (hqM.trans (dvd_mul_right ..))
  have tm : M*i ≡ 0 [MOD t] := Nat.modEq_zero_iff_dvd.mpr (htM.trans (dvd_mul_right ..))
  have qn : 2^(s+k)+(D+M*i) ≡ 0 [MOD q] := by
    apply Nat.ModEq.trans _ factor
    simpa only [Nat.add_zero] using (reduce_power hq k).add ((Nat.ModEq.refl D).add qm)
  have ff := f.of_dvd (Nat.modEq_zero_iff_dvd.mp qn)
  have ex : (2^(s+k)+(D+M*i)-1) ≡ (2^(s+k%L)+(D-1)) [MOD t] := by
    have e:=(reduce_power ht k).add ((Nat.ModEq.refl (D-1)).add tm)
    rw [Nat.add_zero] at e
    have delta : D+M*i=(D-1+M*i)+1 := by
      calc D+M*i=(D-1+1)+M*i := by rw [Nat.sub_add_cancel hD]
           _ = _ := Nat.add_right_comm ..
    rw [delta,←Nat.add_assoc,Nat.add_sub_cancel]
    exact e
  have r := reduce_exponent ord (2^(s+k)+(D+M*i)-1)
  rw [show (2^(s+k)+(D+M*i)-1)%t=(2^(s+k%L)+(D-1))%t from ex] at r
  exact bad (r.symm.trans ff)

end Conjectures.PseudoprimeGap

/-! # Missing odd offsets of base-two Fermat pseudoprimes

The offsets in one explicit arithmetic progression are all odd. For
each exponent class modulo 72, a small divisor of the putative
pseudoprime also witnesses failure of the base-two Fermat congruence.
The finite certificate covers all 72 classes, and modular periodicity
extends each check to all exponents in that class.
-/

namespace Conjectures.PseudoprimeGap

export Archive295607 (BaseTwoPseudoprime offset start stride)

def divisors : List (ℕ×ℕ) :=
  [(5,4),(7,3),(9,6),(13,12),(17,8),(19,18),(37,36),(73,9),(109,36),(241,24),(433,72)]

def Valid (r : ℕ) (p : ℕ×ℕ) : Prop :=
  p.1∣stride ∧ p.2∣stride ∧
  2^(3+72) ≡ 2^3 [MOD p.1] ∧ 2^(3+72) ≡ 2^3 [MOD p.2] ∧
  2^p.2 ≡ 1 [MOD p.1] ∧ 2^(3+r)+start ≡ 0 [MOD p.1] ∧
  ¬2^((2^(3+r)+(start-1))%p.2) ≡ 1 [MOD p.1]

instance (r : ℕ) (p : ℕ×ℕ) : Decidable (Valid r p) := by unfold Valid;infer_instance

set_option maxRecDepth 16384 in
/-- Every check is an exact integer calculation performed by the Lean kernel. -/
theorem cover : ∀ j : Fin 72,divisors.any (fun p => decide (Valid j.val p))=true := by
  decide +kernel

theorem fails (k i : ℕ) (hk : 3 ≤ k) : ¬2^(2^k+(start+stride*i)-1) ≡ 1 [MOD 2^k+(start+stride*i)] := by
  let j : Fin 72 := ⟨(k-3)%72,Nat.mod_lt _ (by decide)⟩
  obtain ⟨p,_,hc⟩:=List.any_eq_true.mp (cover j)
  have h : Valid j.val p := of_decide_eq_true hc
  obtain ⟨hqM,htM,hq,ht,ord,factor,bad⟩:=h
  have e:=fermat_obstruction (D:=start) (M:=stride) (s:=3) (k:=k-3) (L:=72) i
    (by decide) hqM htM hq ht ord factor bad
  rwa [show 3+(k-3)=k by omega] at e

theorem missing (i n : ℕ) (hn : BaseTwoPseudoprime n) : offset n≠start+stride*i := by
  intro e
  let k:=Nat.log 2 n
  have hn' : 1 < n := hn.1
  have low : 2^k ≤ n := Nat.pow_log_le_self 2 (by omega)
  have high : n < 2^k*2 := by simpa only [pow_succ] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  change n-2^k=start+stride*i at e
  have sa : 8 ≤ start := by decide
  have hk : 3 ≤ k := by
    by_contra! hk
    have r : 2^k ≤ 2^2 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  apply fails k i hk
  have en : 2^k+(start+stride*i)=n := by omega
  rw [en]
  exact hn.2.2

theorem odd_offset (i : ℕ) : Odd (start+stride*i) := by
  refine ⟨68901600217785435+162544560596488980*i,?_⟩
  unfold start stride
  omega

theorem missing_odd_distances :
    (∀ i : ℕ,Odd (start+stride*i) ∧
      ∀ n : ℕ,BaseTwoPseudoprime n → offset n≠start+stride*i) ∧
    Set.Infinite {d : ℕ | 0 < d ∧ Odd d ∧ ∀ n : ℕ,BaseTwoPseudoprime n → offset n≠d} := by
  refine ⟨fun i => ⟨odd_offset i,missing i⟩,?_⟩
  apply Set.infinite_of_forall_exists_gt
  intro N
  exact ⟨start+stride*N,⟨by unfold start stride;omega,odd_offset N,missing N⟩,
    by unfold start stride;omega⟩

end Conjectures.PseudoprimeGap

open OMA.S_oeis_a295607 in
theorem OMA.solution : type_of% @OMA.S_oeis_a295607.main := by
  refine ⟨Archive295607.start,by decide,?_⟩
  rintro ⟨n,hn,off⟩
  have h : Archive295607.BaseTwoPseudoprime n := ⟨hn.1,hn.2.2.1,by
    change 2^(n-1)%n = 1%n
    simpa [Nat.mod_eq_of_lt hn.1] using hn.2.2.2⟩
  have gap := Conjectures.PseudoprimeGap.missing 0 n h
  apply gap
  simpa [Archive295607.offset, Nat.log2_eq_log_two] using off
