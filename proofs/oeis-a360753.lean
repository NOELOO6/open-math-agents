import OMAStatements.S_oeis_a360753
import Mathlib

namespace Original360753

open Polynomial Finset

noncomputable def product (A B : ℕ → ℕ → ℚ) (n k : ℕ) :=
  ∑ j ∈ range (n+1),A n j * B j k

def laguerre (n k : ℕ) : ℚ := if n=k then 1 else if n=k+1 then -(n:ℚ) else 0

def cayley (n k : ℕ) : ℚ := if n=k then 1 else
  -(n.choose k:ℚ)*((n:ℚ)-k-1)^(n-k-1)

abbrev Series := PowerSeries ℚ

noncomputable def column (A : ℕ → ℕ → ℚ) (k : ℕ) : Series :=
  PowerSeries.mk (fun n => A n k/n.factorial)

noncomputable def raw (a : ℚ) (n k : ℕ) : ℚ :=
  (∑ j∈range (k+1),(-1:ℚ)^j*(k.choose j:ℚ)*((n:ℚ)+a-j)^n)/(k.factorial:ℚ)

def invTable (A : ℕ → ℕ → ℚ) (n k : ℕ) : ℚ :=
  (if n=k then 1 else 0) - ∑ j∈range n,
    if hj : j<n then A n j*invTable A j k else 0
termination_by n
end Original360753


namespace Original360753

open Polynomial Finset

abbrev P := Polynomial ℚ

abbrev Seq := Polynomial.Sequence ℚ

noncomputable def rise : ℕ → P
  | 0 => 1
  | n+1 => rise n*(X+C (n:ℚ))

lemma rise_deg (n : ℕ) : (rise n).degree = n := by
  induction n with
  | zero => simp [rise]
  | succ n ih => rw [rise,degree_mul,ih,degree_X_add_C];push_cast;rfl

noncomputable def rising : Seq := ⟨rise,rise_deg⟩

noncomputable def shifted (a : ℚ) : Seq where
  elems' n := (X+C ((n:ℚ)+a))^n
  degree_eq' n := by rw [degree_pow,degree_X_add_C];simp

noncomputable def basis (A : Seq) := A.basis (fun i =>
  isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr (A.ne_zero i)))

noncomputable def coord (A : Seq) (p : P) (k : ℕ) : ℚ := (basis A).repr p k

noncomputable def trans (A B : Seq) (n k : ℕ) : ℚ := coord B (A n) k

@[simp] private lemma basis_val (A : Seq) (i : ℕ) : basis A i = A i := by
  simp [basis]

private lemma support {p : P} (A : Seq) (n : ℕ) (hp : p.degree < (n+1:ℕ)) :
    ((basis A).repr p).support ⊆ range (n+1) := by
  have hs : p ∈ Submodule.span ℚ ((basis A) '' Set.Iio (n+1)) := by
    simp only [basis_val]
    rw [A.span_degreeLT (fun i _ => isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr (A.ne_zero i)))]
    exact Polynomial.mem_degreeLT.mpr hp
  have z := (basis A).repr_support_subset_of_mem_span _ hs
  exact fun i hi => mem_range.mpr (z hi)

private lemma reconstruction (A : Seq) (p : P) (n : ℕ) (hp : p.degree < (n+1:ℕ)) :
    ∑ i ∈ range (n+1),coord A p i • A i = p := by
  let v := (basis A).repr p
  have eq := (basis A).linearCombination_repr p
  rw [Finsupp.linearCombination_apply,Finsupp.sum] at eq
  simpa only [basis_val,coord] using
    (Finset.sum_subset (support A n hp) (fun i hi h => by
      change (basis A).repr p i • basis A i = 0
      rw [Finsupp.notMem_support_iff.mp h,zero_smul])).symm.trans eq

@[simp] private lemma coord_self (A : Seq) (i j : ℕ) :
    coord A (A i) j = if i=j then 1 else 0 := by
  rw [coord,←basis_val A i,Module.Basis.repr_self_apply]

private lemma seq_lt (A : Seq) (n : ℕ) : (A n).degree < (n+1:ℕ) := by
  rw [A.degree_eq];exact_mod_cast Nat.lt_succ_self n

private lemma prod_trans (A B D : Seq) (n k : ℕ) :
    product (trans A B) (trans B D) n k = trans A D n k := by
  have eq := reconstruction B (A n) n (seq_lt A n)
  apply_fun (fun p => coord D p k) at eq
  simpa [product,trans,coord,map_sum,Finsupp.finset_sum_apply,smul_eq_mul] using eq

noncomputable def Ctab := trans (shifted 0) rising

noncomputable def Ttab := trans (shifted 1) rising

noncomputable def Dtab := trans rising (shifted 0)

noncomputable def Stab := trans rising (shifted 1)

theorem inverse_blocks (n k : ℕ) :
    product Ttab Stab n k = (if n=k then 1 else 0) ∧
    product Stab Ttab n k = (if n=k then 1 else 0) ∧
    product Ctab Dtab n k = (if n=k then 1 else 0) ∧
    product Dtab Ctab n k = (if n=k then 1 else 0) := by
  simp [Ctab,Dtab,Ttab,Stab,prod_trans,trans]

private lemma shift_rise (n : ℕ) :
    (rise (n+1)).comp (X-1) = (X-1)*rise n := by
  induction n with
  | zero => simp [rise]
  | succ n ih =>
    rw [rise,mul_comp,ih,add_comp,X_comp,C_comp,rise]
    push_cast;simp only [map_add,map_one];ring

private lemma shift_rise_two (n : ℕ) :
    (rise (n+1)).comp (X-1) = rise (n+1) - (n+1:ℚ) • rise n := by
  rw [shift_rise,rise,smul_eq_C_mul];push_cast;simp only [map_add,map_one];ring

private lemma shift_power (n : ℕ) :
    ((shifted 1 n).comp (X-1)) = shifted 0 n := by
  change ((X+C ((n:ℚ)+1))^n).comp (X-1) = (X+C ((n:ℚ)+0))^n
  rw [pow_comp,add_comp,X_comp,C_comp];simp

private lemma shift_reconstruct (n : ℕ) :
    ∑ i ∈ range (n+1), Stab n i • shifted 0 i = (rise n).comp (X-1) := by
  have eq := reconstruction (shifted 1) (rising n) n (seq_lt rising n)
  apply_fun (fun p => p.comp (X-1)) at eq
  simpa only [Polynomial.sum_comp,smul_eq_C_mul,C_mul_comp,shift_power,Stab,trans,rising] using eq

private lemma row_shift (n k : ℕ) :
    product Stab Ctab n k = coord rising ((rise n).comp (X-1)) k := by
  have eq := shift_reconstruct n
  apply_fun (fun p => coord rising p k) at eq
  simpa [coord,Ctab,trans,product,map_sum,Finsupp.finset_sum_apply,smul_eq_mul] using eq

theorem second_product (n k : ℕ) : product Stab Ctab n k = laguerre n k := by
  rw [row_shift]
  cases n with
  | zero => change coord rising ((1:P).comp (X-1)) k = _
            rw [one_comp];change coord rising (rising 0) k = _
            simp [coord_self,laguerre]
  | succ n =>
    rw [shift_rise_two]
    change (basis rising).repr _ k = _
    rw [map_sub,map_smul,Finsupp.sub_apply,Finsupp.smul_apply]
    change coord rising (rising (n+1)) k - (n+1:ℚ)*coord rising (rising n) k = _
    simp only [coord_self,laguerre]
    by_cases h : n = k
    · subst k;simp
    · by_cases e : n+1=k
      · subst k;simp
      · simp [h,e]

private lemma S_from_D (n k : ℕ) :
    Stab (n+1) k = Dtab (n+1) k - (n+1:ℚ)*Dtab n k := by
  have eq := shift_reconstruct (n+1)
  rw [shift_rise_two] at eq
  apply_fun (fun p => coord (shifted 0) p k) at eq
  have self (i : ℕ) : (basis (shifted 0)).repr (shifted 0 i) k = if i=k then 1 else 0 :=
    coord_self (shifted 0) i k
  simp only [coord,map_sum,map_sub,map_smul,Finsupp.finsetSum_apply,Finsupp.smul_apply,
    Finsupp.sub_apply,smul_eq_mul,self,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',
    Finset.mem_range] at eq
  by_cases hk : k<n+1+1
  · simpa only [if_pos hk, Dtab,trans,coord,rising] using eq
  · have hz : Stab (n+1) k=0 := by
      apply Finsupp.notMem_support_iff.mp
      exact fun hm => hk (mem_range.mp (support (shifted 1) (n+1) (seq_lt rising _) hm))
    rw [hz];simpa only [if_neg hk,Dtab,trans,coord,rising] using eq

noncomputable def readPow (a : ℚ) (k : ℕ) : P →ₗ[ℚ] ℚ :=
  (k.factorial:ℚ)⁻¹ •
    ((leval (-(k:ℚ)-a)).comp ((derivative : P →ₗ[ℚ] P)^k) -
      (leval (-(k:ℚ)-a)).comp ((derivative : P →ₗ[ℚ] P)^(k+1)))

private lemma read_shift (a b : ℚ) (n k : ℕ) :
    readPow a k (shifted b n) = (k.factorial:ℚ)⁻¹*
      ((n.descFactorial k:ℚ)*((n:ℚ)-k+b-a)^(n-k) -
       (n.descFactorial (k+1):ℚ)*((n:ℚ)-k+b-a)^(n-(k+1))) := by
  simp only [readPow,LinearMap.smul_apply,LinearMap.sub_apply,LinearMap.comp_apply,
    Module.End.pow_apply,leval_apply, smul_eq_mul]
  change _*((derivative^[k] ((X+C ((n:ℚ)+b))^n)).eval _ -
      (derivative^[k+1] ((X+C ((n:ℚ)+b))^n)).eval _) = _
  rw [iterate_derivative_X_add_pow,iterate_derivative_X_add_pow]
  simp only [nsmul_eq_mul,eval_mul,eval_natCast,eval_pow,eval_add,eval_X,eval_C]
  ring_nf

private lemma read_self (a : ℚ) (n k : ℕ) :
    readPow a k (shifted a n) = if n=k then 1 else 0 := by
  rw [read_shift];by_cases h : n=k
  · subst n;simp [Nat.descFactorial_self,Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : k < k+1),show (k.factorial:ℚ) ≠ 0 by positivity]
  · rw [if_neg h];by_cases hn : n<k
    · simp [Nat.descFactorial_eq_zero_iff_lt.mpr hn,
        Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : n<k+1)]
    · obtain ⟨t, rfl⟩ : ∃ t,n=k+(t+1) := ⟨n-k-1,by omega⟩
      rw [Nat.descFactorial_succ]
      simp only [show k+(t+1)-k=t+1 by omega,show k+(t+1)-(k+1)=t by omega,
        Nat.cast_mul,Nat.cast_add,Nat.cast_one,show (k:ℚ)+(t+1)-k+a-a=t+1 by ring,pow_succ]
      ring

private lemma coord_high (A B : Seq) {n k : ℕ} (hk : n<k) : trans A B n k = 0 := by
  have hs := support B n (p:=A n) (seq_lt A n)
  apply Finsupp.notMem_support_iff.mp
  exact fun hm => (by have := mem_range.mp (hs hm);omega : False)

private lemma read_trans (a : ℚ) (A : Seq) (n k : ℕ) :
    trans A (shifted a) n k = readPow a k (A n) := by
  have eq := congrArg (readPow a k) (reconstruction (shifted a) (A n) n (seq_lt A n))
  simp only [map_sum,map_smul,read_self,smul_eq_mul,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_range] at eq
  by_cases hk : k<n+1
  · simpa only [if_pos hk,trans] using eq
  · rw [coord_high A (shifted a) (by omega)];simpa only [if_neg hk] using eq

theorem first_product (n k : ℕ) : product Ctab Stab n k = cayley n k := by
  rw [Ctab,Stab,prod_trans,read_trans,read_shift]
  by_cases h : n=k
  · subst n;simp [cayley,Nat.descFactorial_self,
      Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : k<k+1),show (k.factorial:ℚ) ≠ 0 by positivity]
  · rw [cayley,if_neg h];by_cases hn : n<k
    · simp [Nat.choose_eq_zero_of_lt hn,Nat.descFactorial_eq_zero_iff_lt.mpr hn,
        Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : n<k+1)]
    · obtain ⟨t, rfl⟩ : ∃ t,n=k+(t+1) := ⟨n-k-1,by omega⟩
      rw [Nat.descFactorial_succ,Nat.descFactorial_eq_factorial_mul_choose]
      simp only [show k+(t+1)-k=t+1 by omega,show k+(t+1)-(k+1)=t by omega,
        show t+1-1=t by omega,Nat.cast_mul,Nat.cast_add,Nat.cast_one,add_zero,
        show (k:ℚ)+(t+1)-k-1=t by ring,pow_succ]
      field_simp <;> ring

private lemma zero_SD (k : ℕ) : Stab 0 k = Dtab 0 k := by
  rw [Stab,Dtab,read_trans,read_trans]
  change readPow 1 k 1 = readPow 0 k 1
  have e (a : ℚ) : shifted a 0 = 1 := by change _^0=1;simp
  rw [←e 1,read_self,e 1,←e 0,read_self]

theorem column_formula (k : ℕ) : column Stab k = (1-PowerSeries.X)*column Dtab k := by
  ext n;rw [sub_mul,one_mul,map_sub]
  cases n with
  | zero =>
    simp [column,PowerSeries.coeff_zero_eq_constantCoeff,zero_SD]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul]
    simp only [column,PowerSeries.coeff_mk,S_from_D,Nat.factorial_succ,
      Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    field_simp <;> ring

noncomputable def delta : P →ₗ[ℚ] P :=
  LinearMap.id - (aeval (X-1:P) : P →ₐ[ℚ] P).toLinearMap

private lemma delta_eq (p : P) : delta p = p-p.comp (X-1) := rfl

private lemma delta_rise (n : ℕ) : delta (rise (n+1)) = (n+1:ℚ) • rise n := by
  rw [delta_eq,shift_rise_two];abel

private lemma rise_at_zero (n : ℕ) : (rise (n+1)).eval 0=0 := by
  induction n with
  | zero => simp [rise]
  | succ n ih => rw [rise,eval_mul,ih,zero_mul]

noncomputable def newtonRead (k : ℕ) : P →ₗ[ℚ] ℚ := (leval 0).comp (delta^k)

private lemma newton_self (k n : ℕ) :
    newtonRead k (rise n) = if k=n then (k.factorial:ℚ) else 0 := by
  induction k generalizing n with
  | zero =>
    cases n with
    | zero => simp [newtonRead,rise]
    | succ n => simp [newtonRead,rise_at_zero]
  | succ k ih =>
    have step (p : P) : newtonRead (k+1) p = newtonRead k (delta p) := by
      simp [newtonRead,pow_succ]
    rw [step]
    cases n with
    | zero => simp [rise,delta_eq]
    | succ n =>
      rw [delta_rise,map_smul,ih]
      by_cases h : k=n
      · subst n;simp [Nat.factorial_succ,smul_eq_mul]
      · simp [h,smul_eq_mul]

theorem newton_coordinate (A : Seq) (n k : ℕ) :
    (k.factorial:ℚ)*trans A rising n k = newtonRead k (A n) := by
  have eq := congrArg (newtonRead k) (reconstruction rising (A n) n (seq_lt A n))
  simp only [map_sum,map_smul,smul_eq_mul] at eq
  change (∑ i∈range (n+1),coord rising (A n) i * newtonRead k (rise i))=_ at eq
  simp only [newton_self,mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_range] at eq
  by_cases hk : k<n+1
  · simpa only [if_pos hk,trans,mul_comm (k.factorial:ℚ)] using eq
  · rw [coord_high _ _ (by omega),mul_zero];simpa only [if_neg hk] using eq

open scoped fwdDiff

private lemma delta_iterations (p : P) (k : ℕ) (y : ℚ) :
    ((delta^k) p).eval (y+k) = (fwdDiff 1)^[k] (fun x : ℚ => p.eval x) y := by
  induction k generalizing y with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',Module.End.mul_apply,delta_eq,eval_sub,eval_comp, Function.iterate_succ_apply']
    unfold fwdDiff
    have ha : y+(k+1:ℕ)=(y+1)+k := by push_cast;ring
    have hb : (X-1:P).eval (y+(k+1:ℕ)) = y+k := by simp;ring
    rw [ha,show (X-1:P).eval (y+1+k)=y+k by rwa [←ha],ih,ih];rfl

theorem shifted_formula (a : ℚ) (n k : ℕ) :
    trans (shifted a) rising n k =
    (∑ j∈range (k+1),(-1:ℚ)^j*(k.choose j:ℚ)*((n:ℚ)+a-j)^n)/(k.factorial:ℚ) := by
  apply (eq_div_iff (by positivity)).mpr
  rw [mul_comm,newton_coordinate]
  change ((delta^k) (shifted a n)).eval 0=_
  have iter := delta_iterations (shifted a n) k (-(k:ℚ))
  rw [neg_add_cancel] at iter
  rw [iter,fwdDiff_iter_eq_sum_shift]
  let f := fun j : ℕ => (-1:ℚ)^j*(k.choose j:ℚ)*((n:ℚ)+a-j)^n
  change _=∑ j∈range (k+1),f j
  rw [←Finset.sum_range_reflect f]
  apply sum_congr rfl;intro j hj
  have hj' : j≤k := by simpa using hj
  simp only [f,show k+1-1=k by omega, Nat.choose_symm hj',Nat.cast_sub hj',
    zsmul_eq_mul,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast,
    nsmul_eq_mul,mul_one]
  change _*(((X+C ((n:ℚ)+a))^n).eval _)=_
  simp [eval_pow];ring_nf <;> simp

private lemma inverse_unique (A B : ℕ → ℕ → ℚ) (diag : ∀ n,A n n=1)
    (h : ∀ n k, product A B n k = if n=k then 1 else 0) : invTable A=B := by
  funext n k
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [invTable]
    have eq := h n k
    rw [product,sum_range_succ,diag,one_mul] at eq
    have e : (∑ j∈range n,if hj : j<n then A n j*invTable A j k else 0)=
        ∑ j∈range n,A n j*B j k := by
      apply sum_congr rfl;intro j hj
      rw [dif_pos (mem_range.mp hj),ih j (mem_range.mp hj)]
    rw [e];linarith

private lemma rise_monic (n : ℕ) : (rise n).Monic := by
  induction n with
  | zero => simp [rise]
  | succ n ih => exact ih.mul (monic_X_add_C _)

private lemma shifted_diag (a : ℚ) (n : ℕ) : trans (shifted a) rising n n = 1 := by
  have e := congrArg (fun p : P => p.coeff n) (reconstruction rising (shifted a n) n (seq_lt _ _))
  change (∑ i∈range (n+1),coord rising (shifted a n) i • rise i).coeff n = _ at e
  rw [sum_range_succ,coeff_add,finsetSum_coeff] at e
  have zero : (∑ i∈range n,(coord rising (shifted a n) i • rise i).coeff n)=0 := by
    apply sum_eq_zero;intro i hi
    have deg : (rise i).natDegree=i := natDegree_eq_of_degree_eq_some (rise_deg i)
    rw [coeff_smul,coeff_eq_zero_of_natDegree_lt (deg.trans_lt (mem_range.mp hi)),smul_zero]
  have rc : (rise n).coeff n=1 := by
    have m := (rise_monic n).coeff_natDegree
    rwa [natDegree_eq_of_degree_eq_some (rise_deg n)] at m
  have pc : (shifted a n).coeff n=1 := by
    have m : (shifted a n).Monic := (monic_X_add_C _).pow n
    simpa using m.coeff_natDegree
  rw [zero] at e
  simpa only [zero_add,coeff_smul,smul_eq_mul,rc,mul_one,pc,trans] using e

private lemma raw_eq (a : ℚ) : raw a=trans (shifted a) rising := by
  funext n k;exact (shifted_formula a n k).symm

theorem raw_inverses : invTable (raw 1)=Stab ∧ invTable (raw 0)=Dtab := by
  constructor
  · rw [raw_eq];exact inverse_unique _ _ (shifted_diag 1) (fun n k => (inverse_blocks n k).1)
  · rw [raw_eq];exact inverse_unique _ _ (shifted_diag 0) (fun n k => (inverse_blocks n k).2.2.1)

theorem first_exact (n k : ℕ) : product (raw 0) (invTable (raw 1)) n k = cayley n k := by
  rw [raw_inverses.1,raw_eq];exact first_product n k

theorem second_exact (n k : ℕ) : product (invTable (raw 1)) (raw 0) n k = laguerre n k := by
  rw [raw_inverses.1,raw_eq];exact second_product n k

theorem column_exact (k : ℕ) :
    column (invTable (raw 1)) k = (1-PowerSeries.X)*column (invTable (raw 0)) k := by
  rw [raw_inverses.1,raw_inverses.2];exact column_formula k

end Original360753

namespace Original360753
open Polynomial Finset
open OMA.S_oeis_a360753 (A B T T_inv t A354795)

private def weight : ℕ → ℚ
  | 0 => 0
  | j+1 => (j:ℚ)+2

private noncomputable def fallingPoly : ℕ → P
  | 0 => 1
  | j+1 => (X-C (weight j))*fallingPoly j

private lemma fall_degree (j : ℕ) : (fallingPoly j).degree=j := by
  induction j with
  | zero => simp [fallingPoly]
  | succ j ih => rw [fallingPoly,degree_mul,degree_X_sub_C,ih];push_cast;ac_rfl

private noncomputable def falling : Seq := ⟨fallingPoly,fall_degree⟩

private lemma fall_monic (j : ℕ) : (fallingPoly j).Monic := by
  induction j with
  | zero => simp [fallingPoly]
  | succ j ih => exact (monic_X_sub_C _).mul ih

private lemma fall_diag (j : ℕ) : (fallingPoly j).coeff j=1 := by
  have hn : (fallingPoly j).natDegree=j := natDegree_eq_of_degree_eq_some (fall_degree j)
  have eq := (fall_monic j).coeff_natDegree
  rw [hn] at eq
  exact eq

private lemma fall_high (j k : ℕ) (h : j<k) : (fallingPoly j).coeff k=0 := by
  apply coeff_eq_zero_of_natDegree_lt
  rw [natDegree_eq_of_degree_eq_some (fall_degree j)]
  exact h

private lemma x_fall (j : ℕ) : X*falling j=falling (j+1)+weight j • falling j := by
  change X*fallingPoly j=(X-C (weight j))*fallingPoly j+weight j • fallingPoly j
  rw [smul_eq_C_mul];ring

private lemma x_rise (j : ℕ) : X*rising j=rising (j+1)+(-(j:ℚ)) • rising j := by
  change X*rise j=rise j*(X+C (j:ℚ))+(-(j:ℚ)) • rise j
  rw [smul_eq_C_mul];simp only [map_neg];ring

private noncomputable def read (F : Seq) (k : ℕ) : P →ₗ[ℚ] ℚ := (basis F).coord k

private lemma read_apply (F : Seq) (k : ℕ) (p : P) : read F k p=coord F p k := rfl

private lemma coords_succ (F : Seq) (w : ℕ → ℚ)
    (law : ∀ j,X*F j=F (j+1)+w j • F j) (p : P) (k : ℕ) :
    coord F (X*p) (k+1)=coord F p k + w (k+1)*coord F p (k+1) := by
  have eq : (read F (k+1)).comp (LinearMap.mulLeft ℚ X)=
      read F k + w (k+1) • read F (k+1) := by
    apply (basis F).ext
    intro j
    simp only [basis_val,LinearMap.comp_apply,LinearMap.mulLeft_apply,law,map_add,map_smul,
      LinearMap.add_apply,LinearMap.smul_apply,read_apply,coord_self,smul_eq_mul]
    by_cases h : j=k
    · subst j;simp
    · by_cases e : j=k+1
      · subst j;simp
      · simp [h,e]
  exact DFunLike.congr_fun eq p

private lemma coords_zero (F : Seq) (w : ℕ → ℚ)
    (law : ∀ j,X*F j=F (j+1)+w j • F j) (p : P) :
    coord F (X*p) 0=w 0*coord F p 0 := by
  have eq : (read F 0).comp (LinearMap.mulLeft ℚ X)=w 0 • read F 0 := by
    apply (basis F).ext
    intro j
    simp only [basis_val,LinearMap.comp_apply,LinearMap.mulLeft_apply,law,map_add,map_smul,
      LinearMap.smul_apply,read_apply,coord_self,smul_eq_mul]
    by_cases h:j=0 <;> simp [h]
  exact DFunLike.congr_fun eq p

private lemma A_coord (n k : ℕ) : (A n k : ℚ)=coord falling (X^n) k := by
  induction n generalizing k with
  | zero =>
    change _=coord falling (X^0) _
    rw [pow_zero];change _=coord falling (falling 0) k
    rw [coord_self];cases k <;> simp [A]
  | succ n ih =>
    rw [pow_succ']
    cases k with
    | zero => rw [coords_zero falling weight x_fall];simp [A,weight]
    | succ k => rw [coords_succ falling weight x_fall,←ih,←ih]
                simp [A,weight]

private lemma A_diag (n : ℕ) : A n n=1 := by
  have front (i j : ℕ) (h : i<j) : A i j=0 := by
    induction i generalizing j with
    | zero => cases j <;> simp_all [A]
    | succ i ih => cases j with
                   | zero => omega
                   | succ j => simp [A,ih j (by omega),ih (j+1) (by omega)]
  induction n with
  | zero => rfl
  | succ n ih => simp [A,ih,front n (n+1) (by omega)]

private lemma B_coeff (n c : ℕ) : (B n c:ℚ)=(fallingPoly n).coeff c := by
  induction n using Nat.strong_induction_on generalizing c with
  | h n ih =>
    rw [B]
    by_cases low : n<c
    · simp [low,fall_high n c low]
    rw [if_neg low]
    by_cases diag:n=c
    · subst c;simp [fall_diag]
    rw [if_neg diag]
    have expansion := reconstruction falling (X^n) n (by rw [degree_X_pow];exact_mod_cast Nat.lt_succ_self n)
    apply_fun (fun p : P => p.coeff c) at expansion
    simp only [finsetSum_coeff,coeff_smul,smul_eq_mul,← A_coord,coeff_X_pow] at expansion
    rw [sum_range_succ,A_diag] at expansion
    have jterm (j : Fin n) :
        ((if c≤j.val then A n j.val*B j.val c else 0 : ℤ):ℚ)=
          (A n j.val:ℚ)*(fallingPoly j.val).coeff c := by
      by_cases hj:c≤j.val
      · simp [hj,ih j j.isLt c]
      · simp [hj,fall_high j c (by omega)]
    rw [Int.cast_neg,Int.cast_sum]
    rw [← Fin.sum_univ_eq_sum_range] at expansion
    change (∑ j : Fin n,(A n j:ℚ)*(fallingPoly j).coeff c)+(1:ℚ)*(fallingPoly n).coeff c =
      (if c=n then 1 else 0) at expansion
    simp only [one_mul,if_neg (Ne.symm diag)] at expansion
    simp_rw [jterm];linarith

private noncomputable def entry (s d r : ℕ) : ℚ := coord falling (X^s * falling d) r

private lemma entry_succ (s d r : ℕ) :
    entry (s+1) d r=entry s (d+1) r+weight d * entry s d r := by
  have eq : X^(s+1)*falling d=X^s*falling (d+1)+weight d • (X^s*falling d) := by
    rw [pow_succ,mul_assoc,x_fall,mul_add,smul_eq_C_mul,smul_eq_C_mul];ring
  change read falling r _=_
  rw [eq,map_add,map_smul];rfl

private lemma entry_out (s d r : ℕ) (hr : r<d) : entry s d r=0 := by
  induction s generalizing d with
  | zero => simp [entry,coord_self,hr.ne']
  | succ s ih => rw [entry_succ,ih (d+1) (by omega),ih d hr];ring

private lemma coord_shift_succ (m r k : ℕ) :
    coord rising ((X+C ((r:ℚ)+1))^(m+1)) (k+1) =
      coord rising ((X+C ((r:ℚ)+1))^m) k+
      ((r:ℚ)-k)*coord rising ((X+C ((r:ℚ)+1))^m) (k+1) := by
  rw [pow_succ',add_mul,←smul_eq_C_mul]
  change read rising (k+1) (_+_) = _
  rw [map_add,map_smul];simp only [read_apply,smul_eq_mul,coords_succ rising _ x_rise];push_cast;ring

private lemma coord_shift_zero (m r : ℕ) :
    coord rising ((X+C ((r:ℚ)+1))^(m+1)) 0 =
      ((r:ℚ)+1)*coord rising ((X+C ((r:ℚ)+1))^m) 0 := by
  rw [pow_succ',add_mul,←smul_eq_C_mul]
  change read rising 0 (_+_) = _
  rw [map_add,map_smul];simp [read_apply,coords_zero rising _ x_rise]

private lemma entry_shift (s d k : ℕ) (hd : 0<d) :
    entry s d (d+k)=coord rising ((X+C (((d+k:ℕ):ℚ)+1))^s) k := by
  induction s generalizing d k with
  | zero =>
    simp only [entry,pow_zero,one_mul,coord_self]
    change _=coord rising (rising 0) k
    rw [coord_self];cases k <;> simp
  | succ s ih =>
    have w : weight d=(d:ℚ)+1 := by cases d <;> simp_all [weight] <;> ring
    rw [entry_succ,w]
    cases k with
    | zero =>
      simp only [Nat.add_zero]
      rw [entry_out _ (d+1) d (by omega),zero_add,coord_shift_zero]
      simpa only [Nat.add_zero] using congrArg (((d:ℚ)+1)*·) (ih d 0 hd)
    | succ k =>
      have hi := ih (d+1) k (by omega)
      rw [show d+1+k=d+(k+1) by omega] at hi
      rw [hi,ih d (k+1) hd,coord_shift_succ]
      push_cast;ring

private lemma entry_sum (r d : ℕ) :
    entry r d r=∑ j∈range (d+1),(B d j:ℚ)*(A (r+j) r:ℚ) := by
  have deg := natDegree_eq_of_degree_eq_some (fall_degree d)
  have ex := (fallingPoly d).as_sum_range
  rw [deg] at ex
  have apply_read := congrArg (fun p:P => read falling r (X^r*p)) ex
  change entry r d r = _
  apply apply_read.trans
  simp only [mul_sum,map_sum]
  apply sum_congr rfl
  intro j _
  rw [←C_mul_X_pow_eq_monomial,←mul_assoc,mul_comm (X^r) (C _),mul_assoc,←pow_add,
    ←smul_eq_C_mul,map_smul,read_apply,←A_coord,B_coeff]
  rfl

private lemma T_shifted (r k : ℕ) : (T (r+1) (k+1):ℚ)=Ttab r k := by
  by_cases hi : r<k
  · rw [show Ttab r k=0 from coord_high _ _ hi]
    simp [T,hi]
  by_cases eq:r=k
  · subst k
    have b : B 0 0=1 := by rw [B];simp
    simp [T,b,A_diag,Ttab,shifted_diag]
  have hk : k<r := by omega
  obtain ⟨d,hh⟩ : ∃ d : ℕ,r=d+k ∧ 0<d := ⟨r-k,by omega,by omega⟩
  obtain ⟨rfl,hd⟩:=hh
  have s:=entry_sum (d+k) d
  rw [entry_shift (d+k) d k hd] at s
  rw [T]
  simp only [Nat.add_one_ne_zero,false_and,ite_false,false_or,Nat.add_lt_add_iff_right,
    show ¬d+k<k by omega,show d+k+1-(k+1)=d by omega,Nat.add_sub_cancel,Int.cast_sum,Int.cast_mul]
  exact s.symm

private lemma inv_block (r k : ℕ) : (T_inv (r+1) (k+1):ℚ)=Stab r k := by
  induction r using Nat.strong_induction_on generalizing k with
  | h r ih =>
    rw [T_inv]
    by_cases high:r<k
    · simp [high,show Stab r k=0 from coord_high _ _ high]
    have orig:=(inverse_blocks r k).1
    rw [product,sum_range_succ,show Ttab r r=1 from shifted_diag 1 r,one_mul] at orig
    by_cases diag:r=k
    · subst k
      have small (j : ℕ) (h:j<r) : Ttab r j*Stab j r=0 := by rw [show Stab j r=0 from coord_high _ _ h,mul_zero]
      rw [sum_eq_zero fun j hj => small j (mem_range.mp hj)] at orig
      simpa using orig.symm
    have cond : ¬ r+1<k+1 := by omega
    simp only [if_neg cond,if_neg (show r+1≠k+1 by omega),Int.cast_neg,Int.cast_sum]
    rw [Fin.sum_univ_succ]
    have one (j:Fin r) : ((if k+1≤j.succ.val then T (r+1) j.succ.val * T_inv j.succ.val (k+1) else 0:ℤ):ℚ)=
        Ttab r j*Stab j k := by
      change ((if k+1≤j.val+1 then T (r+1) (j.val+1) * T_inv (j.val+1) (k+1) else 0:ℤ):ℚ)=_
      by_cases hj:k≤j.val
      · simp [hj,T_shifted,ih j j.isLt]
      · have z : Stab j k=0:=coord_high _ _ (by omega)
        simp [hj,z]
    have zeroTerm : ((if k+1≤(0:Fin (r+1)).val then T (r+1) (0:Fin (r+1)).val *
        T_inv (0:Fin (r+1)).val (k+1) else 0:ℤ):ℚ)=0 := by
      rw [if_neg (show ¬k+1≤(0:Fin (r+1)).val by change ¬k+1≤0;omega),Int.cast_zero]
    rw [zeroTerm,zero_add]
    simp_rw [one]
    rw [←Fin.sum_univ_eq_sum_range,if_neg diag] at orig;linarith

private noncomputable def atCoeff (p : P) (x : ℚ) (i : ℕ) := (taylor x p).coeff i

private lemma deriv_eval (p : P) (k : ℕ) (x : ℚ) :
    (derivative^[k] p).eval x=(k.factorial:ℚ)*atCoeff p x k := by
  rw [atCoeff,taylor_coeff,←factorial_smul_hasseDeriv]
  simp [nsmul_eq_mul]

private lemma D_coeff (n k : ℕ) :
    Dtab n k=atCoeff (rise n) (-(k:ℚ)) k-(k+1:ℚ)*atCoeff (rise n) (-(k:ℚ)) (k+1) := by
  rw [Dtab,read_trans]
  simp only [readPow,LinearMap.smul_apply,LinearMap.sub_apply,LinearMap.comp_apply,
    Module.End.pow_apply,leval_apply,smul_eq_mul,sub_zero]
  change _*((derivative^[k] (rise n)).eval _-(derivative^[k+1] (rise n)).eval _)=_
  rw [deriv_eval,deriv_eval,Nat.factorial_succ]
  push_cast
  field_simp

private lemma atCoeff_mul (p : P) (x b : ℚ) (k : ℕ) :
    atCoeff ((X+C b)*p) x (k+1)=atCoeff p x k+(x+b)*atCoeff p x (k+1) := by
  simp only [atCoeff,taylor_mul,map_add,taylor_X,taylor_C,add_assoc,←C_add,add_mul,coeff_add,
    coeff_X_mul,coeff_C_mul]

private lemma atCoeff_mul_zero (p : P) (x b : ℚ) :
    atCoeff ((X+C b)*p) x 0=(x+b)*atCoeff p x 0 := by
  simp [atCoeff]

private lemma first_rise (n : ℕ) : rise (n+1)=X*taylor 1 (rise n) := by
  induction n with
  | zero => simp [rise]
  | succ n ih =>
    conv_lhs => rw [rise,ih]
    conv_rhs => rw [rise,taylor_mul,map_add,taylor_X,taylor_C]
    simp only [Nat.cast_succ,map_add,map_one];ring

private lemma position (p : P) (x : ℚ) (k : ℕ) : atCoeff (taylor 1 p) x k=atCoeff p (x+1) k := by
  simp only [atCoeff,taylor_taylor,add_comm]

private lemma move_one (p : P) (x : ℚ) (k : ℕ) :
    atCoeff p x k=atCoeff (taylor (-1) p) (x+1) k := by
  simp only [atCoeff,taylor_taylor];congr 2 <;> ring

private lemma coeff_prev (n k : ℕ) :
    atCoeff (rise (n+1)) (-(k+1:ℚ)) (k+1)=Dtab n k := by
  rw [first_rise,D_coeff]
  have co:=atCoeff_mul (taylor 1 (rise n)) (-(k+1:ℚ)) 0 k
  simp only [map_zero,add_zero,position,show -(k+1:ℚ)+1=-(k:ℚ) by ring] at co
  rw [co];ring

private lemma translated (n : ℕ) :
    taylor (-1) (rise (n+1))=rise (n+1)-(n+1:ℚ) • rise n := by
  simpa [taylor_apply,sub_eq_add_neg] using shift_rise_two n

private lemma D_recur (n k : ℕ) :
    Dtab (n+2) (k+1)=((n:ℚ)-k)*Dtab (n+1) (k+1)+Dtab (n+1) k-(n+2:ℚ)*Dtab n k := by
  let x : ℚ := -(k+1:ℚ)
  let y : ℚ := -(k:ℚ)
  have shift : x+1=y := by dsimp [x,y];ring
  have aux (i : ℕ) : atCoeff (rise (n+1)) x i=
      atCoeff (rise (n+1)) y i-(n+1:ℚ)*atCoeff (rise n) y i := by
    rw [move_one,shift,translated]
    simp [atCoeff,coeff_smul]
  have isolate :
      atCoeff (rise (n+1)) x k-(k+1:ℚ)*atCoeff (rise (n+1)) x (k+1)=
      Dtab (n+1) k-(n+1:ℚ)*Dtab n k := by
    rw [aux,aux,D_coeff,D_coeff]
    dsimp [y];ring
  have p : rise (n+2)=(X+C ((n:ℚ)+1))*rise (n+1) := by
    rw [rise,mul_comm,Nat.cast_succ]
  rw [D_coeff (n+2),D_coeff (n+1) (k+1),p]
  simp only [Nat.cast_succ,atCoeff_mul]
  change atCoeff (rise (n+1)) x k+(x+((n:ℚ)+1))*atCoeff (rise (n+1)) x (k+1) -
    ((k:ℚ)+1+1)*(atCoeff (rise (n+1)) x (k+1)+(x+((n:ℚ)+1))*atCoeff (rise (n+1)) x (k+2))=_
  have h:=coeff_prev n k
  change atCoeff (rise (n+1)) x (k+1)=Dtab n k at h
  dsimp only [x] at *
  linear_combination isolate-h

private lemma D_zero_recur (n : ℕ) :
    Dtab (n+2) 0=(n+1:ℚ)*Dtab (n+1) 0 := by
  have p : rise (n+2)=(X+C ((n:ℚ)+1))*rise (n+1) := by rw [rise,mul_comm,Nat.cast_succ]
  rw [D_coeff,D_coeff,p,atCoeff_mul,atCoeff_mul_zero]
  have van : atCoeff (rise (n+1)) 0 0=0 := by
    simp only [atCoeff,taylor_coeff_zero,rise_at_zero]
  simp [van]

private lemma D_diag (r : ℕ) : Dtab r r=1 := by
  have eq:=(inverse_blocks r r).2.2.1
  rw [product,sum_range_succ,show Ctab r r=1 from shifted_diag 0 r,one_mul] at eq
  have vanish (j : ℕ) (hj : j∈range r) : Ctab r j*Dtab j r=0 := by
    have z : Dtab j r=0:=coord_high _ _ (mem_range.mp hj)
    rw [z,mul_zero]
  rw [sum_eq_zero vanish] at eq
  simpa using eq

private lemma signed_diag (r : ℕ) : A354795 (r+1) (r+1)=1 := by
  rw [A354795,t];simp

private lemma signed_high (r k : ℕ) (hr:r<k) : A354795 (r+1) (k+1)=0 := by simp [A354795,hr]

private lemma signed_recur (n k : ℕ) (hk:k≤n) :
    A354795 (n+3) (k+2)=((n:ℤ)-k)*A354795 (n+2) (k+2)+A354795 (n+2) (k+1)-
      (n+2:ℤ)*A354795 (n+1) (k+1) := by
  have h3 : ¬n+3<k+2 := by omega
  have h2 : ¬n+2<k+2 := by omega
  have h21 : ¬n+2<k+1 := by omega
  have h1 : ¬n+1<k+1 := by omega
  simp only [A354795,if_neg h3,if_neg h2,if_neg h21,if_neg h1]
  rw [t]
  simp only [if_neg h3,if_neg (show n+3≠k+2 by omega),if_neg (show k+2≠0 by omega),
    show n+3-2=n+1 by omega,show n+3-1=n+2 by omega,show k+2-1=k+1 by omega,
    show n+3-(k+2)=(n-k)+1 by omega,show n+2-(k+2)=n-k by omega,
    show n+2-(k+1)=(n-k)+1 by omega,show n+1-(k+1)=n-k by omega,pow_succ]
  push_cast;ring

private lemma signed_zero (n : ℕ) :
    A354795 (n+3) 1=(n+1:ℤ)*A354795 (n+2) 1 := by
  have z (m : ℕ) : t (m+1) 0=0 := by rw [t];simp
  simp only [A354795,if_neg (show ¬n+3<1 by omega),if_neg (show ¬n+2<1 by omega),
    show n+3-1=n+2 by omega,show n+2-1=n+1 by omega]
  rw [t]
  simp only [if_neg (show ¬n+3<1 by omega),if_neg (show n+3≠1 by omega),if_neg (by decide : (1:ℕ)≠0),
    show n+3-2=n+1 by omega,show n+3-1=n+2 by omega,show 1-1=0 by decide,z,mul_zero,zero_sub,add_zero]
  rw [pow_succ _ (n+1)]
  push_cast;ring

private lemma signed_D (r k : ℕ) : (A354795 (r+1) (k+1):ℚ)=Dtab r k := by
  induction r using Nat.strong_induction_on generalizing k with
  | h r ih =>
    by_cases high:r<k
    · rw [signed_high r k high,show Dtab r k=0 from coord_high _ _ high];rfl
    by_cases diag:r=k
    · subst k;rw [signed_diag,D_diag];rfl
    cases r with
    | zero => omega
    | succ r =>
      cases r with
      | zero =>
        obtain rfl : k=0 := by omega
        have a : t 0 0=1 := by rw [t] <;> norm_num
        have b : t 1 0=0 := by rw [t] <;> norm_num
        have c : t 2 1=1 := by rw [t] <;> norm_num [a,b]
        rw [show A354795 2 1 = -1 by norm_num [A354795,c],D_coeff]
        norm_num [rise,atCoeff]
      | succ n =>
        cases k with
        | zero =>
          rw [signed_zero n,D_zero_recur]
          push_cast
          rw [ih (n+1) (by omega) 0]
        | succ k =>
          rw [signed_recur n k (by omega),D_recur n k]
          push_cast
          rw [ih (n+1) (by omega) (k+1),ih (n+1) (by omega) k,ih n (by omega) k]

theorem registered_formula : ∀ n k : ℕ, 1≤k → k≤n →
    T_inv n k=A354795 n k-((n:ℤ)-1)*A354795 (n-1) k := by
  intro n k positive order
  obtain ⟨j,rfl⟩ : ∃ j,k=j+1 := ⟨k-1,by omega⟩
  obtain ⟨r,rfl⟩ : ∃ r,n=r+1 := ⟨n-1,by omega⟩
  cases r with
  | zero =>
    obtain rfl : j=0 := by omega
    norm_num [T_inv,signed_diag]
  | succ r =>
    apply Int.cast_injective (α:=ℚ)
    push_cast
    rw [inv_block,signed_D,signed_D,S_from_D];ring

end Original360753

theorem OMA.solution : type_of% @OMA.S_oeis_a360753.main := by
  exact Original360753.registered_formula
