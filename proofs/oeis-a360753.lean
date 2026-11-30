import OMAStatements.S_oeis_a360753

namespace OMA.S_oeis_a360753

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

end OMA.S_oeis_a360753

open OMA.S_oeis_a360753 in
theorem OMA.solution : type_of% @OMA.S_oeis_a360753.main :=
  ⟨first_exact,second_exact,column_exact⟩
