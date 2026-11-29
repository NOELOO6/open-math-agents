import OMAStatements.S_oeis_a307804

namespace OMA.S_oeis_a307804

open PowerSeries Finset

private lemma fne (n : ℕ) : (n.factorial:ℚ) ≠ 0 := by positivity

@[simp] lemma ec_egf (a : ℕ → ℚ) (n : ℕ) : ec (egf a) n=a n := by
  simp [ec,egf,field]

private lemma ec_ext {P Q : S} (h : ∀ n,ec P n=ec Q n) : P=Q := by
  ext n;exact mul_left_cancel₀ (fne n) (h n)

private lemma ec_mul (P Q : S) (n : ℕ) :
    ec (P*Q) n=∑ j∈range (n+1),(n.choose j:ℚ)*ec P j*ec Q (n-j) := by
  simp only [ec,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro j hj
  have h : (n.choose j:ℚ)*j.factorial*(n-j).factorial=n.factorial :=
    by exact_mod_cast Nat.choose_mul_factorial_mul_factorial (show j ≤ n by simp at hj;omega)
  linear_combination -coeff j P*coeff (n-j) Q*h

private lemma ec_der (P : S) (n : ℕ) : ec (derivative ℚ P) n=ec P (n+1) := by
  simp [ec,coeff_derivative,Nat.factorial_succ];ring

private lemma ec_X (P : S) (n : ℕ) : ec (X*P) (n+1)=(n+1:ℚ)*ec P n := by
  simp [ec,coeff_succ_X_mul,Nat.factorial_succ];ring

private lemma ec_sub (P Q : S) (n : ℕ) : ec (P-Q) n=ec P n-ec Q n := by
  simp [ec,mul_sub]

lemma F_zero (b : ℕ → ℚ) : constantCoeff (F b)=0 := by simp [F,egf]

lemma F_linear (b : ℕ → ℚ) (h : b 1=1) : coeff 1 (F b)=1 := by simp [F,egf,h]

lemma F_ec (b : ℕ → ℚ) (n : ℕ) : ec (F b) (n+1)=b (n+1) := by simp [F]

private lemma col_der (b : ℕ → ℚ) (k : ℕ) :
    derivative ℚ (col b (k+1))=col b k*derivative ℚ (F b) := by
  simp only [col,Derivation.leibniz,derivative_C,zero_mul,add_zero,Derivation.leibniz_pow,smul_eq_mul,
    Nat.cast_ofNat,Nat.add_sub_cancel]
  rw [Nat.factorial_succ,Nat.cast_mul,mul_inv_rev, map_mul]
  have h : C (((k+1:ℕ):ℚ)⁻¹)*((k+1:ℕ):S)=1 := by
    rw [←map_natCast (C : ℚ →+* S),←map_mul,inv_mul_cancel₀ (by positivity),map_one]
  push_cast at *;linear_combination (C ((k.factorial:ℚ)⁻¹)*(F b)^k*derivative ℚ (F b))*h

private lemma X_factor (P : S) (h : constantCoeff P=0) :
    P=X*PowerSeries.mk (fun i => coeff (i+1) P) := by
  ext n;cases n with
  | zero => simpa [coeff_zero_eq_constantCoeff] using h
  | succ n => rw [coeff_succ_X_mul,coeff_mk]

lemma col_low (b : ℕ → ℚ) (n k : ℕ) (h : n < k) : coeff n (col b k)=0 := by
  rw [col,coeff_C_mul,X_factor (F b) (F_zero b),mul_pow,coeff_X_pow_mul',if_neg (by omega),mul_zero]

lemma col_diag (b : ℕ → ℚ) (h : b 1=1) (n : ℕ) : ec (col b n) n=1 := by
  rw [ec,col,coeff_C_mul,X_factor (F b) (F_zero b),mul_pow,coeff_X_pow_mul',if_pos le_rfl,
    Nat.sub_self,coeff_zero_eq_constantCoeff,map_pow,constantCoeff_mk,F_linear _ h]
  simp only [one_pow,mul_one];exact mul_inv_cancel₀ (fne n)

theorem table_ec (b : ℕ → ℚ) (n k : ℕ) : table b n k=ec (col b k) n := by
  induction k generalizing n with
  | zero => cases n <;> simp [table,col,ec,coeff_one]
  | succ k ih => cases n with
    | zero => simp [table,ec,col_low b 0 (k+1) (by omega)]
    | succ n =>
      rw [table,←ec_der,col_der,mul_comm,ec_mul]
      apply Finset.sum_congr rfl;intro i hi
      rw [ec_der,F_ec,ih]

private lemma aux_pos (b : ℕ → ℚ) (n : ℕ) (hn : 0 < n) :
    aux b n=n*b (n+1)-∑ j∈Icc 1 (n-1),((n+1).choose (j+1):ℚ)*b (n-j+1)*aux b j := by
  rw [aux,if_neg hn.ne'];congr 1;apply Finset.sum_congr rfl
  intro j hj;have := Finset.mem_Icc.mp hj;rw [dif_pos (by omega)]

noncomputable def auxSeries (b : ℕ → ℚ) := egf (fun n => if n < 2 then 0 else aux b (n-1))

private lemma ec_aux_succ (b : ℕ → ℚ) (j : ℕ) :
    ec (auxSeries b) (j+1)=aux b j := by
  cases j with
  | zero => rw [auxSeries,ec_egf,aux];norm_num
  | succ j => simp [auxSeries]

private lemma aux_add (b : ℕ → ℚ) (hb : b 1=1) (n : ℕ) :
    ∑ j∈range (n+1),((n+1).choose (j+1):ℚ)*b (n-j+1)*aux b j=n*b (n+1) := by
  have hz : aux b 0=0 := by rw [aux];simp
  by_cases hn : n=0
  · simp [hn,hz]
  let t := fun j => ((n+1).choose (j+1):ℚ)*b (n-j+1)*aux b j
  have sum : ∑ j∈Icc 1 (n-1),t j=∑ j∈range n,t j := by
    apply Finset.sum_subset_zero_on_sdiff (by intro j hj;simp at hj ⊢;omega)
    · intro j hj;have hh := Finset.mem_sdiff.mp hj
      simp at hh;have : j=0 := by omega
      simp [this,t,hz]
    · simp
  change ∑ j∈range (n+1),t j=_
  rw [Finset.sum_range_succ,←sum]
  have endTerm : t n=aux b n := by simp [t,hb]
  rw [endTerm,aux_pos b n (Nat.pos_of_ne_zero hn)]
  dsimp [t];ring

theorem auxiliary_identity (b : ℕ → ℚ) (hb : b 1=1) :
    auxSeries b*derivative ℚ (F b)=X*derivative ℚ (F b)-F b := by
  apply ec_ext;intro n
  cases n with
  | zero => simp [ec,coeff_zero_eq_constantCoeff,auxSeries,F,egf]
  | succ n =>
    rw [ec_mul,ec_sub,ec_X,ec_der,F_ec,Finset.sum_range_succ']
    have zeroTerm : ec (auxSeries b) 0=0 := by simp [auxSeries]
    simp only [zeroTerm,mul_zero,zero_mul,add_zero]
    simp_rw [ec_aux_succ,ec_der,F_ec]
    have hm (j : ℕ) : n+1-(j+1)=n-j := by omega
    simp only [hm]
    conv_lhs => arg 2;ext j;rw [mul_right_comm]
    rw [aux_add b hb n];ring

private lemma col_raise (b : ℕ → ℚ) (k : ℕ) :
    col b k*F b=C (k+1:ℚ)*col b (k+1) := by
  simp only [col, Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_inv_rev,map_mul,pow_succ]
  have h' : C ((k:ℚ)+1)*C (((k:ℚ)+1)⁻¹)=(1:S) := by
    rw [←map_mul,mul_inv_cancel₀ (by positivity),map_one]
  linear_combination -(C ((k.factorial:ℚ)⁻¹)*F b^k*F b)*h'

private lemma ec_scale (a : ℚ) (P : S) (n : ℕ) : ec (C a*P) n=a*ec P n := by simp [ec,coeff_C_mul];ring

private lemma ec_col_aux (b : ℕ → ℚ) (hb : b 1=1) (k : ℕ) :
    X*derivative ℚ (col b (k+1))-C (k+1:ℚ)*col b (k+1)=auxSeries b*derivative ℚ (col b (k+1)) := by
  rw [col_der,←col_raise]
  linear_combination -(col b k)*(auxiliary_identity b hb)

private lemma euler_ec (P : S) (n : ℕ) : ec (X*derivative ℚ P) n=n*ec P n := by
  cases n with
  | zero => simp [ec,coeff_zero_eq_constantCoeff]
  | succ n => rw [ec_X,ec_der];push_cast;rfl

private lemma table_low (b : ℕ → ℚ) (n k : ℕ) (h : n < k) : table b n k=0 := by
  rw [table_ec,ec,col_low _ _ _ h,mul_zero]

theorem column_formula (b : ℕ → ℚ) (hb : b 1=1) (n k : ℕ) (hk : 0 < k) (hn : k < n) :
    table b n k=(∑ j∈Icc 2 (n-k+1),aux b (j-1)*(n.choose j:ℚ)*table b (n-j+1) k)/
      ((n:ℚ)-k) := by
  obtain ⟨t,rfl⟩ : ∃ t,k=t+1 := ⟨k-1,by omega⟩
  apply (eq_div_iff (by exact_mod_cast (show (n:ℤ)-(t+1) ≠ 0 by omega))).mpr
  have eq := congrArg (fun P => ec P n) (ec_col_aux b hb t)
  change ec (_-_) n=ec (_*_) n at eq
  rw [ec_sub,euler_ec,ec_scale,ec_mul] at eq
  simp only [ec_der,←table_ec] at eq
  have res : (∑ j∈Icc 2 (n-(t+1)+1),aux b (j-1)*(n.choose j:ℚ)*table b (n-j+1) (t+1))=
      ∑ j∈range (n+1),(n.choose j:ℚ)*ec (auxSeries b) j*table b (n-j+1) (t+1) := by
    apply Finset.sum_subset_zero_on_sdiff (by intro j hj;simp at hj ⊢;omega)
    · intro j hj
      obtain ⟨hj1,hj2⟩ := Finset.mem_sdiff.mp hj
      simp only [Finset.mem_Icc,Finset.mem_range] at hj1 hj2
      by_cases hsmall : j < 2
      · simp only [auxSeries,ec_egf,if_pos hsmall,mul_zero,zero_mul]
      · rw [table_low _ _ _ (by omega)];ring
    · intro j hj;have := Finset.mem_Icc.mp hj
      simp only [auxSeries,ec_egf,if_neg (show ¬j < 2 by omega)];ring
  rw [res,←eq];push_cast;ring

theorem table_diagonal (b : ℕ → ℚ) (hb : b 1=1) (n : ℕ) : table b n n=1 := by
  rw [table_ec,col_diag _ hb]

lemma F_unit (b : ℕ → ℚ) (hb : b 1=1) : IsUnit (coeff 1 (F b)) := by rw [F_linear _ hb];exact isUnit_one

private lemma F_has (b : ℕ → ℚ) : HasSubst (F b) := HasSubst.of_constantCoeff_zero' (F_zero b)

private lemma undo_rate (b : ℕ → ℚ) (hb : b 1=1) : subst (F b) (rate b hb)=derivative ℚ (F b) := by
  rw [rate,subst_comp_subst_apply (HasSubst.substInvOfIsUnit ..) (F_has b),
    subst_substInvOfIsUnit_left _ (F_zero b) _,X_subst]

private lemma power_low (b : ℕ → ℚ) (n k : ℕ) (h : n < k) : coeff n ((F b)^k)=0 := by
  rw [X_factor (F b) (F_zero b),mul_pow,coeff_X_pow_mul',if_neg (by omega)]

private lemma substituted (b : ℕ → ℚ) (P : S) (n : ℕ) :
    coeff n (subst (F b) P)=∑ j∈range (n+1),coeff j P*coeff n ((F b)^j) := by
  rw [coeff_subst' (F_has b)]
  simp only [smul_eq_mul]
  apply finsum_eq_sum_of_support_subset
  intro j hj;by_contra h
  have hlt : n < j := by simpa [Nat.lt_succ_iff] using h
  exact hj (by change coeff j P*coeff n ((F b)^j)=0;rw [power_low _ _ _ hlt,mul_zero])

private lemma raise_weight (b : ℕ → ℚ) (n j : ℕ) :
    ec ((F b)^j) n=j.factorial*table b n j := by
  rw [table_ec,col,ec_scale]
  field_simp [fne]

theorem production (b : ℕ → ℚ) (hb : b 1=1) (n k : ℕ) :
    table b (n+1) (k+1)=∑ j∈Icc k n,(j.choose k:ℚ)*inverseEuler b hb (j-k)*table b n j := by
  rw [table_ec,←ec_der,col_der,←undo_rate b hb]
  have inner : col b k*subst (F b) (rate b hb)=subst (F b) (C ((k.factorial:ℚ)⁻¹)*X^k*rate b hb) := by
    rw [col,subst_mul (F_has b),subst_mul (F_has b),subst_C,subst_pow (F_has b),subst_X (F_has b)]
    rfl
  rw [inner,ec,substituted,Finset.mul_sum]
  symm;apply Finset.sum_subset_zero_on_sdiff (by intro j hj;simp at hj ⊢;omega)
  · intro j hj
    obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp hj
    simp only [Finset.mem_Icc,Finset.mem_range] at h1 h2
    rw [mul_assoc (C _) (X^k) _,coeff_C_mul,coeff_X_pow_mul',if_neg (by omega)];ring
  · intro j hj
    have hh := Finset.mem_Icc.mp hj
    rw [mul_assoc (C _) (X^k) _,coeff_C_mul,coeff_X_pow_mul',if_pos hh.1,inverseEuler,ec]
    have he := raise_weight b n j
    unfold ec at he
    have hfac : (j.choose k:ℚ)*k.factorial*(j-k).factorial=j.factorial := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hh.1
    field_simp [fne];linear_combination coeff (j-k) (rate b hb) *
      ((table b n j)*hfac-he)

private lemma singleton_matrix {G : Matrix 1} (h : Regular G) :
    G = fun _ _ => (2 : Fin 3) := by
  funext i j
  fin_cases i; fin_cases j
  have a := h.1 (0 : Fin 1)
  simpa [Fin.sum_univ_one, Fin.ext_iff] using a

lemma connected_one : connectedCount 1 = 1 := by
  classical
  have h : (univ.filter (fun G : Matrix 1 => Regular G ∧ Connected G)) =
      {fun _ _ => (2 : Fin 3)} := by
    ext G
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · exact fun hr => singleton_matrix hr.1
    · rintro rfl
      constructor
      · simp [Regular, Fin.sum_univ_one]
      · intro A hA hproper
        exfalso
        apply hproper
        obtain ⟨i, hi⟩ := hA
        apply eq_univ_of_forall
        intro j
        simpa only [Subsingleton.elim j i] using hi
  simp [connectedCount, h]

theorem graph_column (n k : ℕ) (hk : 0 < k) (hn : k < n) :
    graphEntry n k = (∑ j∈Icc 2 (n-k+1),
      aux connectedCount (j-1)*(n.choose j:ℚ)*graphEntry (n-j+1) k)/((n:ℚ)-k) := by
  simpa only [graphEntry, ←table_ec] using column_formula connectedCount connected_one n k hk hn

theorem graph_diagonal (n : ℕ) : graphEntry n n = 1 := by
  exact col_diag _ connected_one n

theorem graph_production (n k : ℕ) :
    graphEntry (n+1) (k+1) = ∑ j∈Icc k n,
      (j.choose k:ℚ)*inverseEuler connectedCount connected_one (j-k)*graphEntry n j := by
  simpa only [graphEntry, ←table_ec] using production connectedCount connected_one n k

end OMA.S_oeis_a307804

open OMA.S_oeis_a307804 in
theorem OMA.solution : type_of% @OMA.S_oeis_a307804.main :=
  ⟨fun b h => ⟨table_diagonal b h, column_formula b h, production b h⟩,
    connected_one, graph_diagonal, graph_column, graph_production⟩
