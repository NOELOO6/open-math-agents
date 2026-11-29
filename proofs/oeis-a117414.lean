import OMAStatements.S_oeis_a117414
namespace OMA.S_oeis_a117414
open Finset
abbrev S := PowerSeries ℚ
abbrev P := Polynomial ℚ
noncomputable def ec (f : S) (n : ℕ) : ℚ := n.factorial*PowerSeries.coeff n f
noncomputable def forward (b : ℕ → ℚ) (n : ℕ) := ∑ k∈range (n+1),A117411 n k*b k

private lemma ec_mul (P Q : S) (n : ℕ) :
    ec (P*Q) n=∑ j ∈ range (n+1),(n.choose j:ℚ)*ec P j*ec Q (n-j) := by
  simp only [ec,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.mul_sum]
  apply sum_congr rfl;intro j hj
  have h : ((n.choose j:ℚ)*j.factorial*(n-j).factorial)=(n.factorial:ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ (mem_range.mp hj))
  linear_combination (norm := ring_nf) -PowerSeries.coeff j P*PowerSeries.coeff (n-j) Q*h

private lemma ec_cos (n : ℕ) : ec (PowerSeries.cos ℚ) n =
    if Even n then (-1:ℚ)^(n/2) else 0 := by
  by_cases h : Even n <;> simp [ec,PowerSeries.cos,h] <;> field_simp

private lemma ec_sin (n : ℕ) : ec (PowerSeries.sin ℚ) n =
    if Even n then 0 else (-1:ℚ)^(n/2) := by
  by_cases h : Even n <;> simp [ec,PowerSeries.sin,h] <;> field_simp

private lemma ec_Xmul (p : S) (n : ℕ) :
    ec (PowerSeries.X*p) (n+1)=(n+1:ℚ)*ec p n := by
  simp [ec,PowerSeries.coeff_succ_X_mul,Nat.factorial_succ];ring

private lemma sign_twice (n : ℕ) : (-1:ℚ)^(n+n)=1 := by rw [←two_mul,pow_mul];norm_num
private lemma signs (a b : ℕ) (h : b≤a) : (-1:ℚ)^a*(-1:ℚ)^(a-b)=(-1:ℚ)^b := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left,pow_add,mul_assoc,←pow_add,sign_twice,mul_one]

private lemma cosine_convolution (f : S) (j : ℕ) :
    ∑ k ∈ range (j+1),(-1:ℚ)^k*ec f (2*k)*((2*j).choose (2*k):ℚ)=
      (-1:ℚ)^j*ec (f*PowerSeries.cos ℚ) (2*j) := by
  rw [ec_mul,mul_sum]
  let F (i : ℕ) := (-1:ℚ)^j*((2*j).choose i*ec f i*ec (PowerSeries.cos ℚ) (2*j-i))
  have e : (∑ i∈(range (2*j+1)).filter Even,F i)=∑ i∈range (2*j+1),F i := by
    apply sum_subset (filter_subset _ _);intro i hi he
    have hn : ¬Even i := fun h => he (mem_filter.mpr ⟨hi,h⟩)
    have hdiff : ¬Even (2*j-i) := by rw [Nat.even_iff] at hn ⊢;have := mem_range.mp hi;omega
    simp [F,ec_cos,hdiff]
  change _=∑ i∈range (2*j+1),F i
  rw [←e]
  apply sum_nbij' (fun k => 2*k) (fun i => i/2)
  · intro k hk;have := mem_range.mp hk;exact mem_filter.mpr ⟨mem_range.mpr (by omega),even_two_mul _⟩
  · intro i hi;obtain ⟨hh,_⟩ := mem_filter.mp hi;have := mem_range.mp hh;exact mem_range.mpr (by omega)
  · intro k _;omega
  · intro i hi;have h := Nat.even_iff.mp (mem_filter.mp hi).2;omega
  · intro k hk
    have h : k≤j := Nat.le_of_lt_succ (mem_range.mp hk)
    have he : 2*j-2*k=2*(j-k) := by omega
    dsimp only [F]
    rw [he,ec_cos,if_pos (even_two_mul _),show 2*(j-k)/2=j-k by omega]
    linear_combination -ec f (2*k)*((2*j).choose (2*k):ℚ)*signs j k h

open Polynomial in
private noncomputable def weight (n : ℕ) (f : S) : P →ₗ[ℚ] ℚ :=
  ∑ k∈range (n+1), ((-1:ℚ)^k*ec f (2*k)) • lcoeff ℚ (2*k)

open Polynomial in
private lemma weight_apply (n : ℕ) (f : S) (p : P) :
    weight n f p=∑ k∈range (n+1), (-1:ℚ)^k*ec f (2*k)*p.coeff (2*k) := by
  simp [weight,lcoeff_apply,smul_eq_mul]

open Polynomial in
private lemma weight_shift (n j : ℕ) (hj : j≤n) (f : S) :
    weight n f ((X+1)^(2*j))=(-1:ℚ)^j*ec (f*PowerSeries.cos ℚ) (2*j) := by
  rw [weight_apply];simp_rw [coeff_X_add_one_pow]
  rw [←cosine_convolution]
  symm;apply sum_subset (range_mono (by omega))
  intro k hk h
  have hlt : 2*j<2*k := by simp only [mem_range,not_lt] at h;omega
  rw [Nat.choose_eq_zero_of_lt hlt];push_cast;ring

open Polynomial in
private lemma quadratic_coeff (n k : ℕ) (hk : k≤n) :
    (-1:ℚ)^n*(-1:ℚ)^k*(((X^2+2*X:P)^n).coeff (2*k))=A117411 n k := by
  rw [show (X^2+2*X:P)=X*(X+C (2:ℚ)) by rw [show (C (2:ℚ):P)=2 from map_ofNat _ _];ring,mul_pow,coeff_X_pow_mul',A117411]
  by_cases h : n≤2*k
  · rw [if_pos h,coeff_X_add_C_pow,show n-(2*k-n)=2*(n-k) by omega,
      show n.choose (2*k-n)=n.choose (2*(n-k)) by
        rw [←Nat.choose_symm (show 2*k-n≤n by omega)];congr 1;omega]
    have sg : (-1:ℚ)^n*(-1:ℚ)^k=(-1:ℚ)^(n-k) := by
      simpa only [Nat.sub_sub_self hk] using signs n (n-k) (Nat.sub_le ..)
    rw [sg,show (2:ℚ)^(2*(n-k))=4^(n-k) by rw [pow_mul];norm_num,
      show (-4:ℚ)=(-1)*4 by norm_num,mul_pow];ring
  · rw [if_neg h,Nat.choose_eq_zero_of_lt (show n<2*(n-k) by omega)];simp


open Polynomial in
theorem forward_transform (f : S) (n : ℕ) :
    forward (fun k => ec f (2*k)) n =
      ∑ j∈range (n+1),(n.choose j:ℚ)*ec (f*PowerSeries.cos ℚ) (2*j) := by
  let w := weight n f
  have lhs : forward (fun k => ec f (2*k)) n=(-1:ℚ)^n*w ((X^2+2*X)^n) := by
    rw [forward,show w=weight n f by rfl,weight_apply,mul_sum]
    apply sum_congr rfl;intro k hk
    rw [←quadratic_coeff n k (Nat.le_of_lt_succ (mem_range.mp hk))];ring
  have poly : ((X^2+2*X:P)^n)=∑ j∈range (n+1),
      (((-1:ℚ)^(n-j)*(n.choose j:ℚ)) • ((X+1)^(2*j):P)) := by
    rw [show (X^2+2*X:P)=(X+1)^2+C (-1) by rw [map_neg, map_one];ring,add_pow]
    apply sum_congr rfl;intro j _
    rw [smul_eq_C_mul,map_mul,map_pow,map_natCast,pow_mul];ring
  rw [lhs,poly,map_sum,mul_sum]
  apply sum_congr rfl;intro j hj
  rw [map_smul];change (-1:ℚ)^n*(((-1)^(n-j)*(n.choose j:ℚ))*weight n f ((X+1)^(2*j)))=_
  rw [weight_shift n j (Nat.le_of_lt_succ (mem_range.mp hj))]
  have h : (-1:ℚ)^n*((-1)^(n-j)*(-1)^j)=1 := by
    rw [←pow_add,Nat.sub_add_cancel (Nat.le_of_lt_succ (mem_range.mp hj)),←pow_add,sign_twice]
  linear_combination (norm := ring_nf) ((n.choose j:ℚ)*ec (f*PowerSeries.cos ℚ) (2*j))*h

open Polynomial in
private lemma binomial_delta (n r : ℕ) :
    ∑ j∈range (n+1),(n.choose j:ℚ)*((-1:ℚ)^(j-r)*(j.choose r:ℚ))=if n=r then 1 else 0 := by
  have h : (X^n:P)=∑ j∈range (n+1),(n.choose j:ℚ) • ((X+C (-1))^j:P) := by
    calc (X^n:P) = ((X+C (-1))+1)^n := by rw [map_neg, map_one];ring
         _ = _ := by rw [add_pow];apply sum_congr rfl;intro j _;simp [smul_eq_C_mul,mul_comm]
  have e := congrArg (fun p : P => p.coeff r) h
  simpa only [finsetSum_coeff,coeff_smul,smul_eq_mul,coeff_X_add_C_pow,coeff_X_pow,eq_comm (a:=r) (b:=n)] using e.symm

private lemma cos_unit : IsUnit (PowerSeries.cos ℚ) := by
  apply PowerSeries.isUnit_iff_constantCoeff.mpr
  rw [←PowerSeries.coeff_zero_eq_constantCoeff_apply];norm_num [PowerSeries.cos]

private lemma sec_cos : sec*PowerSeries.cos ℚ=1 := by
  apply PowerSeries.inv_mul_cancel
  rw [←PowerSeries.coeff_zero_eq_constantCoeff_apply];norm_num [PowerSeries.cos]

private lemma sec_odd (n : ℕ) (h : Odd n) : PowerSeries.coeff n sec=0 := by
  have cc : PowerSeries.rescale (-1:ℚ) (PowerSeries.cos ℚ)=PowerSeries.cos ℚ := by
    ext j;rw [PowerSeries.coeff_rescale]
    by_cases hj : Even j
    · rw [hj.neg_one_pow,one_mul]
    · simp [PowerSeries.cos,hj]
  have eq : PowerSeries.rescale (-1:ℚ) sec=sec := by
    apply cos_unit.mul_right_cancel
    calc _ = PowerSeries.rescale (-1:ℚ) (sec*PowerSeries.cos ℚ) := by rw [map_mul,cc]
         _ = _ := by rw [sec_cos,map_one]
  have e := congrArg (PowerSeries.coeff n) eq
  rw [PowerSeries.coeff_rescale,h.neg_one_pow] at e;linarith

noncomputable def oneColumn : S := PowerSeries.C (1/2:ℚ)*(PowerSeries.X*tan)
noncomputable def twoColumn : S := PowerSeries.C (1/8:ℚ)*(PowerSeries.X*tan-PowerSeries.X^2)

private lemma col1 (n : ℕ) : A024255 n=ec oneColumn (2*n) := by
  cases n with
  | zero => norm_num [A024255,ec,oneColumn,PowerSeries.coeff_C_mul]
  | succ k =>
    rw [A024255,if_neg (by omega),show 2*(k+1)=2*k+1+1 by omega,show 2*k+1+1-1=2*k+1 by omega]
    simp only [A000111,map_add,sec_odd _ (by exact ⟨k,rfl⟩),zero_add,ec,oneColumn,
      PowerSeries.coeff_C_mul,PowerSeries.coeff_succ_X_mul,Nat.factorial_succ]
    push_cast;ring

private lemma col2 (n : ℕ) : A117415 n=ec twoColumn (2*n) := rfl

open PowerSeries in
private lemma ec_oneColumn (j : ℕ) :
    ec (oneColumn*cos ℚ) (2*j)=(-1:ℚ)^(j-1)*(j.choose 1:ℚ) := by
  have h : oneColumn*cos ℚ=C (1/2:ℚ)*(X*sin ℚ) := by
    unfold oneColumn tan;rw [show C (1/2:ℚ)*(X*(sin ℚ*sec))*cos ℚ=
      C (1/2:ℚ)*(X*(sin ℚ*(sec*cos ℚ))) by ring,sec_cos,mul_one]
  rw [h];cases j with
  | zero => norm_num [ec,coeff_C_mul]
  | succ j =>
    have hodd : ¬Even (2*j+1) := by rw [Nat.even_iff];omega
    rw [show 2*(j+1)=2*j+1+1 by omega]
    change ((2*j+1+1).factorial:ℚ)*coeff (2*j+1+1) (C (1/2:ℚ)*(X*sin ℚ))=_
    rw [coeff_C_mul,coeff_succ_X_mul,Nat.factorial_succ]
    have es := ec_sin (2*j+1)
    rw [ec,if_neg hodd,show (2*j+1)/2=j by omega] at es
    rw [Nat.choose_one_right,Nat.add_sub_cancel];push_cast
    linear_combination (norm := ring_nf) (j+1:ℚ)*es

open PowerSeries in
private lemma ec_twoColumn (j : ℕ) :
    ec (twoColumn*cos ℚ) (2*j)=(-1:ℚ)^(j-2)*(j.choose 2:ℚ) := by
  have h : twoColumn*cos ℚ=C (1/8:ℚ)*(X*sin ℚ-X^2*cos ℚ) := by
    unfold twoColumn tan
    rw [show C (1/8:ℚ)*(X*(sin ℚ*sec)-X^2)*cos ℚ =
      C (1/8:ℚ)*(X*(sin ℚ*(sec*cos ℚ))-X^2*cos ℚ) by ring,sec_cos,mul_one]
  rw [h];cases j with
  | zero => norm_num [ec,coeff_C_mul,coeff_zero_eq_constantCoeff_apply]
  | succ j =>
    cases j with
    | zero => norm_num [ec,coeff_C_mul,coeff_succ_X_mul,PowerSeries.sin,PowerSeries.cos,PowerSeries.coeff_X_pow_mul']
    | succ j =>
      have od : ¬Even (2*j+3) := by rw [Nat.even_iff];omega
      have ev : Even (2*j+2) := ⟨j+1,by omega⟩
      have es := ec_sin (2*j+3)
      have cc := ec_cos (2*j+2)
      rw [ec,if_neg od,show (2*j+3)/2=j+1 by omega] at es
      rw [ec,if_pos ev,show (2*j+2)/2=j+1 by omega] at cc
      rw [show 2*(j+1+1)=2*j+3+1 by omega,ec,coeff_C_mul,map_sub,coeff_succ_X_mul,
        show 2*j+3+1=(2*j+2)+2 by omega,coeff_X_pow_mul,show j+1+1-2=j by omega]
      have choose : ((j+2).choose 2:ℚ)=((j+1:ℚ)*(j+2))/2 := by
        have e := Nat.choose_mul_factorial_mul_factorial (show 2≤j+2 by omega)
        rw [Nat.add_sub_cancel,show (2:ℕ).factorial=2 by decide,
          Nat.factorial_succ (j+1),Nat.factorial_succ j] at e
        rw [←Nat.mul_assoc] at e
        have ee : ((j+2).choose 2:ℚ)*2*((j.factorial):ℚ)=
          ((j+2:ℚ)*(j+1)*j.factorial) := by exact_mod_cast e
        have hn : (j.factorial:ℚ)≠0 := by positivity
        field_simp;exact mul_right_cancel₀ hn (by linear_combination ee)
      rw [choose,show (2*j+2+2).factorial=(2*j+4)*(2*j+3)*(2*j+2).factorial by
        rw [Nat.factorial_succ (2*j+3),Nat.factorial_succ (2*j+2)];ring]
      rw [Nat.factorial_succ (2*j+2)] at es
      push_cast at es cc ⊢
      rw [pow_succ] at es cc
      linear_combination (norm := ring_nf)
        ((2*j+4:ℚ)/8)*es-((2*j+4:ℚ)*(2*j+3)/8)*cc

private lemma forwards :
    (∀ n,forward A000364 n=1) ∧
    (∀ n,forward A024255 n=if n=1 then 1 else 0) ∧
    (∀ n,forward A117415 n=if n=2 then 1 else 0) := by
  refine ⟨?_,?_,?_⟩
  · intro n
    change forward (fun k => ec sec (2*k)) n=1
    rw [forward_transform,sec_cos,sum_eq_single 0]
    · simp [ec,PowerSeries.coeff_one]
    · intro j _ hj;simp [ec,PowerSeries.coeff_one,hj]
    · simp
  · intro n
    rw [show A024255=(fun k => ec oneColumn (2*k)) from funext col1,forward_transform]
    simp_rw [ec_oneColumn];exact binomial_delta n 1
  · intro n
    rw [show A117415=(fun k => ec twoColumn (2*k)) from funext col2,forward_transform]
    simp_rw [ec_twoColumn];exact binomial_delta n 2

private lemma diagonal (n : ℕ) : A117411 n n=1 := by simp [A117411]
private lemma last (f : ℕ → ℚ) (n : ℕ) :
    forward f n=(∑ k∈range n,A117411 n k*f k)+f n := by rw [forward,sum_range_succ,diagonal,one_mul]

def inverse (n j : ℕ) : ℚ := (if n=j then 1 else 0)-∑ k∈range n,
  if hk : k<n then A117411 n k*inverse k j else 0
termination_by n

theorem has_inverse : IsInverse inverse := by
  intro n j;change forward (fun k => inverse k j) n=_
  rw [last];conv_lhs => rhs;rw [inverse]
  have e : (∑ k∈range n,if hk : k<n then A117411 n k*inverse k j else 0)=
      ∑ k∈range n,A117411 n k*inverse k j := by
    apply sum_congr rfl;intro k hk;rw [dif_pos (mem_range.mp hk)]
  rw [e];ring

private lemma unique_forward (f g : ℕ → ℚ) (h : ∀ n,forward f n=forward g n) : f=g := by
  funext n;induction n using Nat.strong_induction_on with
  | h n ih =>
    have eq := h n;rw [last,last] at eq
    have e : (∑ k∈range n,A117411 n k*f k)=∑ k∈range n,A117411 n k*g k := by
      apply sum_congr rfl;intro k hk;rw [ih k (mem_range.mp hk)]
    rw [e] at eq;exact add_left_cancel eq

private lemma above {T : ℕ → ℕ → ℚ} (h : IsInverse T) (n : ℕ) :
    ∀ j,n<j → T n j=0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro j hj
    have eq : forward (fun k => T k j) n=0 := (h n j).trans (if_neg (by omega))
    rw [last] at eq
    have e : (∑ k∈range n,A117411 n k*T k j)=0 := by
      apply sum_eq_zero;intro k hk;have := mem_range.mp hk;rw [ih k this j (by omega),mul_zero]
    simpa only [e,zero_add] using eq

theorem row_sums {T : ℕ → ℕ → ℚ} (h : IsInverse T) (n : ℕ) :
    ∑ k∈range (n+1),T n k=A000364 n := by
  apply congrFun (unique_forward _ _ ?_) n
  intro m;rw [forwards.1]
  change (∑ i∈range (m+1),A117411 m i * ∑ k∈range (i+1),T i k)=1
  calc _ = ∑ i∈range (m+1),∑ k∈range (m+1),A117411 m i*T i k := by
          apply sum_congr rfl;intro i hi
          rw [mul_sum];have hm := mem_range.mp hi
          apply sum_subset (range_mono (by omega))
          intro k hk he;rw [above h i k (by simp only [mem_range,not_lt] at he;omega),mul_zero]
       _ = ∑ k∈range (m+1),(if m=k then (1:ℚ) else 0) := by
          rw [sum_comm];apply sum_congr rfl;intro k _;exact h m k
       _ = 1 := by simp

theorem columns {T : ℕ → ℕ → ℚ} (h : IsInverse T) :
    (∀ n,T n 1=A024255 n) ∧ (∀ n,T n 2=A117415 n) := by
  constructor
  · exact fun n => congrFun (unique_forward (fun k => T k 1) _ (fun j => (h j 1).trans (forwards.2.1 j).symm)) n
  · exact fun n => congrFun (unique_forward (fun k => T k 2) _ (fun j => (h j 2).trans (forwards.2.2 j).symm)) n

/-- Even divided powers of the column parameter. Substituting u-1 gives the
numerator of Critzer's bivariate generating function. -/
noncomputable def evenSeries (v : ℚ) : S :=
  PowerSeries.mk fun i => if Even i then v^(i/2)/(i.factorial:ℚ) else 0

private lemma even_coeff (v : ℚ) (j : ℕ) : ec (evenSeries v) (2*j)=v^j := by
  simp [ec,evenSeries,even_two_mul,show 2*j/2=j by omega];field_simp

theorem row_polynomial {T : ℕ → ℕ → ℚ} (h : IsInverse T) (v : ℚ) (n : ℕ) :
    ∑ k∈range (n+1),T n k*v^k=ec (evenSeries (v-1)*sec) (2*n) := by
  apply congrFun (unique_forward _ _ ?_) n
  intro m
  rw [forward_transform,mul_assoc,sec_cos,mul_one];simp_rw [even_coeff]
  change (∑ i∈range (m+1), A117411 m i*(∑ k∈range (i+1),T i k*v^k))=_
  calc _ = ∑ i∈range (m+1),∑ k∈range (m+1), (A117411 m i*T i k)*v^k := by
          apply sum_congr rfl;intro i hi;rw [mul_sum]
          apply Eq.trans (sum_congr rfl (fun k _ => (mul_assoc ..).symm))
          apply sum_subset (range_mono (by have := mem_range.mp hi;omega))
          intro k _ he;rw [above h i k (by simp only [mem_range,not_lt] at he;omega),mul_zero,zero_mul]
       _ = ∑ k∈range (m+1),(if m=k then (1:ℚ) else 0)*v^k := by
          rw [sum_comm];apply sum_congr rfl;intro k _
          rw [←sum_mul,h m k]
       _ = v^m := by simp
       _ = _ := by
          rw [show v^m=((v-1)+1)^m by ring,add_pow];simp [mul_comm]

/-- All binomial moments of the component-count row polynomial. -/
theorem row_expansion {T : ℕ → ℕ → ℚ} (h : IsInverse T) (v : ℚ) (n : ℕ) :
    ∑ k∈range (n+1),T n k*v^k=
      ∑ k∈range (n+1),((2*n).choose (2*k):ℚ)*A000364 (n-k)*(v-1)^k := by
  rw [row_polynomial h,ec_mul]
  let F (i : ℕ) := ((2*n).choose i:ℚ)*ec (evenSeries (v-1)) i*ec sec (2*n-i)
  have e : (∑ i∈(range (2*n+1)).filter Even,F i)=∑ i∈range (2*n+1),F i := by
    apply sum_subset (filter_subset _ _);intro i hi he
    have hn : ¬Even i := fun h => he (mem_filter.mpr ⟨hi,h⟩)
    simp [F,ec,evenSeries,hn]
  change (∑ i∈range (2*n+1),F i)=_
  rw [←e];symm
  apply sum_nbij' (fun k => 2*k) (fun i => i/2)
  · intro k hk;have := mem_range.mp hk;exact mem_filter.mpr ⟨mem_range.mpr (by omega),even_two_mul _⟩
  · intro i hi;have := mem_range.mp (mem_filter.mp hi).1;exact mem_range.mpr (by omega)
  · intro _ _;omega
  · intro i hi;have := Nat.even_iff.mp (mem_filter.mp hi).2;omega
  · intro k hk;dsimp only [F];rw [even_coeff,show 2*n-2*k=2*(n-k) by omega]
    unfold A000364 ec;ring

/-- Coefficients in the translated variable give every binomial moment.
The first moment is Critzer's second formula, A086646(n,1). -/
theorem binomial_moments {T : ℕ → ℕ → ℚ} (h : IsInverse T) (n j : ℕ) (hj : j≤n) :
    ∑ k∈range (n+1),T n k*(k.choose j:ℚ)=((2*n).choose (2*j):ℚ)*A000364 (n-j) := by
  classical
  have pol : (∑ k∈range (n+1),Polynomial.C (T n k)*(Polynomial.X+1)^k : P)=
      ∑ k∈range (n+1),Polynomial.C (((2*n).choose (2*k):ℚ)*A000364 (n-k))*Polynomial.X^k := by
    apply Polynomial.funext;intro v
    simpa [Polynomial.eval_finsetSum] using row_expansion h (v+1) n
  have e := congrArg (fun p : P => p.coeff j) pol
  simp only [Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul,Polynomial.coeff_X_add_one_pow,
    Polynomial.coeff_X_pow,mul_ite,mul_one,mul_zero] at e
  simpa [mem_range.mpr (Nat.lt_succ_of_le hj)] using e

theorem first_moment {T : ℕ → ℕ → ℚ} (h : IsInverse T) (n : ℕ) :
    ∑ k∈range (n+1),T n k*k=((2*n).choose 2:ℚ)*A000364 (n-1) := by
  cases n with
  | zero => simp
  | succ n => simpa using binomial_moments h (n+1) 1 (by omega)


end OMA.S_oeis_a117414

open OMA.S_oeis_a117414 in
theorem OMA.solution : type_of% @OMA.S_oeis_a117414.main :=
  ⟨⟨inverse,has_inverse⟩,fun _ h => ⟨row_sums h,columns h⟩⟩
