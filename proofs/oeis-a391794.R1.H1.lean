import OMAReductions.R_oeis_a391794_R1

/-! Proof of the coefficientwise parity and repeated-largest-part bound for the cubic-partition cutoff. The proof works over integer power series, derives the signed q-binomial identity to the required degree, and bounds the exception by the second difference of the cubic partition numbers. -/

namespace A391794
noncomputable section

def geom (m : ℕ) : PowerSeries ℤ := PowerSeries.mk fun n => if m ∣ n then 1 else 0

def ordPart (n : ℕ) : ℤ := PowerSeries.coeff n (∏ k ∈ Finset.range n, geom (k+1))

def FitsA (a : ℕ → ℤ) : Prop := ∀ n : ℕ, ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
  PowerSeries.coeff n (∑ k ∈ Finset.range (2*M+1),
    (-1 : PowerSeries ℤ)^k * ∏ j ∈ Finset.range k,(geom (j+2)*geom (2*j+2))) = a n

def FitsB (b : ℕ → ℤ) : Prop := ∀ n : ℕ,
  b n = PowerSeries.coeff n (∏ k ∈ Finset.range n,(geom (k+1)*geom (2*k+2)))

/-- The integer bound from a largest-part injection and a signed parity count. -/
def PairBound : Prop := ∀ a b : ℕ → ℤ, FitsA a → FitsB b → ∀ n : ℕ, 2 ≤ n →
  |2*a n-(b n-b (n-1))| ≤ 2*|b n-2*b (n-1)+b (n-2)| + 16*(ordPart n+1)

end
end A391794

namespace A391794
open PowerSeries Finset
noncomputable section

abbrev Series := PowerSeries ℤ
def P (k : ℕ) : Series := ∏ j ∈ range k, geom (j+1)
def Sp (k : ℕ) : Series := ∏ j ∈ range k, geom (2*j+2)
def Ord (k : ℕ) : Series := ∏ j ∈ range k, geom (j+2)

@[simp] theorem P_zero : P 0 = 1 := by simp [P]
@[simp] theorem Sp_zero : Sp 0 = 1 := by simp [Sp]
@[simp] theorem Ord_zero : Ord 0 = 1 := by simp [Ord]
theorem P_succ (k : ℕ) : P (k+1) = P k * geom (k+1) := prod_range_succ _ _
theorem Sp_succ (k : ℕ) : Sp (k+1) = Sp k * geom (2*k+2) := prod_range_succ _ _
theorem Ord_succ (k : ℕ) : Ord (k+1) = Ord k * geom (k+2) := prod_range_succ _ _
theorem geom_inv {m : ℕ} (hm : 0 < m) : (1-X^m)*geom m = 1 := by
  ext n
  rw [sub_mul,one_mul,map_sub,coeff_X_pow_mul',coeff_one]
  simp only [geom,coeff_mk]
  by_cases h : m ≤ n
  · have : n≠0 := by omega
    have eq : m ∣ n-m ↔ m ∣ n := ⟨fun hd => Nat.sub_add_cancel h ▸ Nat.dvd_add hd (dvd_refl m), fun hd=>Nat.dvd_sub hd (dvd_refl m)⟩
    simp only [if_pos h,if_neg this,eq,sub_self]
  · by_cases hn : n=0
    · simp [hn,hm.ne']
    · have nd : ¬ m ∣ n := fun hd => h (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd)
      simp [h,nd,hn]

theorem Ord_eq (k : ℕ) : Ord k = (1-X)*P (k+1) := by
  induction k with
  | zero => simpa [P_succ] using (geom_inv (m:=1) (by decide)).symm
  | succ k ih => rw [Ord_succ,P_succ (k+1),ih,mul_assoc]

theorem P_double (k : ℕ) : P (2*k) = (∏ j ∈ range k, geom (2*j+1)) * Sp k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1)=(2*k+1)+1 by omega,P_succ,P_succ,ih,prod_range_succ,Sp_succ]
    ring

def cutIdeal (N : ℕ) : Ideal Series := Ideal.span {X^(N+1)}
abbrev Cut (N : ℕ) := Series ⧸ cutIdeal N
def proj (N : ℕ) : Series →+* Cut N := Ideal.Quotient.mk _
theorem coeff_of_proj {N n : ℕ} (hn : n ≤ N) {f g : Series} (h : proj N f = proj N g) :
    coeff n f = coeff n g := by
  have hd := (Ideal.Quotient.eq.mp h)
  have hv := X_pow_dvd_iff.mp (Ideal.mem_span_singleton.mp hd) n (by omega : n<N+1)
  simpa [map_sub,sub_eq_zero] using hv

theorem high_zero (N m : ℕ) (hm : N < m) : (proj N X)^m = 0 := by
  rw [←map_pow]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply Ideal.mem_span_singleton.mpr
  exact pow_dvd_pow _ hm

theorem high_geom (N m : ℕ) (hm : N < m) : proj N (geom m) = 1 := by
  have h := congrArg (proj N) (geom_inv (by omega : 0 < m))
  simpa [map_mul,map_sub,map_pow,high_zero N m hm] using h

theorem P_stable (N k : ℕ) (h : N ≤ k) : proj N (P k) = proj N (P N) := by
  induction k,h using Nat.le_induction with
  | base => rfl
  | succ k h ih => rw [P_succ,map_mul,ih,high_geom N _ (by omega),mul_one]

theorem Sp_stable (N k : ℕ) (h : N ≤ k) : proj N (Sp k) = proj N (Sp N) := by
  induction k,h using Nat.le_induction with
  | base => rfl
  | succ k h ih => rw [Sp_succ,map_mul,ih,high_geom N _ (by omega),mul_one]

def Maj (f g : Series) : Prop := ∀ n, |coeff n f| ≤ coeff n g
namespace Maj
theorem self_of_nonneg {f : Series} (h : ∀ n, 0 ≤ coeff n f) : Maj f f :=
  fun n=>by simp [abs_of_nonneg (h n)]
theorem nonneg {f g : Series} (H : Maj f g) (n : ℕ) : 0 ≤ coeff n g := (abs_nonneg _).trans (H n)
theorem trans {f g h : Series} (F : Maj f g) (G : Maj g h) : Maj f h :=
  fun n=>(F n).trans ((le_abs_self _).trans (G n))
theorem add {f g f' g' : Series} (F : Maj f g) (G : Maj f' g') : Maj (f+f') (g+g') := by
  intro n;rw [map_add,map_add];exact (abs_add_le ..).trans (add_le_add (F _) (G _))
theorem sub {f g f' g' : Series} (F : Maj f g) (G : Maj f' g') : Maj (f-f') (g+g') := by
  intro n;rw [map_sub,map_add];exact (abs_sub ..).trans (add_le_add (F _) (G _))
theorem mul {f g f' g' : Series} (F : Maj f g) (G : Maj f' g') : Maj (f*f') (g*g') := by
  intro n;rw [coeff_mul,coeff_mul]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply Finset.sum_le_sum
  intro t _
  rw [abs_mul]
  exact mul_le_mul (F t.1) (G t.2) (abs_nonneg _) (F.nonneg _)
theorem one : Maj 1 1 := self_of_nonneg (by intro n;simp [coeff_one];split <;> decide)
theorem prod {ι : Type*} (s : Finset ι) {f g : ι→Series} (h : ∀ i ∈ s, Maj (f i) (g i)) :
    Maj (∏ i ∈ s,f i) (∏ i ∈ s,g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi]
    exact (h i (by simp)).mul (ih (fun j hj=>h j (by simp [hj])))
end Maj

theorem geom_pos (m : ℕ) : Maj (geom m) (geom m) := by
  apply Maj.self_of_nonneg;intro n;simp [geom];split <;> decide
theorem P_pos (k : ℕ) : Maj (P k) (P k) := Maj.prod _ (fun i _=>geom_pos _)
theorem Sp_pos (k : ℕ) : Maj (Sp k) (Sp k) := Maj.prod _ (fun i _=>geom_pos _)
theorem Ord_pos (k : ℕ) : Maj (Ord k) (Ord k) := Maj.prod _ (fun i _=>geom_pos _)
theorem ordPart_mono : Monotone ordPart := by
  apply monotone_nat_of_le_succ
  intro n
  have h := (Ord_pos n).nonneg (n+1)
  rw [Ord_eq,sub_mul,one_mul,map_sub] at h
  have x : coeff (n+1) (X * P (n+1)) = coeff n (P (n+1)) := by
    simpa using coeff_X_pow_mul (P (n+1)) 1 n
  rw [x,coeff_of_proj (N:=n) le_rfl (P_stable n (n+1) (by omega))] at h
  exact sub_nonneg.mp h
end
end A391794


open Finset
namespace A391794.SignedAlgebra
variable {R : Type*} [CommRing R]

def hsum (x : R) (p : ℕ → R) (m j : ℕ) : R :=
  ∑ i ∈ range (m+1), (-1:R)^i * x^(j*i) * p i

theorem hstep (x : R) (p : ℕ → R) (hp : ∀ i, (1-x^(i+1))*p (i+1)=p i)
    (m j : ℕ) :
    (1+x^j)*hsum x p m j =
      hsum x p m (j+1) + (-1:R)^m*x^(j*(m+1))*p m := by
  induction m with
  | zero => simp [hsum]; ring
  | succ m ih =>
    have add (s : ℕ) : hsum x p (m+1) s = hsum x p m s +
        (-1:R)^(m+1)*x^(s*(m+1))*p (m+1) := sum_range_succ _ _
    rw [add,add,mul_add,ih]
    rw [show (j+1)*(m+1)=j*(m+1)+(m+1) by ring, pow_add x]
    rw [show j*(m+1+1)=j*(m+1)+j by ring, pow_add x (j*(m+1)) j]
    rw [pow_succ (-1:R) m,←hp m]
    ring

theorem htel (x : R) (p : ℕ → R) (hp : ∀ i, (1-x^(i+1))*p (i+1)=p i)
    (N : ℕ) (nil : ∀ m, N < m → x^m=0) (t : ℕ) :
    (∏ j ∈ range t, (1+x^(j+1)))*hsum x p N 1 = hsum x p N (t+1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [prod_range_succ,mul_right_comm,ih,mul_comm]
    have a:=hstep x p hp N (t+1)
    simpa [nil ((t+1)*(N+1)) (by nlinarith only [Nat.zero_le (t*N),Nat.zero_le t])] using a

theorem hlast (x : R) (p : ℕ → R) (h0 : p 0=1) (N : ℕ)
    (nil : ∀ m, N < m → x^m=0) : hsum x p N (N+1)=1 := by
  unfold hsum
  rw [sum_eq_single 0]
  · simp [h0]
  · intro b hb hn
    obtain ⟨t,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hn
    rw [nil ((N+1)*(t+1)) (by nlinarith only [Nat.zero_le (N*t),Nat.zero_le t])]
    simp
  · simp

theorem prod_split (f : ℕ → R) (N : ℕ) :
    (∏ j ∈ range (2*N), f (j+1)) =
      (∏ j ∈ range N, f (2*j+1)) * (∏ j ∈ range N, f (2*j+2)) := by
  induction N with
  | zero => simp
  | succ m ih =>
    rw [show 2*(m+1)=2*m+1+1 by omega,prod_range_succ,prod_range_succ,ih,prod_range_succ,prod_range_succ]
    ring

theorem inverse_odd (x : R) (p : ℕ → R) (hp : ∀ i, (1-x^(i+1))*p (i+1)=p i)
    (h0 : p 0=1) (N : ℕ) (nil : ∀ m, N < m → x^m=0) :
    hsum x p N 1 = ∏ j ∈ range N, (1-x^(2*j+1)) := by
  let A := ∏ j ∈ range N, (1+x^(j+1))
  let D := ∏ j ∈ range N, (1-x^(j+1))
  let V := ∏ j ∈ range N, (1-x^(2*j+2))
  let O := ∏ j ∈ range N, (1-x^(2*j+1))
  have hH : A*hsum x p N 1=1 := (htel x p hp N nil N).trans (hlast x p h0 N nil)
  have cancel (K : ℕ) : (∏ j ∈ range K, (1-x^(j+1))) * p K = 1 := by
    induction K with
    | zero => simp [h0]
    | succ k ih => rw [prod_range_succ,mul_assoc,hp];exact ih
  have hD : D * p N = 1 := cancel N
  have hV : A*D=V := by
    dsimp [A,D,V]
    rw [←prod_mul_distrib]
    apply prod_congr rfl
    intro j hj
    rw [show 2*j+2=(j+1)+(j+1) by omega,pow_add]
    ring
  have hOD : O*V=D := by
    change (∏ j ∈ range N, (1-x^(2*j+1))) * (∏ j ∈ range N, (1-x^(2*j+2))) = D
    rw [←prod_split (fun j=>1-x^j) N,show 2*N=N+N by omega,prod_range_add]
    have tail : (∏ i ∈ range N, (1-x^(N+i+1)))=1 := by
      apply prod_eq_one
      intro i hi
      rw [nil _ (by omega),sub_zero]
    rw [tail,mul_one]
  have hA : O*A=1 := by
    calc O*A = (O*A)*(D*p N) := by rw [hD,mul_one]
         _ = (O*(A*D))*p N := by ring
         _ = 1 := by rw [hV,hOD,hD]
  calc hsum x p N 1 = (O*A)*hsum x p N 1 := by rw [hA,one_mul]
       _ = O := by rw [mul_assoc,hH,mul_one]

end A391794.SignedAlgebra

namespace A391794
open Finset PowerSeries
noncomputable section

def signedSum (N : ℕ) : Series :=
  ∑ m ∈ range (N+1), (-1:Series)^m * X^m * P m

def oddProduct (N : ℕ) : Series := ∏ j ∈ range N, (1-X^(2*j+1))

theorem signed_identity (N : ℕ) : proj N (signedSum N) = proj N (oddProduct N) := by
  have step (i : ℕ) : (1-(proj N X)^(i+1)) * proj N (P (i+1)) = proj N (P i) := by
    have h : (1-(X:Series)^(i+1))*P (i+1) = P i := by
      rw [P_succ,mul_left_comm,geom_inv (Nat.succ_pos i),mul_one]
    simpa only [map_mul,map_sub,map_one,map_pow] using congrArg (proj N) h
  have a := SignedAlgebra.inverse_odd (proj N X) (fun i=>proj N (P i)) step
    (by simp) N (high_zero N)
  simpa [signedSum,oddProduct,SignedAlgebra.hsum] using a

theorem odd_factor_majorant {m : ℕ} (hm : 0 < m) : Maj (1-X^m) (geom m) := by
  intro n
  rw [map_sub,coeff_one,coeff_X_pow]
  simp only [geom,coeff_mk]
  by_cases h : n=0
  · subst n; simp [hm.ne,hm.ne']
  · by_cases e : n=m
    · subst n; simp [hm.ne,hm.ne']
    · simp [h,e]
      split <;> decide

theorem signed_majorant (N : ℕ) : Maj (oddProduct N*Sp N) (P (2*N)) := by
  rw [P_double]
  exact (Maj.prod (range N) (fun j _=>odd_factor_majorant (m:=2*j+1) (by omega))).mul (Sp_pos N)

theorem signed_mass (N n : ℕ) (hn : n≤N) :
    |coeff n (Sp N * signedSum N)| ≤ ordPart n := by
  have h := signed_identity N
  have c : coeff n (Sp N * signedSum N)=coeff n (oddProduct N*Sp N) := by
    apply coeff_of_proj hn
    rw [map_mul,map_mul,h,mul_comm]
  rw [c]
  have B:=signed_majorant N n
  have V:=coeff_of_proj (N:=n) le_rfl (P_stable n (2*N) (by omega))
  rwa [V] at B

theorem signed_bound (N n : ℕ) (hn : n≤N) :
    |coeff n (Sp N * (1-X:Series) * (∑ m ∈ range (N+1),(-1:Series)^m*X^m*P m))| ≤ 2*ordPart n := by
  change |coeff n (Sp N * (1-X) * signedSum N)| ≤ _
  set F := Sp N * signedSum N
  have eq : Sp N * (1-X) * signedSum N = F-X^1*F := by dsimp [F];ring
  rw [eq,map_sub,coeff_X_pow_mul']
  have A := signed_mass N n hn
  change |coeff n F| ≤ ordPart n at A
  by_cases pos : 1≤n
  · rw [if_pos pos]
    have B:=signed_mass N (n-1) (by omega)
    change |coeff (n-1) F| ≤ ordPart (n-1) at B
    have C:=ordPart_mono (Nat.sub_le n 1)
    have T:=abs_sub (coeff n F) (coeff (n-1) F)
    omega
  · rw [if_neg pos,sub_zero]
    have B := abs_nonneg (coeff n F)
    omega

end
end A391794

namespace A391794
open PowerSeries Finset
noncomputable section

theorem Xpos (k : ℕ) : Maj (X^k) (X^k) := by
  apply Maj.self_of_nonneg;intro n;rw [coeff_X_pow];split <;> decide

theorem Maj.sign {f g : Series} (h : Maj f g) (k : ℕ) : Maj ((-1:Series)^k*f) g := by
  rcases Nat.even_or_odd k with e|o
  · simpa only [e.neg_one_pow,one_mul] using h
  · intro n;simpa only [o.neg_one_pow,neg_one_mul,map_neg,abs_neg] using h n

theorem Maj.add_right_pos {f g r : Series} (h : Maj f g) (hr : Maj r r) : Maj f (g+r) := by
  intro n;rw [map_add];linarith [h n,hr.nonneg n]

theorem geom_inc {m : ℕ} (hm : 0 < m) : geom m = 1+X^m*geom m := by
  linear_combination geom_inv hm

theorem Ord_inc (k : ℕ) : Ord (k+1) = Ord k + X^(k+2)*Ord (k+1) := by
  rw [Ord_succ]
  linear_combination (Ord k) * geom_inv (by omega : 0<k+2)
theorem Sp_inc (k : ℕ) : Sp (k+1) = Sp k + X^(2*k+2)*Sp (k+1) := by
  rw [Sp_succ]
  linear_combination (Sp k) * geom_inv (by omega : 0<2*k+2)

theorem Sp_le (k K : ℕ) (h : k ≤ K) : Maj (Sp k) (Sp K) := by
  induction K,h using Nat.le_induction with
  | base => exact Sp_pos _
  | succ l h ih =>
    rw [Sp_inc]
    exact ih.add_right_pos ((Xpos _).mul (Sp_pos _))

def alt (f : ℕ → Series) : ℕ → Series
  | 0 => f 0
  | k+1 => alt f k + (-1:Series)^(k+1)*(f (k+1)-f k)
theorem alt_twice (f : ℕ → Series) (k : ℕ) :
    alt f k = 2 * (∑ j ∈ range (k+1), (-1:Series)^j * f j) - (-1:Series)^k*f k := by
  induction k with
  | zero => simp [alt];ring
  | succ k ih => rw [alt,ih,sum_range_succ _ (k+1),pow_succ];ring

theorem alt_ord_le (k : ℕ) : Maj (alt Ord k) (Ord k) := by
  induction k with
  | zero => exact Ord_pos 0
  | succ k ih =>
    have d : Ord (k+1)-Ord k=X^(k+2)*Ord (k+1) := by linear_combination Ord_inc k
    rw [alt,d]
    conv_rhs => rw [Ord_inc]
    exact ih.add (((Xpos _).mul (Ord_pos _)).sign _)

def U (k : ℕ) : Series := Ord k * Sp k
def exceptions (k : ℕ) : Series := ∑ j ∈ range k, X^(2*j+2)*Ord j
def err (k : ℕ) : Series := alt U k - alt Ord k * Sp k

theorem err_next (k : ℕ) :
    err (k+1)=err k+((-1:Series)^(k+1)*Ord k-alt Ord k)*(X^(2*k+2)*Sp (k+1)) := by
  unfold err
  rw [alt,alt]
  unfold U
  linear_combination ((-1:Series)^(k+1)*Ord k-alt Ord k) * Sp_inc k

theorem err_major (K k : ℕ) (hk : k ≤ K) :
    Maj (err k) (exceptions k * Sp K + exceptions k * Sp K) := by
  induction k with
  | zero =>
    have z : err 0=0 := by simp [err,alt,U]
    rw [z];simp only [exceptions,range_zero,sum_empty,zero_mul,add_zero]
    exact Maj.self_of_nonneg (by simp)
  | succ k ih =>
    have d := (((Ord_pos k).sign (k+1)).sub (alt_ord_le k)).mul ((Xpos (2*k+2)).mul (Sp_le _ K hk))
    have h := (ih (by omega)).add d
    rw [err_next]
    convert h using 1
    rw [exceptions,sum_range_succ]
    dsimp [exceptions]
    ring

theorem P_back (k : ℕ) : (1-X^(k+1))*P (k+1)=P k := by
  rw [P_succ,mul_left_comm,geom_inv (by omega : 0<k+1),mul_one]
theorem exceptions_closed (k : ℕ) :
    exceptions k=(1-X)^2*P k-(1-X)+(1-X)*X^(k+1)*P k := by
  induction k with
  | zero => simp [exceptions];ring
  | succ k ih =>
    rw [exceptions,sum_range_succ]
    change exceptions k+_ = _
    rw [ih,←P_back k,Ord_eq]
    rw [show 2*k+2=(k+1)+(k+1) by omega,pow_add,pow_succ X (k+1)]
    ring

theorem alt_ord_closed (k : ℕ) :
    alt Ord k=2*(1-X) - (1-X)*(∑ m ∈ range (k+2),(-1:Series)^m*X^m*P m) := by
  induction k with
  | zero =>
    simp [alt,sum_range_succ,P_succ]
    linear_combination -X * geom_inv (m:=1) (by decide)
  | succ k ih =>
    rw [alt,ih,sum_range_succ _ (k+2)]
    have d : Ord (k+1)-Ord k=X^(k+2)*Ord (k+1) := by linear_combination Ord_inc k
    rw [d,Ord_eq,pow_succ (-1:Series) (k+1)]
    ring
end
end A391794

namespace A391794
open PowerSeries Finset
noncomputable section

theorem sp_mass (k n : ℕ) (hn : n≤k) : coeff n (Sp k) ≤ ordPart n := by
  have one_geom (m : ℕ) : Maj 1 (geom m) := by
    intro t;rw [coeff_one];by_cases h : t=0
    · simp [h,geom]
    · simpa [h] using (geom_pos m).nonneg t
  have E : Maj 1 (∏ i ∈ range k,geom (2*i+1)) := by
    simpa using Maj.prod (f:=fun _ : ℕ => (1:Series)) (range k) (fun i _=>one_geom (2*i+1))
  have H := (E.mul (Sp_pos k)) n
  rw [one_mul,←P_double] at H
  have eq := coeff_of_proj (N:=n) le_rfl (P_stable n (2*k) (by omega))
  exact (le_abs_self _).trans (H.trans_eq eq)

theorem sp_difference (k n : ℕ) (hn : n≤k) :
    |coeff n ((1-X)*Sp k)| ≤ 2*ordPart n := by
  rw [show (1-X)*Sp k=Sp k-X^1*Sp k by ring,map_sub,coeff_X_pow_mul']
  have A:=sp_mass k n hn
  have p := (Sp_pos k).nonneg n
  by_cases h : 1≤n
  · have B:=sp_mass k (n-1) (by omega)
    have q:=(Sp_pos k).nonneg (n-1)
    have C:=ordPart_mono (Nat.sub_le n 1)
    rw [if_pos h,abs_le];omega
  · rw [if_neg h,sub_zero,abs_of_nonneg p];omega

theorem b_mass {b : ℕ→ℤ} (h : FitsB b) (k n : ℕ) (hn : n≤k) :
    coeff n (P k * Sp k) = b n := by
  have e : proj n (P k * Sp k) = proj n (P n * Sp n) := by
    rw [map_mul,map_mul,P_stable n k hn,Sp_stable n k hn]
  rw [coeff_of_proj le_rfl e,h]
  simp [P,Sp,prod_mul_distrib]

theorem b_diff {b : ℕ→ℤ} (h : FitsB b) (k n : ℕ) (hn : 1≤n) (hk : n≤k) :
    coeff n ((1-X)*(P k*Sp k))=b n-b (n-1) := by
  rw [show (1-X)*(P k*Sp k)=P k*Sp k-X^1*(P k*Sp k) by ring,map_sub,coeff_X_pow_mul',if_pos hn,
    b_mass h k n hk,b_mass h k (n-1) (by omega)]

theorem b_second {b : ℕ→ℤ} (h : FitsB b) (k n : ℕ) (hn : 2≤n) (hk : n≤k) :
    coeff n ((1-X)^2*(P k*Sp k)) = b n-2*b (n-1)+b (n-2) := by
  let f := P k * Sp k
  have e : (1-X)^2*f=f-(X^1*f+X^1*f)+X^2*f := by ring
  change coeff n ((1-X)^2*f)=_
  rw [e,map_add,map_sub,map_add,coeff_X_pow_mul',coeff_X_pow_mul',if_pos (by omega : 1≤n),if_pos hn]
  dsimp [f]
  rw [b_mass h k n hk,b_mass h k (n-1) (by omega),b_mass h k (n-2) (by omega)]
  ring

theorem u_diff {b : ℕ→ℤ} (h : FitsB b) (k n : ℕ) (hn : 1≤n) (hk : n≤k) :
    coeff n (U k) = b n-b (n-1) := by
  have e : proj n (U k) = proj n ((1-X)*(P k*Sp k)) := by
    simp only [U,Ord_eq,map_mul]
    rw [P_stable n (k+1) (by omega),P_stable n k hk,mul_assoc]
  rw [coeff_of_proj le_rfl e,b_diff h k n hn hk]

theorem exceptions_coeff {b : ℕ→ℤ} (h : FitsB b) (k n : ℕ) (hn : 2≤n) (hk : n≤k) :
    coeff n (exceptions k*Sp k)=b n-2*b (n-1)+b (n-2)-coeff n ((1-X)*Sp k) := by
  have e : proj n (exceptions k*Sp k)=proj n ((1-X)^2*(P k*Sp k)-(1-X)*Sp k) := by
    rw [exceptions_closed]
    simp only [map_mul,map_sub,map_add,map_pow,map_one,high_zero n (k+1) (by omega)]
    ring
  rw [coeff_of_proj le_rfl e,map_sub,b_second h k n hn hk]

theorem ideal_signed_bound (k n : ℕ) (hk : n≤k) :
    |coeff n (alt Ord k*Sp k)| ≤ 6*ordPart n := by
  let F := Sp k*(1-X)*signedSum k
  have E : proj n (alt Ord k*Sp k) = proj n ((1-X)*Sp k+((1-X)*Sp k)-F) := by
    rw [alt_ord_closed,sum_range_succ _ (k+1)]
    dsimp [F,signedSum]
    simp only [map_mul,map_pow,map_sub,map_add,high_zero n (k+1) (by omega),mul_zero,zero_mul,add_zero,map_ofNat]
    ring
  have q := signed_bound k n hk
  change |coeff n F| ≤ _ at q
  have s := sp_difference k n hk
  rw [coeff_of_proj le_rfl E,map_sub,map_add,abs_le]
  rw [abs_le] at q s
  omega

theorem pair_bound : PairBound := by
  intro a b ha hb n hn
  obtain ⟨M₀,hM⟩ := ha n
  let M := max M₀ n
  let K := 2*M
  have nk : n≤K := by dsimp [K,M];omega
  have v := hM M (le_max_left _ _)
  have st : coeff n (∑ j ∈ range (K+1), (-1:Series)^j*U j)=a n := by
    simpa only [K,U,Ord,Sp,prod_mul_distrib] using v
  have sg : (-1:Series)^K=1 := by dsimp [K];rw [pow_mul];norm_num
  have t : coeff n (alt U K)=2*a n-(b n-b (n-1)) := by
    rw [alt_twice,sg,one_mul,map_sub,two_mul,map_add,st,u_diff hb K n (by omega) nk];ring
  have e := (err_major K K le_rfl) n
  rw [err,map_sub,map_add,exceptions_coeff hb K n hn nk] at e
  have d := sp_difference K n nk
  have s := ideal_signed_bound K n nk
  rw [t,abs_le] at e
  rw [abs_le] at d s ⊢
  have g := le_abs_self (b n-2*b (n-1)+b (n-2))
  have j := abs_nonneg (coeff n (alt Ord K*Sp K))
  have h0 := (P_pos n).nonneg n
  change 0 ≤ ordPart n at h0
  omega
end
end A391794

theorem OMA.solution : OMA.R_oeis_a391794_R1.H1 := A391794.pair_bound
