import OMAStatements.S_mo_435254
import Mathlib

namespace Conjectures.StirlingMinors
open Finset Matrix Function Equiv Classical
noncomputable section

abbrev Selection (l m : ℕ) := {s : Finset (Fin l) // s.card=m}

def index {l m : ℕ} (s : Selection l m) : Fin m ↪o Fin l := s.val.orderEmbOfFin s.property

def enumerate {l m : ℕ} (q : Selection l m × Perm (Fin m)) :
    {f : Fin m → Fin l // Injective f} :=
  ⟨fun i => index q.1 (q.2 i),(index q.1).injective.comp q.2.injective⟩

theorem enum_image {l m : ℕ} (s : Selection l m) (p : Perm (Fin m)) :
    univ.image ((enumerate (s,p)).val)=s.val := by
  change univ.image ((index s) ∘ p)=s.val
  rw [← image_image]
  have ep : univ.image p=univ := by ext i;simp [p.surjective.exists]
  rw [ep];exact image_orderEmbOfFin_univ _ _

theorem enumeration {l m : ℕ} : Bijective (@enumerate l m) := by
  constructor
  · rintro ⟨s,p⟩ ⟨t,q⟩ eq
    have same := congrArg (fun a : {f : Fin m → Fin l // Injective f} => univ.image a.val) eq
    rw [enum_image,enum_image] at same
    have st : s=t := Subtype.ext same
    subst t
    congr 1
    apply Equiv.ext
    intro i
    exact (index s).injective (congrFun (congrArg Subtype.val eq) i)
  · rintro ⟨f,h⟩
    let s : Selection l m := ⟨univ.image f,by rw [card_image_of_injective _ h,card_univ,Fintype.card_fin]⟩
    let lift (i : Fin m) : s.val := ⟨f i,mem_image_of_mem _ (mem_univ _)⟩
    have bij : Bijective lift := by
      constructor
      · intro i j eq;exact h (congrArg Subtype.val eq)
      · rintro ⟨y,hy⟩
        obtain ⟨x,_,rfl⟩:=mem_image.mp hy
        exact ⟨x,rfl⟩
    let p : Perm (Fin m) := (Equiv.ofBijective lift bij).trans (s.val.orderIsoOfFin s.property).symm.toEquiv
    refine ⟨(s,p),Subtype.ext (funext (fun i => ?_))⟩
    exact congrArg Subtype.val ((s.val.orderIsoOfFin s.property).apply_symm_apply (lift i))

theorem det_expand {m l : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin m) (Fin l) R) (B : Matrix (Fin l) (Fin m) R) :
    (A*B).det=∑ f : Fin m → Fin l,(A.submatrix id f).det*(∏ i,B (f i) i) := by
  simp only [det_apply',mul_apply,prod_univ_sum,mul_sum,Fintype.piFinset_univ]
  rw [sum_comm]
  apply sum_congr rfl
  intro f _
  rw [sum_mul]
  apply sum_congr rfl
  intro p _
  rw [prod_mul_distrib]
  simp only [submatrix_apply,id_eq];ring

theorem cauchy_binet {m l : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin m) (Fin l) R) (B : Matrix (Fin l) (Fin m) R) :
    (A*B).det=∑ s : Selection l m,(A.submatrix id (index s)).det*(B.submatrix (index s) id).det := by
  let w (f : Fin m → Fin l) := (A.submatrix id f).det*(∏ i,B (f i) i)
  have vanish (f : Fin m → Fin l) (h : ¬Injective f) : w f=0 := by
    simp only [Injective] at h
    push_neg at h
    obtain ⟨i,j,hij,ne⟩:=h
    have de : (A.submatrix id f).det=0 := det_zero_of_column_eq ne (fun _ => by simp [hij])
    simp [w,de]
  rw [det_expand]
  change (∑ f,w f)=_
  calc
    _ = ∑ f ∈ univ.filter Injective,w f := (sum_subset (filter_subset _ _) (fun f _ h => vanish f (by simpa using h))).symm
    _ = ∑ f : {f : Fin m → Fin l // Injective f}, w f := by rw [← Finset.sum_subtype_eq_sum_filter];simp
    _ = ∑ q : Selection l m × Perm (Fin m), w (enumerate q).val :=
      (Fintype.sum_equiv (Equiv.ofBijective enumerate enumeration) _ _ (fun _ => rfl)).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro s _
      rw [det_apply' (B.submatrix _ _),mul_sum]
      apply sum_congr rfl
      intro p _
      have de := det_permute' p (A.submatrix id (index s))
      change (A.submatrix id (fun i => index s (p i))).det * _ = _
      change (A.submatrix id (fun i => index s (p i))).det = _ at de
      rw [de]
      simp only [enumerate,submatrix_apply,id_eq]
      ring

end
end Conjectures.StirlingMinors


namespace Conjectures.SelfSchur
export OMA.S_mo_435254 (Slot Diagram color ones transpose lower available factEntry boxes Filling finiteFilling complete hEntry positions schur kernel)
end Conjectures.SelfSchur

/-! Reflection of the beta set encodes transposition in a square. -/
namespace Conjectures.SelfSchur
open Finset
open Conjectures.StirlingMinors
noncomputable section






def low {n : ℕ} (i : Fin n) : Slot n := Fin.castAdd n i
def high {n : ℕ} (i : Fin n) : Slot n := Fin.natAdd n i.rev

lemma color_low {n : ℕ} (i : Fin n) : color (low i) = i := by simp [color,low]
lemma color_high {n : ℕ} (i : Fin n) : color (high i) = i := by unfold color high; rw [Fin.addCases_right,Fin.rev_rev]

def mask {n : ℕ} (s : Diagram n) : Fin n →₀ ℕ :=
  ∑ r ∈ s.val, Finsupp.single (color r) 1



def selfConjugate {n : ℕ} (s : Diagram n) : Prop :=
  ∀ i : Fin n, low i ∈ s.val ↔ high i ∉ s.val

noncomputable instance {n : ℕ} (s : Diagram n) : Decidable (selfConjugate s) := Classical.propDecidable _

lemma mask_apply {n : ℕ} (s : Diagram n) (i : Fin n) :
    mask s i = (if low i ∈ s.val then 1 else 0) + (if high i ∈ s.val then 1 else 0) := by
  classical
  have split (f : Slot n → ℕ) :
      (∑ r ∈ s.val, f r) = ∑ r : Slot n, if r ∈ s.val then f r else 0 := by
    rw [← Finset.sum_filter]
    simp
  rw [mask,Finsupp.finsetSum_apply,split,Fin.sum_univ_add]
  simp_rw [show ∀ a : Fin n, color (Fin.castAdd n a) = a from color_low]
  have hc (a : Fin n) : color (Fin.natAdd n a) = a.rev := by unfold color; rw [Fin.addCases_right]
  simp_rw [hc]
  rw [← Equiv.sum_comp (Fin.revPerm (n:=n)) (fun a : Fin n =>
      if Fin.natAdd n a ∈ s.val then (Finsupp.single a.rev 1 : Fin n →₀ ℕ) i else 0)]
  simp only [Fin.revPerm_apply,Fin.rev_rev]
  congr 1
  · rw [Finset.sum_eq_single i]
    · by_cases hh : Fin.castAdd n i ∈ s.val <;> simp [low,hh]
    · intro a _ ha
      simp [ha]
    · simp
  · rw [Finset.sum_eq_single i]
    · by_cases hh : high i ∈ s.val <;> simp_all [high]
    · intro a _ ha
      simp [ha]
    · simp

lemma ones_apply (n : ℕ) (i : Fin n) : ones n i = 1 := by simp [ones,Finsupp.finsetSum_apply,Finsupp.single_apply]

lemma mask_iff {n : ℕ} (s : Diagram n) : mask s = ones n ↔ selfConjugate s := by
  classical
  constructor
  · intro h i
    have hh := congrArg (fun v : Fin n →₀ ℕ => v i) h
    simp only [mask_apply,ones_apply] at hh
    by_cases a : low i ∈ s.val <;> by_cases b : high i ∈ s.val <;> simp_all
  · intro h
    ext i
    have hi := h i
    rw [mask_apply,ones_apply]
    by_cases a : low i ∈ s.val <;> by_cases b : high i ∈ s.val <;> simp_all

end
end Conjectures.SelfSchur

/-! In a square, transposing a diagram reverses its boundary and exchanges its steps. -/
namespace Conjectures.SelfSchur
open Finset Conjectures.StirlingMinors
noncomputable section



lemma mem_transpose {n : ℕ} (s : Diagram n) (r : Slot n) :
    r ∈ (transpose s).val ↔ r.rev ∉ s.val := by
  simp [transpose,Finset.mem_map_equiv,Fin.revPerm_symm]

def boundaryCell {n : ℕ} (s : Diagram n) (r c : Slot n) : Prop :=
  r ∈ s.val ∧ c ∉ s.val ∧ c < r

theorem transpose_cells {n : ℕ} (s : Diagram n) (r c : Slot n) :
    boundaryCell (transpose s) c.rev r.rev ↔ boundaryCell s r c := by
  simp [boundaryCell,mem_transpose,Fin.rev_lt_rev,and_left_comm]

lemma rev_low {n : ℕ} (i : Fin n) : (low i).rev = high i := by
  apply Fin.ext
  simp [low,high,Fin.val_rev]
  omega

lemma rev_high {n : ℕ} (i : Fin n) : (high i).rev = low i := by rw [← rev_low,Fin.rev_rev]

theorem fixed_iff {n : ℕ} (s : Diagram n) : transpose s = s ↔ selfConjugate s := by
  constructor
  · intro h i
    have hh := mem_transpose s (low i)
    rwa [h,rev_low] at hh
  · intro h
    apply Subtype.ext
    ext r
    rw [mem_transpose]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) r
    · change (low i).rev ∉ s.val ↔ low i ∈ s.val
      rw [rev_low]
      exact (h i).symm
    · have hv : Fin.natAdd n i = high i.rev := by simp [high]
      rw [hv,rev_high]
      exact not_iff_comm.mp (h i.rev).symm

end
end Conjectures.SelfSchur

/-! The reciprocal-factorial minor counts standard tableaux by removal of an outside corner. -/
namespace Conjectures.SelfSchur
open Finset Matrix
noncomputable section



def factMatrix {n : ℕ} (e : Fin n → ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun j i => factEntry (e i) j.val

def aitken {n : ℕ} (e : Fin n → ℕ) := (factMatrix e).det



noncomputable instance {n : ℕ} (e : Fin n → ℕ) (i : Fin n) : Decidable (available e i) := Classical.propDecidable _

def standard {n : ℕ} : ℕ → (Fin n → ℕ) → ℕ
  | 0,e => if e=Fin.val then 1 else 0
  | d+1,e => by classical exact ∑ i, if available e i then standard d (lower e i) else 0

lemma fact_step (r j : ℕ) :
    (if 0<r then factEntry (r-1) j else 0) = ((r:ℚ)-j)*factEntry r j := by
  cases r with
  | zero =>
    cases j <;> simp [factEntry]
  | succ r =>
    by_cases hj : j≤r
    · have h := Nat.le_succ_of_le hj
      simp [factEntry,hj,h,show r+1-j = (r-j)+1 by omega,Nat.factorial_succ]
      have hne : ((r:ℚ)-j+1) ≠ 0 := by
        have hq : (j:ℚ) ≤ r := by exact_mod_cast hj
        linarith
      field_simp [hne]
      ring
    · by_cases he : j=r+1
      · subst j; simp [factEntry]
      · have h : ¬j≤r+1 := by omega
        simp [factEntry,hj,h]

def markedMatrix {n : ℕ} (e : Fin n → ℕ) (i : Fin n) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun j t => (if t=i then (e t : ℚ)-j.val else 1) * factEntry (e t) j.val

lemma marked_sum {n : ℕ} (e : Fin n → ℕ) :
    ∑ i : Fin n, (markedMatrix e i).det =
      ((∑ i, (e i : ℚ)) - ∑ i : Fin n, (i.val : ℚ)) * aitken e := by
  classical
  simp only [aitken,Matrix.det_apply',markedMatrix,Matrix.of_apply,Finset.prod_mul_distrib,
    Finset.prod_ite_eq',Finset.mem_univ,if_true,factMatrix]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  simp_rw [show ∀ i : Fin n, ((Equiv.Perm.sign σ : ℤ):ℚ) *
      (((e i : ℚ)-(σ i).val) * ∏ t, factEntry (e t) (σ t).val) =
      ((e i:ℚ)-(σ i).val) * (((Equiv.Perm.sign σ : ℤ):ℚ) * ∏ t, factEntry (e t) (σ t).val) by intro i; ring]
  rw [← Finset.sum_mul,Finset.sum_sub_distrib,Equiv.sum_comp σ (fun i => (i.val : ℚ))]

lemma lower_mono {n : ℕ} (e : Fin n → ℕ) (he : StrictMono e) (i : Fin n) : Monotone (lower e i) := by
  intro j l hjl
  rcases eq_or_lt_of_le hjl with hjl|hjl
  · subst l; rfl
  · have h := he hjl
    by_cases hj : j=i
    · subst j
      have hl : l≠i := ne_of_gt hjl
      simp [lower,hl]
      omega
    · by_cases hl : l=i
      · subst l
        simp [lower,hj]
        omega
      · simpa [lower,hj,hl] using h.le

lemma marked_value {n : ℕ} (e : Fin n → ℕ) (he : StrictMono e) (i : Fin n) :
    (markedMatrix e i).det = if available e i then aitken (lower e i) else 0 := by
  classical
  by_cases hi : 0<e i
  · have hm : markedMatrix e i = factMatrix (lower e i) := by
      ext j t
      by_cases ht : t=i
      · subst t
        simpa [markedMatrix,factMatrix,lower,hi] using (fact_step (e i) j.val).symm
      · simp [markedMatrix,factMatrix,lower,Function.update_apply,ht]
    rw [hm]
    by_cases h : StrictMono (lower e i)
    · simp [available,h,hi,aitken]
    · rw [if_neg (by simp [available,h])]
      have hinj : ¬Function.Injective (lower e i) := fun h' => h ((lower_mono e he i).strictMono_of_injective h')
      obtain ⟨a,b,hab,hne⟩ := Function.not_injective_iff.mp hinj
      apply Matrix.det_zero_of_column_eq hne
      intro j
      simp [factMatrix,hab]
  · rw [if_neg (by simp [available,hi])]
    apply Matrix.det_eq_zero_of_column_eq_zero i
    intro j
    simpa [markedMatrix,hi] using (fact_step (e i) j.val).symm

end
end Conjectures.SelfSchur

/-! Corner removal proves the reciprocal-factorial determinant for a straight shape. -/
namespace Conjectures.SelfSchur
open Finset Matrix
noncomputable section

lemma baseline_le {n : ℕ} {e : Fin n → ℕ} (he : StrictMono e) (i : Fin n) : i.val ≤ e i := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    induction i using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have h := he (Fin.castSucc_lt_succ (i := i))
      simp only [Fin.val_succ, Fin.val_castSucc] at *
      omega

lemma lower_degree {n : ℕ} (e : Fin n → ℕ) (i : Fin n) (hi : 0<e i) :
    (∑ j, lower e i j)+1 = ∑ j, e j := by
  have h : ∀ j : Fin n, lower e i j + (if j=i then 1 else 0) = e j := by
    intro j
    by_cases hj : j=i
    · subst j; simp [lower]; omega
    · simp [lower,hj]
  simpa [Finset.sum_add_distrib] using Finset.sum_congr (s₁:=univ) rfl (fun j _ => h j)

lemma aitken_empty (n : ℕ) : aitken (Fin.val : Fin n → ℕ) = 1 := by
  have ht : (factMatrix (Fin.val : Fin n → ℕ)).IsUpperTriangular := by
    intro i j hj
    have h : ¬ i.val ≤ j.val := not_le.mpr hj
    exact if_neg h
  rw [aitken,Matrix.det_of_isUpperTriangular ht]
  simp [factMatrix,factEntry]

lemma standard_normalized {n : ℕ} (d : ℕ) (e : Fin n → ℕ) (he : StrictMono e)
    (hd : ∑ i, e i = (∑ i : Fin n, i.val)+d) :
    (standard d e : ℚ) = (d.factorial:ℚ) * aitken e := by
  classical
  induction d generalizing e with
  | zero =>
    have h : e = Fin.val := by
      ext i
      have hsum : (∑ j : Fin n, j.val) = ∑ j, e j := by simpa using hd.symm
      exact ((Finset.sum_eq_sum_iff_of_le (fun j _ => baseline_le he j)).mp hsum i (mem_univ _)).symm
    subst e
    simp [standard,aitken_empty]
  | succ d ih =>
    have terms (i : Fin n) :
        ((if available e i then standard d (lower e i) else 0 : ℕ):ℚ) =
          (d.factorial:ℚ) * (markedMatrix e i).det := by
      rw [marked_value e he]
      by_cases ha : available e i
      · rw [if_pos ha,if_pos ha]
        apply ih _ ha.2
        have hh := lower_degree e i ha.1
        omega
      · simp [ha]
    have hq : (∑ i, (e i:ℚ)) - (∑ i : Fin n,(i.val:ℚ)) = d+1 := by
      have hh := congrArg (fun t : ℕ => (t:ℚ)) hd
      push_cast at hh
      linarith
    rw [standard,Nat.cast_sum]
    simp_rw [terms]
    rw [← Finset.mul_sum,marked_sum,hq,Nat.factorial_succ]
    push_cast
    ring



theorem normalized_count {n : ℕ} (e : Fin n → ℕ) (he : StrictMono e) :
    (standard (boxes e) e : ℚ) / (boxes e).factorial = aitken e := by
  have hd : ∑ i, e i = (∑ i : Fin n, i.val) + boxes e := by
    rw [boxes,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by have h := baseline_le he i; omega)
  rw [standard_normalized _ _ he hd]
  field_simp

end
end Conjectures.SelfSchur

/-! A standard tableau recorded by the row of its largest entry, down to the empty filling. -/
namespace Conjectures.SelfSchur
open Finset
noncomputable section

/-- In a nonempty standard filling the largest entry is in a removable corner.
The pair stores that corner and the filling after erasing its largest entry. -/




lemma card_filling {n : ℕ} (d : ℕ) (e : Fin n → ℕ) : Fintype.card (Filling d e) = standard d e := by
  classical
  induction d generalizing e with
  | zero =>
    rw [← Nat.card_eq_fintype_card]
    simp [Filling,standard]
  | succ d ih =>
    unfold Filling
    rw [Fintype.card_sigma]
    simp_rw [ih]
    rw [standard, ← Finset.sum_filter]
    rw [← Finset.sum_subtype_eq_sum_filter]
    simp

end
end Conjectures.SelfSchur

/-! A single marked determinant for the sum of self-conjugate Schur functions. -/
namespace Conjectures.SelfSchur
open Finset Matrix MvPolynomial Conjectures.StirlingMinors
noncomputable section
variable {K : Type*} [CommRing K] [Algebra ℚ K]









def weight {n : ℕ} (s : Diagram n) : ℚ :=
  (standard (boxes (positions s)) (positions s) : ℚ) / (boxes (positions s)).factorial



/-- The weighted sum on the left is the finite-alphabet specialization of the symmetric series. -/
theorem closed_formula {n : ℕ} (x : Fin n → K) :
    (∑ s : Diagram n, if selfConjugate s then
        algebraMap ℚ K (weight s) * schur (List.ofFn x) s else 0) =
      MvPolynomial.coeff (ones n) (kernel x).det := by
  classical
  let A : Matrix (Fin n) (Slot n) (MvPolynomial (Fin n) K) :=
    Matrix.of fun i r => X (color r) * C (algebraMap ℚ K (factEntry r i))
  let B : Matrix (Slot n) (Fin n) (MvPolynomial (Fin n) K) :=
    Matrix.of fun r j => C (hEntry (List.ofFn x) r j)
  have hk : kernel x = A*B := by
    ext i j : 1
    simp only [kernel,A,B,Matrix.mul_apply,Matrix.of_apply,map_mul,mul_assoc]
  rw [hk,cauchy_binet,MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl
  intro s _
  have hm : (∑ i : Fin n, Finsupp.single (color (index s i)) 1) = mask s := by
    classical
    rw [mask,← Finset.image_orderEmbOfFin_univ s.val s.property,Finset.sum_image]
    · rfl
    · exact (index s).injective.injOn
  have hp : (∏ i : Fin n, (X (color (index s i)) : MvPolynomial (Fin n) K)) =
      monomial (mask s) 1 := by
    rw [← hm,monomial_sum_one]
    rfl
  let f : ℚ →+* MvPolynomial (Fin n) K := C.comp (algebraMap ℚ K)
  have ha : (A.submatrix id (index s)).det =
      monomial (mask s) 1 * C (algebraMap ℚ K (aitken (positions s))) := by
    change (Matrix.of fun i j : Fin n => X (color (index s j)) *
      ((factMatrix (positions s)).map f) i j).det = _
    rw [Matrix.det_mul_row,hp]
    exact congrArg (fun z => monomial (mask s) 1 * z) (f.map_det (factMatrix (positions s))).symm
  have hb : (B.submatrix (index s) id).det = C (schur (List.ofFn x) s) := by
    exact (C.map_det (Matrix.of fun i j : Fin n =>
      hEntry (List.ofFn x) (positions s i) j.val)).symm
  have hw : weight s = aitken (positions s) :=
    normalized_count _ (Fin.val_strictMono.comp (index s).strictMono)
  rw [ha,hb,mul_assoc,← map_mul,mul_comm (monomial (mask s) 1), C_mul_monomial,mul_one,coeff_monomial,hw]
  simp only [mask_iff]

end
end Conjectures.SelfSchur

/-! The self-conjugate Hurwitz sum over an arbitrary finite alphabet. -/
namespace Conjectures.SelfSchur
open Finset Matrix
noncomputable section

theorem self_conjugate_schur {K : Type*} [CommRing K] [Algebra ℚ K] {n : ℕ} (x : Fin n → K) :
    (∑ s : Diagram n, if transpose s = s then
      algebraMap ℚ K ((Fintype.card (Filling (boxes (positions s)) (positions s)) : ℚ) /
        (boxes (positions s)).factorial) * schur (List.ofFn x) s else 0) =
    MvPolynomial.coeff (ones n) (kernel x).det := by
  simpa only [card_filling,fixed_iff,weight] using closed_formula x

end
end Conjectures.SelfSchur
theorem OMA.solution : type_of% @OMA.S_mo_435254.main := @Conjectures.SelfSchur.self_conjugate_schur
