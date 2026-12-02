import OMAStatements.S_mo_471139
import Mathlib

/-!
# Shifted excedance counts in a leading binary block

Source: MathOverflow 471139, updated question by Mikhail Kurkov.
Proof by @NOELOO6. The permutation deletion and polynomial block lemmas below are
selected from the catalogue proofs of A358612 and A373183 (commit c27a4cc).
The new arguments specialize the polynomial result to every valid m-bit suffix,
verify the original W recurrence and uniqueness, and disprove unrestricted overflow.
-/

namespace Conjectures.BinaryStirling
open Finset

def wt (n : ℕ) : ℕ := (Nat.digits 2 n).count 1

def A329369 (n : ℕ) : ℕ :=
  let m := Nat.size n + 1
  (Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
    (Finset.univ.filter fun p : Fin m => p < σ p).image (fun p => p.val + 1) = 
      ((Finset.Ico 1 m).filter fun i => n.testBit (i - 1)).image (fun i => m - i)).card

open Finset

def word : ℕ → List Bool
  | 0 => []
  | n+1 => word ((n+1)/2) ++ [decide ((n+1)%2 = 1)]

private lemma word_step (n : ℕ) (hn : 0 < n) :
    word n = word (n/2)++[decide (n%2 = 1)] := by cases n <;> simp_all [word]

private def prev (f : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | i+1 => f i

private def step (b : Bool) (f : ℕ → ℚ) (i : ℕ) := i*f i+if b then prev f i else 0

def coefficients (w : List Bool) : ℕ → ℚ :=
  w.foldl (fun f b i => (i:ℚ)*f i+if b then (match i with | 0 => 0 | j+1 => f j) else 0)
    (fun i => if i = 1 then 1 else 0)

private abbrev B (n i : ℕ) := coefficients (word n) i

private abbrev R (n i : ℕ) := coefficients (word n++[true]) i

def excBit {N : ℕ} (σ : Equiv.Perm (Fin N)) (p : ℕ) : Bool :=
  if hp : p < N then decide ((⟨p, hp⟩ : Fin N) < σ ⟨p, hp⟩) else false

def Fits {N : ℕ} (σ : Equiv.Perm (Fin N)) : ℕ → List Bool → Prop
  | _, [] => True
  | p, b::v => excBit σ p = b ∧ Fits σ (p+1) v

noncomputable def countFits (N p : ℕ) (w : List Bool) : ℕ := by
  classical
  exact Fintype.card {σ : Equiv.Perm (Fin N) // Fits σ p w}

private def insertPerm {N : ℕ} (j t : Fin (N+1)) (τ : Equiv.Perm (Fin N)) :
    Equiv.Perm (Fin (N+1)) :=
  (finSuccEquiv' j).trans ((Equiv.optionCongr τ).trans (finSuccEquiv' t).symm)

@[simp] private lemma insert_at {N : ℕ} (j t : Fin (N+1)) (τ : Equiv.Perm (Fin N)) :
    insertPerm j t τ j = t := by simp [insertPerm]

@[simp] private lemma insert_other {N : ℕ} (j t : Fin (N+1)) (τ : Equiv.Perm (Fin N)) (i : Fin N) :
    insertPerm j t τ (j.succAbove i) = t.succAbove (τ i) := by simp [insertPerm]

private noncomputable def insertEquiv {N : ℕ} (j : Fin (N+1)) :
    Fin (N+1) × Equiv.Perm (Fin N) ≃ Equiv.Perm (Fin (N+1)) :=
  Equiv.ofBijective (fun x => insertPerm j x.1 x.2) <| by
    apply (Fintype.bijective_iff_injective_and_card _).2
    constructor
    · rintro ⟨t, τ⟩ ⟨s, σ⟩ h
      change insertPerm j t τ = insertPerm j s σ at h
      have he := DFunLike.congr_fun h j
      simp only [insert_at] at he;subst s
      congr 1;apply Equiv.ext;intro i
      apply Fin.succAbove_right_injective (p:=t)
      simpa only [insert_other] using DFunLike.congr_fun h (j.succAbove i)
    · simp [Fintype.card_perm, Nat.factorial_succ]

private lemma insert_bit {N : ℕ} (j t : Fin (N+1)) (τ : Equiv.Perm (Fin N)) (ht : t ≤ j)
    (q : ℕ) (hj : j.val ≤ q) : excBit (insertPerm j t τ) (q+1) = excBit τ q := by
  by_cases hq : q < N
  · let i : Fin N := ⟨q, hq⟩
    have hj' : j ≤ i.castSucc := hj
    have he : (⟨q+1, by omega⟩ : Fin (N+1)) = j.succAbove i :=
      (Fin.succAbove_of_le_castSucc j i hj').symm
    simp only [excBit, dif_pos (show q+1 < N+1 by omega), dif_pos hq]
    rw [he, insert_other, Fin.succAbove_of_le_castSucc _ _ hj']
    change decide (i.succ < t.succAbove (τ i)) = decide (i < τ i)
    by_cases ht' : t ≤ (τ i).castSucc
    · simp [Fin.succAbove_of_le_castSucc _ _ ht']
    · have ha := lt_of_not_ge ht'
      rw [Fin.succAbove_of_castSucc_lt _ _ ha]
      have : (τ i).val < i.val := lt_of_lt_of_le ha (le_trans ht hj')
      simp [Fin.lt_def, show ¬i.val+1 < (τ i).val by omega, show ¬i.val < (τ i).val by omega]
  · simp [excBit, hq, show ¬q+1 < N+1 by omega]

private lemma fits_insert {N : ℕ} (j t : Fin (N+1)) (τ : Equiv.Perm (Fin N)) (ht : t ≤ j)
    (q : ℕ) (hj : j.val ≤ q) (w : List Bool) :
    Fits (insertPerm j t τ) (q+1) w ↔ Fits τ q w := by
  induction w generalizing q with
  | nil => rfl
  | cons b w ih => simp only [Fits, insert_bit j t τ ht q hj, ih (q+1) (by omega)]

private lemma first_insert {N : ℕ} (j t : Fin (N+1)) (τ : Equiv.Perm (Fin N)) :
    excBit (insertPerm j t τ) j.val = decide (j < t) := by simp [excBit, j.isLt]

private lemma below_card {N : ℕ} (j : Fin (N+1)) : Fintype.card {t : Fin (N+1) // t ≤ j} = j.val+1 := by
  let e : {t : Fin (N+1) // t ≤ j} ≃ Fin (j.val+1) :=
    { toFun := fun t => ⟨t.val.val, Nat.lt_succ_of_le t.property⟩
      invFun := fun i => ⟨⟨i.val, lt_of_lt_of_le i.isLt (Nat.succ_le_of_lt j.isLt)⟩, Nat.le_of_lt_succ i.isLt⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa using Fintype.card_congr e

private lemma count_false (N p : ℕ) (hp : p < N+1) (w : List Bool) :
    countFits (N+1) p (false::w) = (p+1)*countFits N p w := by
  classical
  let j : Fin (N+1) := ⟨p, hp⟩
  let P (x : Fin (N+1) × Equiv.Perm (Fin N)) := x.1 ≤ j ∧ Fits x.2 p w
  let Q (σ : Equiv.Perm (Fin (N+1))) := Fits σ p (false::w)
  have he (x : Fin (N+1) × Equiv.Perm (Fin N)) : P x ↔ Q (insertEquiv j x) := by
    rcases x with ⟨t, τ⟩
    change (t ≤ j ∧ Fits τ p w) ↔ excBit (insertPerm j t τ) j.val = false ∧ Fits _ (p+1) w
    rw [first_insert];simp only [decide_eq_false_iff_not, not_lt]
    exact and_congr_right fun ht => (fits_insert j t τ ht p (le_refl _) w).symm
  let e := ((insertEquiv j).subtypeEquiv he).symm.trans (Equiv.subtypeProdEquivProd (p:=fun t => t ≤ j) (q:=fun τ => Fits τ p w))
  have hc := Fintype.card_congr e
  simpa [countFits, P, Q, Fintype.card_prod, below_card, j] using hc

private lemma count_split (N p : ℕ) (w : List Bool) :
    countFits N p (true::w)+countFits N p (false::w) = countFits N (p+1) w := by
  classical
  unfold countFits
  rw [Fintype.card_subtype, Fintype.card_subtype, Fintype.card_subtype]
  simp only [Fits]
  let S := (Finset.univ : Finset (Equiv.Perm (Fin N))).filter (fun σ => Fits σ (p+1) w)
  have h := Finset.card_filter_add_card_filter_not (s:=S) (fun σ => excBit σ p = true)
  simpa only [S, Finset.filter_filter, Bool.not_eq_true, and_comm] using h

noncomputable def F (p : ℕ) (w : List Bool) : ℚ :=
  countFits (p+w.length+1) p w

lemma Fnil (p : ℕ) : F p [] = (p+1).factorial := by
  classical
  unfold F;rw [List.length_nil, Nat.add_zero]
  apply congrArg (Nat.cast (R:=ℚ))
  unfold countFits
  rw [Fintype.card_subtype]
  have he : (Finset.univ.filter (fun σ : Equiv.Perm (Fin (p+1)) => Fits σ p [])) = Finset.univ :=
    Finset.filter_eq_self.mpr (fun _ _ => True.intro)
  rw [he, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

lemma Ffalse (p : ℕ) (w : List Bool) :
    F p (false::w) = (p+1:ℚ)*F p w := by
  have hc := count_false (p+w.length+1) p (by omega) w
  have he : p+(false::w).length+1 = p+w.length+1+1 := by simp;omega
  simpa [F, Nat.add_assoc] using congrArg (Nat.cast (R:=ℚ)) hc

lemma Ftrue (p : ℕ) (w : List Bool) :
    F p (true::w) = F (p+1) w-(p+1:ℚ)*F p w := by
  have h := count_split (p+1+w.length+1) p w
  have hs : F p (true::w)+F p (false::w) = F (p+1) w := by
    simpa [F, show p+1+w.length = p+(w.length+1) by omega] using congrArg (Nat.cast (R:=ℚ)) h
  rw [←hs, Ffalse];ring

lemma wordNatBit (b : Bool) (n : ℕ) (hn : Nat.bit b n ≠ 0) :
    word (Nat.bit b n) = word n++[b] := by
  rw [word_step _ (Nat.pos_of_ne_zero hn)]
  cases b <;> simp [Nat.bit_val, show (2*n+1)/2 = n by omega]

lemma word_length (n : ℕ) : (word n).length = n.size := by
  induction n using Nat.binaryRec' with
  | zero => simp [word]
  | bit b n h ih =>
    have hn := Nat.bit_ne_zero_iff.mpr h
    rw [wordNatBit _ _ hn, Nat.size_bit hn, List.length_append, ih];rfl

lemma word_digit (n j : ℕ) (hj : j < (word n).length) :
    (word n)[j]?.getD false = n.testBit ((word n).length-1-j) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · simp [hn, word] at hj
    have hpos := Nat.pos_of_ne_zero hn
    let w := word (n/2)
    have hw := word_step n hpos
    rw [hw, List.length_append] at hj ⊢
    change j < w.length+1 at hj
    by_cases h : j < w.length
    · rw [List.getElem?_append_left h, ih (n/2) (by omega) h]
      rw [Nat.testBit_div_two];congr 1;change w.length-1-j+1 = w.length+1-1-j;omega
    · have he : j = w.length := by omega
      rw [List.getElem?_append_right (le_of_not_gt h)]
      simp [he, w, Nat.testBit_zero]

private lemma fits_iff {N : ℕ} (σ : Equiv.Perm (Fin N)) (p : ℕ) (w : List Bool) :
    Fits σ p w ↔ ∀ j, j < w.length → excBit σ (p+j) = w[j]?.getD false := by
  induction w generalizing p with
  | nil => simp [Fits]
  | cons b w ih =>
    simp only [Fits, ih, List.length_cons]
    constructor
    · rintro ⟨hb, hw⟩ (_|j) hj
      · simpa using hb
      · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw j (by omega)
    · intro h
      refine ⟨by simpa using h 0 (by omega), ?_⟩
      intro j hj
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h (j+1) (by omega)

private lemma exc_mem {N : ℕ} (σ : Equiv.Perm (Fin N)) (k : ℕ) :
    k+1 ∈ ((Finset.univ.filter fun p : Fin N => p < σ p).image fun p => p.val+1) ↔ excBit σ k = true := by
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Nat.add_right_cancel_iff]
  by_cases hk : k < N
  · simp [excBit, hk];constructor
    · rintro ⟨p, h, rfl⟩;exact h
    · intro h;exact ⟨⟨k, hk⟩, h, rfl⟩
  · simp [excBit, hk];intro p hp he;have := p.isLt;omega

private lemma mask_mem (n k : ℕ) :
    k+1 ∈ (((Finset.Ico 1 (n.size+1)).filter fun i => n.testBit (i-1)).image
      fun i => n.size+1-i) ↔ k < n.size ∧ n.testBit (n.size-1-k) = true := by
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Ico]
  constructor
  · rintro ⟨i, ⟨⟨h1, h2⟩, hd⟩, he⟩
    exact ⟨by omega, (show i-1 = n.size-1-k by omega) ▸ hd⟩
  · rintro ⟨h, hd⟩
    exact ⟨n.size-k, ⟨⟨by omega, by omega⟩, (show n.size-1-k = n.size-k-1 by omega) ▸ hd⟩, by omega⟩

private lemma sets_iff (n : ℕ) (σ : Equiv.Perm (Fin (n.size+1))) :
    ((Finset.univ.filter fun p : Fin (n.size+1) => p < σ p).image fun p => p.val+1) = 
      (((Finset.Ico 1 (n.size+1)).filter fun i => n.testBit (i-1)).image fun i => n.size+1-i)
      ↔ Fits σ 0 (word n) := by
  rw [fits_iff]
  constructor
  · intro he j hj
    have hbit : excBit σ j = true ↔ j < n.size ∧ n.testBit (n.size-1-j) = true := by
      rw [←exc_mem, he, mask_mem]
    rw [word_digit n j hj, word_length];simp only [Nat.zero_add]
    rw [word_length] at hj
    exact Bool.eq_iff_iff.mpr (hbit.trans (and_iff_right hj))
  · intro h;ext k
    cases k with
    | zero =>
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
      constructor
      · rintro ⟨_, _, he⟩;omega
      · rintro ⟨i, ⟨⟨_, hh⟩, _⟩, he⟩;omega
    | succ k =>
      rw [exc_mem, mask_mem]
      by_cases hk : k < n.size
      · have hj : k < (word n).length := by rwa [word_length]
        have he := h k hj
        rw [word_digit n k hj, word_length, Nat.zero_add] at he
        simp [hk, he]
      · simp only [hk, false_and, iff_false]
        by_cases hn : k < n.size+1
        · have big := (σ ⟨k, hn⟩).isLt
          simp [excBit, hn, Fin.lt_def];omega
        · simp [excBit, hn]

lemma count_word (n : ℕ) : (A329369 n:ℚ) = F 0 (word n) := by
  classical
  unfold F;rw [Nat.zero_add, word_length]
  apply congrArg (Nat.cast (R:=ℚ))
  unfold A329369 countFits;rw [Fintype.card_subtype]
  apply congrArg Finset.card;ext σ;simp [sets_iff]

end Conjectures.BinaryStirling

namespace Conjectures.BinaryRows
open Polynomial BinaryStirling Finset

noncomputable def D (P : ℚ[X]) := X * (P.comp (X + 1) - P)

noncomputable def act : List Bool → ℚ[X] → ℚ[X]
  | [], P => P
  | false :: w, P => act w (D P)
  | true :: w, P => act w (X * P)

noncomputable def row (n : ℕ) : ℚ[X] := act (word n) X

lemma act_append (a b : List Bool) (P : ℚ[X]) : act (a++b) P = act b (act a P) := by
  induction a generalizing P with
  | nil => rfl
  | cons t a ih => cases t <;> simp [act, ih]

private lemma D_add (P Q : ℚ[X]) : D (P+Q) = D P+D Q := by simp [D, add_comp];ring

private lemma D_sub (P Q : ℚ[X]) : D (P-Q) = D P-D Q := by simp [D, sub_comp];ring

private lemma D_scale (c : ℚ) (P : ℚ[X]) : D (C c*P) = C c*D P := by
  simp [D, mul_comp];ring

private lemma DX : D X = X := by simp [D]

private lemma D_X_mul (P : ℚ[X]) : D (X*P) = X*P+(X+1)*D P := by simp [D, mul_comp];ring

lemma act_add (w : List Bool) (P Q : ℚ[X]) : act w (P+Q) = act w P+act w Q := by
  induction w generalizing P Q with
  | nil => rfl
  | cons b w ih => cases b <;> simp [act, D_add, mul_add, ih]

lemma act_sub (w : List Bool) (P Q : ℚ[X]) : act w (P-Q) = act w P-act w Q := by
  induction w generalizing P Q with
  | nil => rfl
  | cons b w ih => cases b <;> simp [act, D_sub, mul_sub, ih]

lemma act_scale (w : List Bool) (c : ℚ) (P : ℚ[X]) :
    act w (C c*P) = C c*act w P := by
  induction w generalizing P with
  | nil => rfl
  | cons b w ih =>
    cases b
    · simp [act, D_scale, ih]
    · rw [act, show X*(C c*P) = C c*(X*P) by ring, ih];rfl

lemma row_zero : row 0 = X := by simp [row, word, act]

lemma row_odd (n : ℕ) : row (2*n+1) = X*row n := by
  have hw : word (2*n+1) = word n++[true] := by
    simpa [Nat.bit_val] using wordNatBit true n (by simp [Nat.bit_val])
  simp [row, hw, act_append, act]

lemma row_even (n : ℕ) : row (2*n) = D (row n) := by
  by_cases hn : n = 0
  · simp [hn, row_zero, DX]
  have hw : word (2*n) = word n++[false] := by
    simpa [Nat.bit_val] using wordNatBit false n (by simp [Nat.bit_val, hn])
  simp [row, hw, act_append, act]

noncomputable abbrev U (i : ℕ) := ascPochhammer ℚ i

lemma D_rising (i : ℕ) : D (U i) = C (i:ℚ)*U i := by
  unfold D U
  rw [mul_sub, ←ascPochhammer_succ_left, ascPochhammer_succ_right, Polynomial.C_eq_natCast];ring

lemma X_rising (i : ℕ) : X*U i = U (i+1)-C (i:ℚ)*U i := by
  simp only [U, ascPochhammer_succ_right, Polynomial.C_eq_natCast];ring

private lemma rising_eval (i : ℕ) : (U i).eval 1 = i.factorial := by
  induction i with
  | zero => simp [U]
  | succ i ih =>
    rw [U, ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul]
    change (U i).eval 1*(1+i) = _
    rw [ih];push_cast;ring

theorem eval_exact (w : List Bool) (p : ℕ) :
    (act w (U (p+1))).eval 1 = F p w := by
  induction w generalizing p with
  | nil => simp [act, rising_eval, Fnil]
  | cons b w ih =>
    cases b
    · rw [act, D_rising, act_scale, eval_mul, eval_C, ih, Ffalse];push_cast;rfl
    · rw [act, X_rising, act_sub, act_scale, eval_sub, eval_mul, eval_C, ih, ih, Ftrue];push_cast;rfl

theorem row_eval_one (n : ℕ) : (row n).eval 1 = (A329369 n:ℚ) := by
  rw [count_word, ←eval_exact];simp [row, U]

private lemma act_zero (w : List Bool) : act w 0 = 0 := by
  have h := act_scale w 0 (1:ℚ[X]);simpa using h

private lemma act_sum {α : Type*} (w : List Bool) (s : Finset α) (f : α → ℚ[X]) :
    act w (∑ i∈s, f i) = ∑ i∈s, act w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [act_zero]
  | insert a s ha ih => simp [ha, act_add, ih]

private lemma ones_act (r : ℕ) (P : ℚ[X]) : act (List.replicate r true) P = X^r*P := by
  induction r generalizing P with
  | zero => simp [act]
  | succ r ih => rw [List.replicate_succ, act, ih, pow_succ];ring

def encode (w : List Bool) := w.foldl (fun n b => 2*n+b.toNat) 0

lemma encode_snoc (w : List Bool) (b : Bool) : encode (w++[b]) = 2*encode w+b.toNat := by
  simp [encode, List.foldl_append]

lemma standard_word (w : List Bool) :
    ∃ z, w = List.replicate z false ++ word (encode w) := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨0, by simp [word, encode]⟩
  | append_singleton w b ih =>
    obtain ⟨z, hz⟩ := ih
    by_cases hzero : Nat.bit b (encode w) = 0
    · have h : encode w = 0 ∧ b = false := by cases b <;> simpa [Nat.bit_val] using hzero
      rw [h.1] at hz
      simp only [word, List.append_nil] at hz
      exact ⟨z+1, by rw [encode_snoc, h.1, h.2];simp [word, List.replicate_succ', hz]⟩
    · refine ⟨z, ?_⟩
      rw [encode_snoc, show 2*encode w+b.toNat = Nat.bit b (encode w) from (Nat.bit_val ..).symm,
        wordNatBit _ _ hzero, ←List.append_assoc, ←hz]

lemma encode_word (n : ℕ) : encode (word n) = n := by
  induction n using Nat.binaryRec' with
  | zero => simp [word, encode]
  | bit b n h ih =>
    rw [wordNatBit b n (Nat.bit_ne_zero_iff.mpr h), encode_snoc, ih, Nat.bit_val]

lemma encode_append (w v : List Bool) :
    encode (w++v) = 2^v.length*encode w+encode v := by
  induction v using List.reverseRecOn with
  | nil => simp [encode]
  | append_singleton v b ih =>
    rw [←List.append_assoc, encode_snoc, ih, encode_snoc]
    simp [pow_succ];ring

lemma encode_ones (j : ℕ) : encode (List.replicate j true) = 2^j-1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [List.replicate_succ', encode_snoc, ih, pow_succ];simp;have := Nat.two_pow_pos j;omega

private lemma initial_zeros (z : ℕ) : act (List.replicate z false) X = X := by
  induction z with
  | zero => rfl
  | succ z ih => rw [List.replicate_succ, act, DX, ih]

private lemma encoded_row (w : List Bool) : act w X = row (encode w) := by
  obtain ⟨z, hz⟩ := standard_word w
  conv_lhs => rw [hz, act_append, initial_zeros]
  rfl

private noncomputable def block (a : ℕ) (B : ℚ[X]) : ℕ → ℚ[X]
  | 0 => 0
  | r+1 => X*block a B r + (if r ≤ a then C (B.coeff (a+1-r))*X else 0)

noncomputable def e (k : ℕ) : ℕ → ℕ → ℚ
  | 0, _ => 0
  | r+1, 0 => 0
  | r+1, j+1 =>
    e k r (j+1)+e k r j+
      (if j < r+1 ∧ r+1-(j+1) ≤ wt k then
        (row (2*k)).coeff (wt k+1-(r+1-(j+1))) else 0)

noncomputable def euler : ℕ → ℤ → ℚ[X]
  | 0, t => if t = 0 then X else 0
  | s+1, t => C ((t:ℚ)+1)*euler s t+(X+C ((s:ℚ)+1-t))*euler s (t-1)

private lemma D_affine (c : ℚ) (P : ℚ[X]) :
    D ((X+C c)*P) = (X+C c+1)*D P+X*P := by
  rw [add_mul, D_add, D_X_mul, D_scale];ring

private lemma euler_neg (s : ℕ) (t : ℤ) (ht : t < 0) : euler s t = 0 := by
  induction s generalizing t with
  | zero => simp [euler, ne_of_lt ht]
  | succ s ih => rw [euler, ih _ ht, ih _ (by omega)];ring

private lemma euler_above (s : ℕ) (t : ℤ) (ht : (s:ℤ) < t) : euler s t = 0 := by
  induction s generalizing t with
  | zero => simp [euler, show t ≠ 0 by omega]
  | succ s ih => rw [euler, ih _ (by omega), ih _ (by omega)];ring

private lemma euler_diag (s : ℕ) : euler s s = X^(s+1) := by
  induction s with
  | zero => simp [euler]
  | succ s ih =>
    rw [euler, euler_above s ((s+1:ℕ):ℤ) (by omega), show ((s+1:ℕ):ℤ)-1 = s by omega, ih]
    push_cast;ring_nf;simp

private lemma D_euler (s : ℕ) (t : ℤ) :
    D (euler s t) = C ((t:ℚ)+1)*euler s t+C ((s:ℚ)-t+1)*euler s (t-1) := by
  induction s generalizing t with
  | zero =>
    by_cases h : t = 0
    · simp [h, euler, DX, D]
    by_cases h1 : t = 1
    · simp [h1, euler, D]
    simp [euler, h, show t-1 ≠ 0 by omega, D]
  | succ s ih =>
    simp only [euler, D_add, D_affine, D_scale, ih]
    push_cast;simp only [map_add, map_sub, map_one, map_natCast, map_intCast];ring

def differences (s g i : ℕ) : ℚ :=
  ∑ j∈range (i+1), (-1:ℚ)^j * (i.choose j:ℚ)*((s+1:ℚ)-j)^g

private lemma diff_zero (s i : ℕ) : differences s 0 i = if i = 0 then 1 else 0 := by
  unfold differences
  have h := add_pow (1:ℚ) (-1) i
  rw [show (1:ℚ)+(-1) = 0 by norm_num] at h
  rw [zero_pow_eq] at h
  calc _ = ∑ j∈range (i+1), (1:ℚ)^j*(-1)^(i-j)*(i.choose j:ℚ) := by
         rw [←Finset.sum_range_reflect (fun j => (1:ℚ)^j*(-1)^(i-j)*(i.choose j:ℚ)) (i+1)]
         apply Finset.sum_congr rfl;intro j hj
         simp only [Finset.mem_range] at hj
         simp [show i+1-1-j = i-j by omega, show i-(i-j) = j by omega, Nat.choose_symm (by omega : j ≤ i)]
       _ = _ := by rw [←h]

private lemma diff_step_zero (s g : ℕ) :
    differences s (g+1) 0 = (s+1:ℚ)*differences s g 0 := by simp [differences, pow_succ];ring

private lemma diff_step_succ (s g i : ℕ) :
    differences s (g+1) (i+1) =
      ((s:ℚ)-i)*differences s g (i+1)+(i+1:ℚ)*differences s g i := by
  have choose_weight (j : ℕ) (hj : j ≤ i+1) :
      ((i+1:ℚ)-j)*((i+1).choose j:ℚ) = (i+1:ℚ)*(i.choose j:ℚ) := by
    by_cases hji : j ≤ i
    · have he := Nat.add_one_mul_choose_eq i (i-j)
      rw [Nat.choose_symm hji, show i-j+1 = i+1-j by omega, Nat.choose_symm hj] at he
      have he' := congrArg (Nat.cast (R:=ℚ)) he
      push_cast [Nat.cast_sub hj] at he';linear_combination -he'
    · have h : j = i+1 := by omega
      simp [h]
  have hz : (i.choose (i+1):ℚ) = 0 := by simp
  unfold differences
  rw [show (∑ j∈range (i+1), (-1:ℚ)^j*(i.choose j:ℚ)*((s+1:ℚ)-j)^g) =
      (∑ j∈range (i+1+1), (-1:ℚ)^j*(i.choose j:ℚ)*((s+1:ℚ)-j)^g) by rw [Finset.sum_range_succ (n:=i+1)];simp]
  rw [Finset.mul_sum, Finset.mul_sum, ←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro j hj
  have hw := choose_weight j (by simp only [Finset.mem_range] at hj;omega)
  rw [pow_succ]
  linear_combination (-1:ℚ)^j*((s+1:ℚ)-j)^g*hw

private lemma D_sum {α : Type*} (u : Finset α) (f : α → ℚ[X]) :
    D (∑ i∈u, f i) = ∑ i∈u, D (f i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp [D]
  | insert a u ha ih => simp [ha, D_add, ih]

private lemma zeros_D (g : ℕ) (P : ℚ[X]) :
    act (List.replicate (g+1) false) P = D (act (List.replicate g false) P) := by
  rw [List.replicate_succ', act_append];rfl

theorem differences_expansion (s g : ℕ) :
    act (List.replicate g false) (X^(s+1)) =
      ∑ i∈range (s+1), C (differences s g i)*euler s ((s:ℤ)-i) := by
  induction g with
  | zero =>
    simp only [List.replicate_zero, act, diff_zero]
    rw [Finset.sum_eq_single 0]
    · simp [euler_diag]
    · intro j _ hj;simp [hj]
    · simp
  | succ g ih =>
    rw [zeros_D, ih, D_sum]
    let A (i : ℕ) := C (differences s g i*((s:ℚ)-i+1))*euler s ((s:ℤ)-i)
    let B (i : ℕ) := C (differences s g i*(i+1:ℚ))*euler s ((s:ℤ)-i-1)
    let E (i : ℕ) := match i with
      | 0 => (0:ℚ[X])
      | j+1 => B j
    have hb : B s = 0 := by simp [B, euler_neg s (-1) (by decide)]
    have hshift : ∑ j∈range (s+1), B j = ∑ j∈range (s+1), E j := by
      calc _ = ∑ j∈range s, B j := by rw [Finset.sum_range_succ, hb, add_zero]
           _ = _ := by rw [Finset.sum_range_succ'];simp [E]
    have ha (i : ℕ) : D (C (differences s g i)*euler s ((s:ℤ)-i)) = A i+B i := by
      rw [D_scale, D_euler]
      dsimp [A, B];push_cast;simp only [map_mul, map_add, map_sub, map_one, map_natCast, map_intCast];ring
    simp_rw [ha];rw [Finset.sum_add_distrib, hshift, ←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _
    cases i with
    | zero => simp [A, E, diff_step_zero, map_mul, mul_comm]
    | succ i =>
      simp only [A, E, B, diff_step_succ, map_add, map_mul]
      push_cast
      rw [show (s:ℤ)-(i+1) = (s:ℤ)-i-1 by ring]
      simp only [map_add, map_sub, map_one, map_natCast];ring

def W : ℕ → ℕ → ℤ → ℚ
  | 0, _, _ => 0
  | _+1, 0, k => if k = 0 then 1 else 0
  | m+1, n+1, k => if 0 ≤ k ∧ k < n+1 then
      ((k:ℚ)+m+1)*W (m+1) n k + ((n:ℚ)+1-k)*W (m+1) n (k-1) + W m (n+1) k
    else 0
termination_by m n _ => m+n

private lemma euler_constant (s : ℕ) (t : ℤ) : (euler s t).coeff 0 = 0 := by
  induction s generalizing t with
  | zero => rw [euler];split <;> simp
  | succ s ih => simp [euler, add_mul, coeff_C_mul, ih]

private lemma euler_coeff_hi (s : ℕ) (t : ℤ) (j : ℕ) (hj : t+1 < j) : (euler s t).coeff j = 0 := by
  induction s generalizing t j with
  | zero =>
    rw [euler];split_ifs with h
    · subst t;simp [coeff_X, show ¬1 = j by omega]
    · simp
  | succ s ih =>
    cases j with
    | zero => apply euler_constant
    | succ j =>
      rw [euler, add_mul, coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, coeff_X_mul,
        ih _ _ hj, ih _ _ (by omega), ih _ _ (by omega)];ring

theorem W_model (m n : ℕ) (k : ℤ) :
    W (m+1) n k = (euler (n+m) (k+m)).coeff (m+1) := by
  suffices hh : ∀ u n m : ℕ, n+m = u → ∀ k : ℤ,
      W (m+1) n k = (euler (n+m) (k+m)).coeff (m+1) from hh _ _ _ rfl _
  intro u
  induction u using Nat.strong_induction_on with
  | h u ih =>
    intro n m he k
    cases n with
    | zero =>
      rw [W, Nat.zero_add];by_cases hk : k = 0
      · simp [hk, euler_diag]
      · rw [if_neg hk];rcases lt_or_gt_of_ne hk with hl|hl
        · rw [euler_coeff_hi _ _ _ (by omega)]
        · rw [euler_above _ _ (by omega)];simp
    | succ n =>
      rw [W];split_ifs with hk
      · rw [ih _ (by omega) n m rfl k, ih _ (by omega) n m rfl (k-1)]
        have hprev : W m (n+1) k = (euler (n+m) (k+m-1)).coeff m := by
          cases m with
          | zero => simp [W, euler_constant]
          | succ m =>
            rw [ih _ (by omega) (n+1) m rfl k,
              show n+1+m = n+(m+1) by omega, show k+((m+1:ℕ):ℤ)-1 = k+m by omega]
        rw [hprev, show n+1+m = n+m+1 by omega, euler, show k-1+m = k+m-1 by omega]
        simp only [add_mul, coeff_add, coeff_C_mul, coeff_X_mul]
        push_cast;ring
      · rcases lt_or_ge k 0 with hneg|hpos
        · rw [euler_coeff_hi _ _ _ (by omega)]
        · by_cases heq : k = n+1
          · subst k
            rw [show (n:ℤ)+1+m = (n+1+m:ℕ) by omega, euler_diag]
            simp [coeff_X_pow, show n+1+m+1 ≠ m+1 by omega]
          · rw [euler_above _ _ (by omega)];simp

private lemma euler_polynomial (s t : ℕ) (ht : t ≤ s) :
    euler s t = ∑ l∈range (t+1), C (W (l+1) (s-l) ((t:ℤ)-l))*X^(l+1) := by
  have hd : (euler s t).natDegree < t+2 := by
    by_contra! hb
    have hcoef := euler_coeff_hi s t (euler s t).natDegree (by omega)
    rw [coeff_natDegree, leadingCoeff_eq_zero] at hcoef
    simp [hcoef] at hb
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' _ hd, Finset.sum_range_succ']
  rw [euler_constant];simp only [map_zero, zero_mul, add_zero]
  apply Finset.sum_congr rfl;intro l hl
  simp only [Finset.mem_range] at hl
  rw [W_model, show s-l+l = s by omega, show (t:ℤ)-l+l = t by omega]

noncomputable def weightedRows (s t : ℕ) (v : List Bool) : ℚ[X] :=
  if t = s then row (encode (List.replicate s true++v))
  else ∑ l∈range (t+1),
    C (W (l+1) (s-l) ((t:ℤ)-l))*row (encode (List.replicate l true++v))

private lemma weightedRows_eq (s t : ℕ) (v : List Bool) (ht : t ≤ s) :
    weightedRows s t v = act v (euler s t) := by
  rw [weightedRows];split_ifs with he
  · subst t;rw [euler_diag, ←encoded_row, act_append, ones_act, pow_succ]
  · rw [euler_polynomial _ _ ht, act_sum]
    apply Finset.sum_congr rfl;intro l _
    rw [act_scale, ←encoded_row, act_append, ones_act, pow_succ]

theorem leading_blocks (s g : ℕ) (v : List Bool) :
    row (encode (List.replicate s true++List.replicate g false++v)) =
      ∑ i∈range (s+1), C (differences s g i)*weightedRows s (s-i) v := by
  rw [←encoded_row, act_append, act_append, ones_act, ←pow_succ, differences_expansion, act_sum]
  apply Finset.sum_congr rfl;intro i hi
  simp only [Finset.mem_range] at hi
  rw [act_scale, weightedRows_eq _ _ _ (by omega), Nat.cast_sub (by omega : i ≤ s)]

private lemma zeros_encode (g : ℕ) : encode (List.replicate g false) = 0 := by
  induction g with
  | zero => rfl
  | succ g ih => rw [List.replicate_succ', encode_snoc, ih];rfl

lemma numeric_block (s g t : ℕ) :
    encode (List.replicate s true++List.replicate g false++word t) = t+(2^s-1)*2^t.size*2^g := by
  rw [encode_append, encode_append, encode_ones, zeros_encode, encode_word, word_length, List.length_replicate]
  ring

end Conjectures.BinaryRows

open Conjectures

namespace OMA.S_mo_471139
open Finset BinaryRows

lemma weight_above (m n : ℕ) (k : ℤ) (hk : n<k) : weight m n k = 0 := by
  cases m with
  | zero => simp [weight]
  | succ m =>
    cases n with
    | zero => simp [weight,show k≠0 by omega]
    | succ n => rw [weight,if_neg (by omega)]

lemma weight_diagonal (m n : ℕ) (hn : 0<n) : weight m n (n:ℤ)=0 := by
  induction m with
  | zero => simp [weight]
  | succ m ih =>
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [weight,if_pos (by omega), weight_above _ t _ (by omega), ih]
    simp

/-- The source recurrence and the row-polynomial convention agree on the removed diagonal. -/
theorem weight_agrees (m n : ℕ) (k : ℤ) : (weight m n k : ℚ) = W m n k := by
  cases m with
  | zero => simp [weight,W]
  | succ m =>
    cases n with
    | zero => simp [weight,W]
    | succ n =>
      by_cases hd : k=(n+1:ℕ)
      · subst k; rw [weight_diagonal _ _ (by omega),W,if_neg (by omega)];rfl
      · rw [weight,W]
        by_cases h : 0≤k ∧ k<(n:ℤ)+1
        · rw [if_pos h,if_pos (by omega)]
          push_cast
          rw [weight_agrees (m+1) n k,weight_agrees (m+1) n (k-1),weight_agrees m (n+1) k]
        · rw [if_neg h,if_neg (by omega)];rfl
termination_by m+n

lemma weight_origin (m : ℕ) : weight (m+1) 0 0=1 := by simp [weight]

lemma full_row (s t m q : ℕ) : rowSum s s t m q = shifted m q (block s 0 t) := by
  unfold rowSum
  rw [sum_eq_single s]
  · simp [coefficient,weight_origin]
  · intro l hl hne
    have hlt : l<s := by have := mem_range.mp hl;omega
    have he : (s:ℤ)-l = ((s-l:ℕ):ℤ) := by omega
    simp [coefficient,he,weight_diagonal _ _ (by omega : 0<s-l)]
  · simp

lemma shifted_count (m q n : ℕ) : shifted m q n =
    (BinaryStirling.A329369 (2^m*n+q):ℚ) := rfl

end OMA.S_mo_471139

namespace OMA.S_mo_471139
open Finset BinaryRows BinaryStirling Polynomial
noncomputable section

lemma row_ratio (s i t m q : ℕ) (hi : i ≤ s) :
    rowSum s (s-i) t m q / (i.factorial:ℚ) =
      ∑ l ∈ range (s-i+1), W (l+1) (s-l) (((s-i:ℕ):ℤ)-l) * shifted m q (block l 0 t) := by
  rw [div_eq_iff (by positivity : (i.factorial:ℚ) ≠ 0),Finset.sum_mul]
  unfold rowSum coefficient
  apply Finset.sum_congr rfl
  intro j _
  rw [show s-(s-i)=i by omega,weight_agrees];ring

lemma delta_difference (s g i : ℕ) (hi : i ≤ s) : differences s g i =
    ∑ j ∈ range (i+1), ((s-j+1:ℕ):ℚ)^g*(i.choose j:ℚ)*(-1:ℚ)^j := by
  unfold differences
  apply Finset.sum_congr rfl
  intro j hj
  have hjs : j ≤ s := by have := mem_range.mp hj;omega
  push_cast [Nat.cast_sub hjs]
  rw [show (s:ℚ)+1-j=(s:ℚ)-j+1 by ring]
  ring

lemma padded_suffix (m q : ℕ) (hq : q<2^m) :
    ∃ v : List Bool,v.length=m ∧ encode v=q := by
  have hs : q.size ≤ m := Nat.size_le.mpr hq
  refine ⟨List.replicate (m-q.size) false ++ word q, by simp [word_length];omega, ?_⟩
  have hz (j : ℕ) : encode (List.replicate j false)=0 := by
    induction j with
    | zero => rfl
    | succ j ih => rw [List.replicate_succ',encode_snoc,ih];rfl
  rw [encode_append,hz,encode_word,mul_zero,zero_add]

/-- Substitution of an arbitrary m-bit suffix into the polynomial block identity of A373183. -/
theorem bounded (m q s g t : ℕ) (hq : q<2^m) :
    shifted m q (block s g t) = proposal s g t m q := by
  obtain ⟨v,hlen,hqv⟩ := padded_suffix m q hq
  let u := word t ++ v
  have hlarge : encode (List.replicate s true ++ List.replicate g false ++ u) =
      2^m*block s g t+q := by
    change encode (List.replicate s true ++ List.replicate g false ++ (word t++v)) = _
    rw [←List.append_assoc,encode_append,numeric_block,hlen,hqv];rfl
  have hsmall (l : ℕ) : encode (List.replicate l true ++ u) = 2^m*block l 0 t+q := by
    change encode (List.replicate l true++(word t++v)) = _
    rw [←List.append_assoc,encode_append,hlen,hqv,encode_append,encode_word,encode_ones,word_length]
    simp [block,Nat.add_comm,Nat.mul_comm]
  have hr (i : ℕ) (hi : i ≤ s) : (weightedRows s (s-i) u).eval 1 =
      rowSum s (s-i) t m q / (i.factorial:ℚ) := by
    by_cases hz : i=0
    · subst i
      simp only [Nat.sub_zero,weightedRows,if_true,hsmall,row_eval_one,full_row,
        Nat.factorial_zero,Nat.cast_one,div_one,shifted_count]
    · rw [weightedRows,if_neg (by omega : ¬s-i=s),Polynomial.eval_finset_sum,row_ratio _ _ _ _ _ hi]
      simp only [eval_mul,eval_C,hsmall,row_eval_one,shifted_count]
  have hh := congrArg (fun P : ℚ[X] => P.eval 1) (leading_blocks s g u)
  simp only [hlarge,row_eval_one,Polynomial.eval_finset_sum,eval_mul,eval_C] at hh
  rw [shifted_count,hh]
  unfold proposal
  apply Finset.sum_congr rfl
  intro i hi
  have his : i ≤ s := by have := mem_range.mp hi;omega
  rw [hr i his,delta_difference _ _ _ his,mul_comm]

lemma small_value (n : ℕ) : (countExcedance n:ℚ) = (row n).eval 1 := (row_eval_one n).symm

/-- With an overflowing suffix, even the first nonterminal row can fail. -/
theorem unbounded_counterexample :
    shifted 1 2 (block 1 1 0) = 7 ∧ proposal 1 1 0 1 2 = 17 := by
  have h2 : row 2 = D (X*X) := by
    rw [show (2:ℕ)=2*1 by decide,row_even,show (1:ℕ)=2*0+1 by decide,row_odd,row_zero]
  have h4 : row 4 = D (D (X*X)) := by rw [show (4:ℕ)=2*2 by decide,row_even,h2]
  have h6 : row 6 = D (X*(X*X)) := by
    rw [show (6:ℕ)=2*(2*1+1) by decide,row_even,row_odd,show (1:ℕ)=2*0+1 by decide,row_odd,row_zero]
  norm_num [block,proposal,rowSum,coefficient,weight,shifted,small_value,h2,h4,h6,D,
    Nat.size,Nat.factorial,Finset.sum_range_succ,Polynomial.mul_comp]

theorem disproof : ¬ (∀ (m q s g t : ℕ), 0<s → 0<g →
    shifted m q (block s g t) = proposal s g t m q) := by
  intro H
  have h := H 1 2 1 1 0 (by decide) (by decide)
  rw [unbounded_counterexample.1,unbounded_counterexample.2] at h
  norm_num at h

end
end OMA.S_mo_471139

namespace OMA.S_mo_471139
open Finset BinaryRows BinaryStirling

lemma leading_split (w : List Bool) : (∃ s,w=List.replicate s true) ∨
    (∃ s v,w=List.replicate s true ++ false::v) := by
  induction w with
  | nil => exact Or.inl ⟨0,rfl⟩
  | cons b w ih =>
    cases b
    · exact Or.inr ⟨0,w,rfl⟩
    · rcases ih with ⟨s,rfl⟩|⟨s,v,rfl⟩
      · exact Or.inl ⟨s+1,by rw [List.replicate_succ]⟩
      · exact Or.inr ⟨s+1,v,by rw [List.replicate_succ,List.cons_append]⟩

/-- Every index is an all-ones initial value or has an actual leading one and zero run. -/
lemma split_index (n : ℕ) : (∃ s,n=2^s-1) ∨
    (∃ s g t,0<s ∧ 0<g ∧ n=block s g t) := by
  rcases leading_split (word n) with ⟨s,hs⟩|⟨s,v,hv⟩
  · left;exact ⟨s,by rw [←encode_word n,hs,encode_ones]⟩
  · let t := encode v
    obtain ⟨z,hz⟩ := standard_word v
    change v=List.replicate z false ++ word t at hz
    have hw : word n= List.replicate s true++List.replicate (z+1) false++word t := by
      rw [hv,hz,List.replicate_succ,List.append_assoc,List.cons_append]
    have hval : n=block s (z+1) t := by rw [←encode_word n,hw,numeric_block];rfl
    have hp : 0<s := by
      by_contra! h
      have hs0 : s=0 := by omega
      have hn : n=t := by simpa [hs0,block] using hval
      have hl := congrArg List.length hw
      simp only [List.length_append,List.length_replicate,word_length] at hl
      rw [hn] at hl;omega
    exact Or.inr ⟨s,z+1,t,hp,by omega,hval⟩

lemma smaller_block (s g t l : ℕ) (hs : 0<s) (hg : 0<g) (hl : l ≤ s) :
    block l 0 t < block s g t := by
  have hpow : 2^l ≤ 2^s := Nat.pow_le_pow_right (by decide) hl
  have hp : 1<2^s := Nat.one_lt_two_pow (by omega)
  have hq : 1<2^g := Nat.one_lt_two_pow (by omega)
  have hprod : 0<(2^s-1)*2^t.size := Nat.mul_pos (by omega) (Nat.two_pow_pos _)
  have hk : (2^l-1)*2^t.size ≤ (2^s-1)*2^t.size := Nat.mul_le_mul_right _ (by omega)
  unfold block
  simp only [pow_zero,mul_one]
  exact Nat.add_lt_add_left (lt_of_le_of_lt hk (by nlinarith)) t

def recursiveStep (b : ℕ → ℚ) (s g t : ℕ) : ℚ :=
  ∑ i ∈ range (s+1), (∑ l ∈ range (s-i+1), b (block l 0 t)*coefficient s (s-i) l) /
    (i.factorial:ℚ) * ∑ j ∈ range (i+1), ((s-j+1:ℕ):ℚ)^g*(i.choose j:ℚ)*(-1:ℚ)^j

/-- The all-ones initial values and the displayed recursive step determine every entry uniquely. -/
theorem recursive_values (m q : ℕ) (hq : q<2^m) (b : ℕ → ℚ)
    (base : ∀ k,b (2^k-1)=shifted m q (2^k-1))
    (step : ∀ s g t,0<s → 0<g → b (block s g t)=recursiveStep b s g t)
    (n : ℕ) : b n=shifted m q n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases split_index n with ⟨k,rfl⟩|⟨s,g,t,hs,hg,rfl⟩
    · exact base k
    · rw [step s g t hs hg,bounded _ _ _ _ _ hq]
      unfold recursiveStep proposal rowSum
      apply Finset.sum_congr rfl
      intro i hi
      congr 2
      apply Finset.sum_congr rfl
      intro l hl
      rw [ih _ (smaller_block s g t l hs hg (by have := mem_range.mp hl;omega))]

end OMA.S_mo_471139

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_471139.main) := OMA.S_mo_471139.disproof
