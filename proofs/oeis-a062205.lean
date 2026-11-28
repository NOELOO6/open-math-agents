import OMAStatements.S_oeis_a062205
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pigeonhole

/-! # Counting multiple alignments by their empty columns

An alignment of n strings of length r and width j is an ordered choice
of r occupied positions among j for each string. Every column must be used.
Once the positions are chosen, the order of letters in each string determines
all entries of the alignment.
-/

namespace Conjectures.Alignment
open Finset
noncomputable section

abbrev Row (r j : ℕ) := {s : Finset (Fin j) // s.card=r}

def covers (r n j : ℕ) : Finset (Fin n → Row r j) :=
  univ.filter fun rows => ∀ p : Fin j, ∃ i : Fin n, p ∈ (rows i).val

def alignmentCount (r n : ℕ) : ℕ := ∑ j ∈ range (r*n+1), (covers r n j).card

private def missing (r n j : ℕ) (p : Fin j) : Finset (Fin n → Row r j) :=
  univ.filter fun rows => ∀ i, p ∉ (rows i).val

private def allowed (r j : ℕ) (t : Finset (Fin j)) : Finset (Row r j) :=
  univ.filter fun row => row.val ⊆ tᶜ

private theorem card_allowed {r j : ℕ} (t : Finset (Fin j)) :
    (allowed r j t).card = (j-t.card).choose r := by
  let e : Row r j ↪ Finset (Fin j) := ⟨Subtype.val,Subtype.val_injective⟩
  have h : (allowed r j t).map e = tᶜ.powersetCard r := by
    ext s
    simp only [mem_map,allowed,mem_filter,mem_univ,true_and,mem_powersetCard]
    constructor
    · rintro ⟨row,hrow,rfl⟩
      exact ⟨hrow,row.property⟩
    · rintro ⟨hs,hr⟩
      exact ⟨⟨s,hr⟩,hs,rfl⟩
  simpa [Finset.card_compl] using congrArg Finset.card h

private theorem mem_intersections {α β : Type*} [DecidableEq α] [DecidableEq β] [Fintype β]
    (s : Finset α) (S : α → Finset β) (b : β) : b ∈ s.inf S ↔ ∀ i∈s, b∈S i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.inf_insert,ih]

private theorem count_avoiding {r n j : ℕ} (t : Finset (Fin j)) :
    (t.inf (missing r n j)).card = (j-t.card).choose r ^ n := by
  have h : t.inf (missing r n j) = Fintype.piFinset (fun _ : Fin n => allowed r j t) := by
    ext rows
    simp only [mem_intersections,missing,mem_filter,mem_univ,true_and,
      Fintype.mem_piFinset,allowed]
    constructor
    · intro h i p hp
      exact mem_compl.mpr fun ht => h p ht i hp
    · intro h p hp i hi
      exact mem_compl.mp (h i hi) hp
  rw [h,Fintype.card_piFinset_const,card_allowed]

/-- Inclusion-exclusion over empty columns leaves independent choices of
r-subsets of the remaining positions for all n strings. -/
theorem width_formula (r n j : ℕ) :
    ((covers r n j).card : ℤ) = ∑ u ∈ range (j+1),
      (j.choose u : ℤ)*((-1:ℤ)^u*((j-u).choose r : ℤ)^n) := by
  have h : covers r n j = (univ : Finset (Fin j)).inf (fun p => (missing r n j p)ᶜ) := by
    ext rows
    simp [covers,missing,mem_intersections]
  rw [h,inclusion_exclusion_card_inf_compl]
  simp_rw [count_avoiding,Nat.cast_pow]
  have hsum := sum_powerset_apply_card (x := (univ : Finset (Fin j)))
    (fun u => (-1:ℤ)^u*((j-u).choose r : ℤ)^n)
  simpa only [card_univ,Fintype.card_fin,nsmul_eq_mul] using hsum

theorem width_zero {r n j : ℕ} (hj : r*n<j) : (covers r n j).card=0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro rows hrows
  have hcov := (mem_filter.mp hrows).2
  have hu : univ.biUnion (fun i : Fin n => (rows i).val) = univ := by
    ext p
    simp [hcov p]
  have h := card_biUnion_le (s := (univ : Finset (Fin n))) (t := fun i => (rows i).val)
  rw [hu] at h
  simp only [card_univ,Fintype.card_fin,(rows _).property,sum_const,
    smul_eq_mul] at h
  rw [Nat.mul_comm n r] at h
  omega

/-- Increasing the maximum allowed width beyond rn adds no alignments. -/
theorem count_to {r n J : ℕ} (hJ : r*n≤J) :
    ∑ j ∈ range (J+1), (covers r n j).card = alignmentCount r n := by
  symm
  apply sum_subset
  · exact range_mono (by omega)
  · intro j _ hj
    apply width_zero
    simpa using hj

end
end Conjectures.Alignment

/-! # Peter Bala's two alignment conjectures, OEIS A062205

Inclusion-exclusion expresses the number of alignments as an integer linear
combination of powers. Powers of every residue class simultaneously repeat
modulo a positive integer. Modulo 80 the fourth and eighth powers coincide;
four initial and four periodic values settle the proposed congruence.
-/

namespace A062205
open Finset Conjectures.Alignment
noncomputable section

def widthMod (k r n j : ℕ) : ZMod k :=
  ∑ u ∈ range (j+1), (j.choose u : ZMod k)*((-1:ZMod k)^u*((j-u).choose r : ZMod k)^n)

private theorem width_mod (k r n j : ℕ) : ((covers r n j).card : ZMod k) = widthMod k r n j := by
  have h := congrArg (Int.castRingHom (ZMod k)) (width_formula r n j)
  simpa [widthMod] using h

/-- A pointwise power congruence transfers to alignments of strings of any fixed length. -/
theorem transfer {k r n m : ℕ} (hpow : ∀ x : ZMod k, x^n=x^m) :
    (alignmentCount r n : ZMod k) = (alignmentCount r m : ZMod k) := by
  let J := max (r*n) (r*m)
  rw [← count_to (J := J) (le_max_left ..),← count_to (J := J) (le_max_right ..)]
  push_cast
  apply sum_congr rfl
  intro j _
  rw [width_mod,width_mod]
  exact sum_congr rfl fun u _ => by rw [hpow]

private theorem repeat_from {k i j : ℕ} (hij : i<j)
    (h : ∀ x : ZMod k, x^i=x^j) : ∀ n≥i, ∀ x : ZMod k, x^(n+(j-i))=x^n := by
  intro n hn x
  calc
    x^(n+(j-i)) = x^j*x^(n-i) := by rw [← pow_add]; congr 1; omega
    _ = x^i*x^(n-i) := by rw [h x]
    _ = x^n := by rw [← pow_add]; congr 1; omega

/-- The sequence modulo k has a positive eventual period for every k>0. -/
theorem eventually_periodic (r k : ℕ) (hk : 0<k) :
    ∃ N P : ℕ, 0<P ∧ ∀ n≥N, alignmentCount r (n+P) ≡ alignmentCount r n [MOD k] := by
  let : NeZero k := ⟨hk.ne'⟩
  obtain ⟨i,j,hne,heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => fun x : ZMod k => x^n)
  have step {a b : ℕ} (hab : a<b) (h : ∀ x : ZMod k, x^a=x^b) :
      ∃ N P : ℕ, 0<P ∧ ∀ n≥N, alignmentCount r (n+P) ≡ alignmentCount r n [MOD k] :=
    ⟨a,b-a,by omega,fun n hn => (ZMod.natCast_eq_natCast_iff ..).mp
      (transfer (repeat_from hab h n hn))⟩
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact step hij (congrFun heq)
  · exact step hji (congrFun heq.symm)

private theorem fourth_eighth : ∀ x : ZMod 80,x^4=x^8 := by decide +kernel

private theorem mod_eighty_step (n : ℕ) (hn : 4≤n) :
    (alignmentCount 4 (n+4) : ZMod 80) = (alignmentCount 4 n : ZMod 80) :=
  transfer (repeat_from (i := 4) (j := 8) (by decide) fourth_eighth n hn)

private theorem small_width_sums : ∀ z : Fin 8,
    ∑ j ∈ range (4*z.val+1), widthMod 80 4 z.val j = 1 := by
  simp only [widthMod,Nat.choose_eq_fast_choose]
  decide +kernel

private theorem small {n : ℕ} (hn : n<8) : (alignmentCount 4 n : ZMod 80)=1 := by
  rw [alignmentCount,Nat.cast_sum]
  simp_rw [width_mod]
  exact small_width_sums ⟨n,hn⟩

theorem mod_eighty (n : ℕ) : alignmentCount 4 n ≡ 1 [MOD 80] := by
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  simp only [Nat.cast_one]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n<8
    · exact small hn
    · have h := mod_eighty_step (n-4) (by omega)
      rw [show n-4+4=n by omega] at h
      exact h.trans (ih (n-4) (by omega))

theorem conjectures : (∀ n : ℕ, alignmentCount 4 n ≡ 1 [MOD 80]) ∧
    ∀ k : ℕ, 0<k → ∃ N P : ℕ, 0<P ∧
      ∀ n≥N, alignmentCount 4 (n+P) ≡ alignmentCount 4 n [MOD k] :=
  ⟨mod_eighty,eventually_periodic 4⟩

end
end A062205

theorem OMA.solution : type_of% @OMA.S_oeis_a062205.main :=
  A062205.conjectures
