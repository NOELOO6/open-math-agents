import OMAStatements.S_mo_490937
import Mathlib

/-! Standalone proof by @NOELOO6, with explicit grid-walk bijection and coefficient stabilization. -/

/-! # Peak color prefixes on Schröder paths -/

namespace OMA.S_mo_490937

namespace Path
lemma flat_only (p : Path) (hp : p.vertical=false) (h : ℕ) :
    p.peaks h=0 ∧ p.valleys h=0 ∧ p.upSteps h=0 := by
  induction p with
  | empty => simp [peaks,valleys,upSteps]
  | level t ih => exact ih hp
  | arch u t _ _ => simp [vertical] at hp

end Path

@[simp] lemma slots_zero : slots 0=0 := by simp [slots]
@[simp] lemma slots_add (a b : Multiset ℕ) : slots (a+b)=slots a+slots b := by simp [slots]
@[simp] lemma slots_cons (h : ℕ) (a : Multiset ℕ) : slots (h ::ₘ a)=Multiset.range h+slots a := by simp [slots]
@[simp] lemma slots_single (h : ℕ) : slots {h}=Multiset.range h := by simp [slots]

/-- Every rise accounts for one peak-prefix slot left after the valley identifications. -/
theorem slot_balance (p : Path) (h : ℕ) :
    slots (p.peaks h) = p.upSteps h+slots (p.valleys h)+
      (if p.vertical then Multiset.range h else 0) := by
  induction p generalizing h with
  | empty => simp [Path.peaks,Path.valleys,Path.upSteps,Path.vertical]
  | level t ih => exact ih h
  | arch u t hu ht =>
    have hu' := hu (h+1)
    have ht' := ht h
    cases hU : u.vertical with
    | false =>
      obtain ⟨e₁,e₂,e₃⟩ := u.flat_only hU (h+1)
      cases hT : t.vertical <;> simp_all [Path.peaks,Path.valleys,Path.upSteps,Path.vertical,
        Multiset.range_succ,Multiset.cons_add,add_assoc,add_comm,add_left_comm]
    | true =>
      cases hT : t.vertical <;> simp_all [Path.peaks,Path.valleys,Path.upSteps,Path.vertical,
        Multiset.range_succ,Multiset.cons_add,add_assoc,add_comm,add_left_comm]

theorem free_slots (p : Path) : slots (p.peaks 0)-slots (p.valleys 0)=p.upSteps 0 := by
  rw [slot_balance]
  cases p.vertical <;> simp

end OMA.S_mo_490937

namespace OMA.S_mo_490937
open Finset
noncomputable section

lemma family_size (p : Path) (n : ℕ) : p∈family n ↔ p.size=n := by
  induction n using Nat.strong_induction_on generalizing p with
  | h n ih =>
    cases n with
    | zero => cases p <;> simp [family,Path.size]
    | succ n =>
      rw [family]
      simp only [mem_union,mem_image,mem_biUnion,mem_univ,true_and,mem_product]
      constructor
      · rintro (⟨t,ht,rfl⟩ | ⟨i,⟨u,t⟩,⟨hu,ht⟩,rfl⟩)
        · simp [Path.size,(ih n (by omega) t).mp ht]
        · have e := (ih i.val i.isLt u).mp hu
          have f := (ih (n-i.val) (by omega) t).mp ht
          dsimp only [joinPath,Path.size]
          have := i.isLt
          omega
      · cases p with
        | empty => simp [Path.size]
        | level t =>
          intro h
          exact Or.inl ⟨t,(ih n (by omega) t).mpr (by simpa [Path.size] using h),rfl⟩
        | arch u t =>
          intro h
          simp only [Path.size] at h
          have e : u.size<n+1 := by omega
          exact Or.inr ⟨⟨u.size,e⟩,(u,t),⟨(ih _ e u).mpr rfl,
            (ih _ (by omega) t).mpr (by dsimp;omega)⟩,rfl⟩

lemma join_inj : Function.Injective joinPath := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  simpa [joinPath] using h

lemma family_sum {A : Type*} [AddCommMonoid A] (v : Path → A) (n : ℕ) :
    (∑ p ∈ family (n+1), v p) =
    (∑ t ∈ family n, v (.level t))+
    ∑ i ∈ range (n+1), ∑ u ∈ family i, ∑ t ∈ family (n-i), v (.arch u t) := by
  classical
  let arches (i : Fin (n+1)) := ((family i.val) ×ˢ (family (n-i.val))).image joinPath
  have hlevel : Disjoint ((family n).image Path.level) (univ.biUnion arches) := by
    apply disjoint_left.mpr
    intro p hp ha
    obtain ⟨t,_,rfl⟩ := mem_image.mp hp
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp ha
    obtain ⟨⟨u,w⟩,_,hh⟩ := mem_image.mp hi
    cases hh
  have hdis : ∀ i∈(univ : Finset (Fin (n+1))), ∀ j∈univ, i≠j → Disjoint (arches i) (arches j) := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro p hi hj
    obtain ⟨⟨u,t⟩,hut,rfl⟩ := mem_image.mp hi
    obtain ⟨⟨u',t'⟩,hut',he⟩ := mem_image.mp hj
    have hh := join_inj he
    cases hh
    have h₁ := (family_size _ _).mp (mem_product.mp hut).1
    have h₂ := (family_size _ _).mp (mem_product.mp hut').1
    exact hij (Fin.ext (h₁.symm.trans h₂))
  rw [family,sum_union hlevel,sum_image (fun _ _ _ _ h => Path.level.inj h),sum_biUnion hdis]
  congr 1
  rw [←Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  dsimp only [arches]
  rw [sum_image (fun _ _ _ _ h => join_inj h),sum_product]

def riseWeight (f g : ℕ → ℤ) (h : ℕ) (p : Path) : ℤ :=
  ((p.levels h).map f).prod*((p.upSteps h).map g).prod

theorem peak_weight_eq (f g : ℕ → ℤ) (p : Path) : peakWeight f g p=riseWeight f g 0 p := by
  rw [peakWeight,riseWeight,free_slots]

/-- One monomial per path, with the power of Y recording its number of rises. -/
def contribution (f g : ℕ → ℤ) (h : ℕ) (p : Path) : Polynomial ℤ :=
  Polynomial.C (riseWeight f g h p)*Polynomial.X^p.rises

def row (f g : ℕ → ℤ) (h n : ℕ) : Polynomial ℤ :=
  ∑ p ∈ family n, contribution f g h p

lemma row_zero (f g : ℕ → ℤ) (h : ℕ) : row f g h 0=1 := by
  simp [row,family,contribution,riseWeight,Path.levels,Path.upSteps,Path.rises]

lemma contribute_level (f g : ℕ → ℤ) (h : ℕ) (t : Path) :
    contribution f g h (.level t)=Polynomial.C (f h)*contribution f g h t := by
  simp [contribution,riseWeight,Path.levels,Path.upSteps,Path.rises,map_mul,mul_assoc]

lemma contribute_arch (f g : ℕ → ℤ) (h : ℕ) (u t : Path) :
    contribution f g h (.arch u t)=Polynomial.C (g h)*Polynomial.X*
      (contribution f g (h+1) u * contribution f g h t) := by
  simp [contribution,riseWeight,Path.levels,Path.upSteps,Path.rises,map_mul,pow_add]
  ring

theorem row_next (f g : ℕ → ℤ) (h n : ℕ) : row f g h (n+1)=
    Polynomial.C (f h)*row f g h n+Polynomial.C (g h)*Polynomial.X*
      ∑ i ∈ range (n+1), row f g (h+1) i*row f g h (n-i) := by
  unfold row
  rw [family_sum]
  simp only [contribute_level,contribute_arch,mul_sum,sum_mul,mul_assoc]
  rw [add_right_inj]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]

end
end OMA.S_mo_490937

namespace OMA.S_mo_490937

def Path.join : Path → Path → Path
  | .empty,t => t
  | .level u,t => .level (u.join t)
  | .arch u v,t => .arch u (v.join t)

@[simp] lemma Path.join_empty (p : Path) : p.join .empty=p := by induction p <;> simp_all [Path.join]

theorem word_size (p : Path) : displacement p.word=2*p.size ∧ p.word.length=p.size+p.rises := by
  induction p with
  | empty => simp [Path.word,displacement,Path.size,Path.rises]
  | level t ih =>
    simp [displacement,Path.word,Path.size,Path.rises] at *
    omega
  | arch u t hu ht =>
    simp [displacement,Path.word,Path.size,Path.rises] at *
    omega

abbrev Stack := Path × List Path

def advance : Step → Stack → Option Stack
  | .down,(p,ps) => some (.empty,p::ps)
  | .flat,(p,ps) => some (.level p,ps)
  | .up, (u,t::ps) => some (.arch u t,ps)
  | .up, (_,[]) => none

/-- Parse the word from its right end, starting at height zero. -/
def decode : List Step → Option Stack
  | [] => some (.empty,[])
  | s::w => (decode w).bind (advance s)

lemma parse_word (p : Path) (w : List Step) (t : Path) (ps : List Path)
    (hw : decode w=some (t,ps)) :
    decode (p.word++w)=some (p.join t,ps) := by
  induction p generalizing w t ps with
  | empty => simpa [Path.word,Path.join] using hw
  | level p ih => simp [Path.word,Path.join,decode,ih _ _ _ hw,advance]
  | arch u v hu hv =>
    have hv' := hv w t ps hw
    have hdown : decode (.down :: (v.word++w))=some (.empty,v.join t::ps) := by simp [decode,hv',advance]
    have hu' := hu _ _ _ hdown
    simp [Path.word,Path.join,List.append_assoc,decode,hu',advance]

lemma decode_word (p : Path) : decode p.word=some (p,[]) := by
  simpa using parse_word p [] .empty [] rfl

def stackWord (s : Stack) := s.1.word ++ s.2.flatMap (fun t => Step.down::t.word)

lemma advance_word (s : Step) (a b : Stack) (h : advance s a=some b) :
    stackWord b=s::stackWord a := by
  obtain ⟨p,ps⟩ := a
  cases s <;> cases ps <;> simp only [advance,Option.some.injEq] at h
  all_goals try contradiction
  all_goals subst b; simp [stackWord,Path.word,List.append_assoc]

theorem parse_sound (w : List Step) (a : Stack) (h : decode w=some a) : stackWord a=w := by
  induction w generalizing a with
  | nil => simp [decode] at h; subst a; rfl
  | cons s w ih =>
    cases hd : decode w with
    | none => simp [decode,hd] at h
    | some b =>
      simp only [decode,hd,Option.bind_some] at h
      rw [advance_word _ _ _ h,ih b hd]

lemma accepts (w : List Step) (h : ℕ) :
    returns h w ↔ ∃ p ps, decode w=some (p,ps) ∧ ps.length=h := by
  induction w generalizing h with
  | nil => simp [returns,decode,eq_comm]
  | cons s w ih =>
    cases hd : decode w with
    | none =>
      have hh : ∀ j, ¬ returns j w := fun j => by rw [ih]; simp [hd]
      cases s <;> simp [returns,hh,decode,hd]
    | some b =>
      obtain ⟨p,ps⟩ := b
      have hh (j : ℕ) : returns j w ↔ ps.length=j := by rw [ih]; simp [hd]
      cases s <;> cases ps <;> simp [returns,hh,decode,hd,advance] <;> omega

/-- The first-return representation counts exactly the grid walks in the question. -/
theorem grid_bijection (w : List Step) : returns 0 w ↔ ∃! p : Path, p.word=w := by
  constructor
  · intro h
    obtain ⟨p,ps,hd,hlen⟩ := (accepts w 0).mp h
    have he : ps=[] := List.length_eq_zero_iff.mp hlen
    subst ps
    have hw : p.word=w := by simpa [stackWord] using parse_sound w (p,[]) hd
    refine ⟨p,hw,?_⟩
    intro t ht
    have hh := decode_word t
    rw [ht,hd] at hh
    simpa using hh.symm
  · rintro ⟨p,hp,_⟩
    exact (accepts w 0).mpr ⟨p,[],hp ▸ decode_word p,rfl⟩

end OMA.S_mo_490937

namespace OMA.S_mo_490937
open Finset PowerSeries
noncomputable section
def series (f g : ℕ → ℤ) (h : ℕ) : Series := mk (row f g h)

lemma series_constant (f g : ℕ → ℤ) (h : ℕ) : constantCoeff (series f g h)=1 := row_zero .. 

theorem fraction_mul (f g : ℕ → ℤ) (d h : ℕ) :
    denom f g h (fraction f g d (h+1))*fraction f g (d+1) h=1 :=
  mul_invOfUnit _ _ (by simp [denom])

theorem series_mul (f g : ℕ → ℤ) (h : ℕ) :
    denom f g h (series f g (h+1))*series f g h=1 := by
  have he : series f g h = 1 +
      (C (levelCoeff f h)*series f g h+
        C (archCoeff g h)*(series f g (h+1)*series f g h))*X := by
    apply PowerSeries.ext
    intro n
    cases n with
    | zero => simp [coeff_zero_eq_constantCoeff_apply,series_constant]
    | succ n =>
      rw [map_add,coeff_succ_mul_X,coeff_one,if_neg (Nat.succ_ne_zero _),zero_add,
        map_add,coeff_C_mul,coeff_C_mul,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simpa only [series,coeff_mk,levelCoeff,archCoeff] using row_next f g h n
  unfold denom
  linear_combination he

theorem stabilization (f g : ℕ → ℤ) (d h : ℕ) :
    (X:Series)^(d+1) ∣ series f g h-fraction f g d h := by
  induction d generalizing h with
  | zero => simp [fraction,X_dvd_iff,series_constant]
  | succ d ih =>
    obtain ⟨u,hu⟩ := ih (h+1)
    have hf := fraction_mul f g d h
    have hs := series_mul f g h
    unfold denom at hf hs
    refine ⟨C (archCoeff g h)*u*(series f g h*fraction f g (d+1) h),?_⟩
    have e : series f g h-fraction f g (d+1) h =
        X*C (archCoeff g h)*(series f g (h+1)-fraction f g d (h+1))*
          (series f g h*fraction f g (d+1) h) := by
      linear_combination fraction f g (d+1) h * hs - series f g h * hf
    rw [e,hu,pow_succ (X:Series) (d+1)]
    ring

lemma coefficient_row (f g : ℕ → ℤ) (n k : ℕ) :
    (row f g 0 n).coeff k=pathCount f g n k := by
  rw [row,Polynomial.finset_sum_coeff,pathCount,sum_filter]
  apply sum_congr rfl
  intro p _
  simp [contribution,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,peak_weight_eq,eq_comm]

/-- The integer-weighted peak enumerator is the coefficient of every sufficiently long truncation. -/
theorem solution (f g : ℕ → ℤ) (n k d : ℕ) (hd : n≤d) :
    (coeff n (fraction f g d 0)).coeff k = pathCount f g n k := by
  have h := (X_pow_dvd_iff.mp (stabilization f g d 0)) n (by omega)
  rw [map_sub,sub_eq_zero] at h
  rw [←h]
  simpa only [series,coeff_mk] using coefficient_row f g n k

end
end OMA.S_mo_490937

namespace OMA.S_mo_490937
open Finset PowerSeries
noncomputable section

lemma palette_card (a : List ℕ) : Fintype.card (Choices a)=a.prod := by
  induction a with
  | nil => rfl
  | cons n t ih =>
    change Fintype.card (Fin n × Choices t)=_
    simp [ih]

lemma mul_palette (a : Multiset ℕ) :
    ((a.toList.prod:ℕ):ℤ)=(a.map (fun n : ℕ => (n:ℤ))).prod := by
  rw [←Multiset.prod_coe,Multiset.coe_toList]
  induction a using Multiset.induction_on with
  | empty => simp
  | cons n a ih => simp [ih]

theorem colored_count (f g : ℕ → ℕ) (n k : ℕ) :
    (Fintype.card (Colored f g n k):ℤ) =
      pathCount (fun j => (f j:ℤ)) (fun j => (g j:ℤ)) n k := by
  rw [Fintype.card_sigma]
  push_cast
  rw [pathCount,←Finset.sum_coe_sort ((family n).filter (fun p => p.rises=k))
    (fun p => peakWeight (fun j => (f j:ℤ)) (fun j => (g j:ℤ)) p)]
  apply sum_congr rfl
  intro p _
  rw [palette_card,mul_palette]
  simp [palettes,peakWeight,Multiset.map_map,Function.comp_def]

theorem actual_count (f g : ℕ → ℕ) (n k d : ℕ) (hd : n≤d) :
    (coeff n (fraction (fun j => (f j:ℤ)) (fun j => (g j:ℤ)) d 0)).coeff k =
        (Fintype.card (Colored f g n k):ℤ) :=
  (solution _ _ _ _ _ hd).trans (colored_count ..).symm

end
end OMA.S_mo_490937

namespace OMA.S_mo_490937
theorem certified : type_of% @main :=
  ⟨family_size,grid_bijection,word_size,solution,actual_count⟩
end OMA.S_mo_490937

theorem OMA.solution : type_of% @OMA.S_mo_490937.main := OMA.S_mo_490937.certified
