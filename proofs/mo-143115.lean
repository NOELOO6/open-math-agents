import OMAStatements.S_mo_143115
import Mathlib

/-! A single random edge suffices. Its probability is (c' + 1)/n,
so the claimed tail bound already fails for walks of length one. -/
namespace RareEdge
open OMA.S_mo_143115 Finset
private def edge {n : ℕ} (hn : 2 ≤ n) : Edge n :=
  ⟨(⟨0,by omega⟩,⟨1,by omega⟩),by change 0 < 1; decide⟩
private noncomputable def graph {n : ℕ} (hn : 2 ≤ n) (w : Bool) (e : Edge n) : Bool := by
  classical
  exact if e = edge hn then w else false
private noncomputable def probability {n : ℕ} (hn : 2 ≤ n) (q : ℝ) (e : Edge n) : ℝ := by
  classical
  exact if e = edge hn then q else 0
private def wt (q : ℝ) (w : Bool) : ℝ := if w then q else 1-q

private lemma law {n : ℕ} (hn : 2 ≤ n) (q : ℝ) (hq : 0 ≤ q) (hQ : q ≤ 1) :
    IsIndependentBernoulliLaw Bool (wt q) (graph hn) (probability hn q) := by
  classical
  refine ⟨?_,?_,?_,?_⟩
  · intro w; cases w <;> simp [wt,hq,hQ]
  · simp [wt]
  · intro e; by_cases he : e = edge hn <;> simp [probability,he,hq,hQ]
  · intro S
    by_cases bad : ∃ e ∈ S, e ≠ edge hn
    · obtain ⟨e,he,hne⟩:=bad
      have no (w : Bool) : ¬∀ v ∈ S, graph hn w v = true := by
        intro h; simpa [graph,hne] using h e he
      rw [Finset.prod_eq_zero he (show probability hn q e = 0 by simp [probability,hne])]
      simp [no]
    · have sub : S ⊆ {edge hn} := by
        intro e he; simp only [mem_singleton];by_contra h;exact bad ⟨e,he,h⟩
      rcases Finset.subset_singleton_iff.mp sub with hem|hs
      · subst S;simp [wt]
      · subst S;simp [wt,graph,probability]

private lemma depth_one {n : ℕ} (hn : 2 ≤ n) (w : Bool) :
    Hd (graph hn w) 1 = if w then 1 else 0 := by
  classical
  let o : Fin n := ⟨0,by omega⟩
  let v : Fin n := ⟨1,by omega⟩
  have origin (i : Fin n) : i.val = 0 ↔ i=o := by simp [o,Fin.ext_iff]
  have lead (j : Fin n) (hj : j ≠ o) : adj (graph hn w) o j = if j=v then w else false := by
    have lt : o<j := by change 0 < j.val; have := (origin j).not.mpr hj; omega
    simp only [adj,dif_pos lt,graph]
    have same : (⟨(o,j),lt⟩ : Edge n) = edge hn ↔ j=v := by simp [edge,o,v,Subtype.ext_iff]
    change (if (⟨(o,j),lt⟩ : Edge n) = edge hn then w else false) = _
    by_cases eqv : j=v
    · exact (if_pos (same.mpr eqv)).trans (if_pos eqv).symm
    · exact (if_neg (same.not.mpr eqv)).trans (if_neg eqv).symm
  have level (j : Fin n) : walkLevel (graph hn w) 1 j =
      if j=v then (if w then 1 else 0) else 0 := by
    rw [walkLevel]
    by_cases hj : j = o
    · subst j;simp [o,v,Fin.ext_iff]
    · simp only [origin,if_neg hj,walkLevel,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
      rw [lead j hj]; by_cases j=v <;> simp [*]
  simp [Hd,level]

theorem impossible : ¬ (type_of% @OMA.S_mo_143115.main) := by
  rintro ⟨c,b,hc,hb,h⟩
  obtain ⟨k,hk⟩:=exists_nat_gt (max (max (2*c*(b+1)) (b+1)) (max 3 (Real.exp 1)))
  have K : 2*c*(b+1)<(k:ℝ) := (le_max_left _ _).trans_lt ((le_max_left _ _).trans_lt hk)
  have B : b+1<(k:ℝ) := (le_max_right _ _).trans_lt ((le_max_left _ _).trans_lt hk)
  have E : Real.exp 1<(k:ℝ) := (le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt hk)
  have K3 : (3:ℝ)<k := (le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt hk)
  have k3 : 3<k := by exact_mod_cast K3
  let n:=k^2
  have hn : 3 ≤ n := by dsimp [n];nlinarith
  have N : (n:ℝ)=(k:ℝ)^2 := by simp [n]
  have nk : 0<(n:ℝ) := by positivity
  let q:ℝ:=(b+1)/n
  have qpos : 0<q := by dsimp [q];positivity
  have qle : q≤1 := by dsimp [q];apply (div_le_one nk).2;rw [N];nlinarith
  have logk : 1≤Real.log (k:ℝ) := (Real.le_log_iff_exp_le (by positivity)).2 E.le
  have logn:Real.log (n:ℝ)=2*Real.log (k:ℝ) := by rw [N,Real.log_pow];norm_num
  have L : 1≤Real.log (n:ℝ) := by linarith
  have TL : c*q*Real.log (n:ℝ)<1 := by
    have up:=Real.log_le_self (show 0≤(k:ℝ) by positivity)
    have first : c*(b+1)*(2*Real.log (k:ℝ)) ≤ 2*c*(b+1)*(k:ℝ) := by
      calc
        _ = (2*c*(b+1))*Real.log (k:ℝ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left up (by positivity)
    have strict := mul_lt_mul_of_pos_right K (show 0<(k:ℝ) by positivity)
    rw [logn];dsimp [q];field_simp [ne_of_gt nk];rw [N];nlinarith
  have hn2 : 2≤n := by omega
  have M : MeanHd Bool (wt q) (graph hn2) 1=q := by
    simp [MeanHd,depth_one,wt]
  have T : TailHd Bool (wt q) (graph hn2) 1 c=q := by
    have nn : 0≤c*q*Real.log (n:ℝ) := by positivity
    simp [TailHd,M,depth_one,wt,TL,not_lt.mpr nn]
  have H:=h n hn 1 (by decide) (by simpa using L) Bool (wt q) (graph hn2) (probability hn2 q)
    (law hn2 q qpos.le qle)
  rw [T] at H
  have wrong : b+1≤b := (div_le_div_iff_of_pos_right nk).1 H
  linarith
end RareEdge

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_143115.main) := RareEdge.impossible
