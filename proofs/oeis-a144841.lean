import OMAStatements.S_oeis_a144841

namespace OMA.S_oeis_a144841.Proof

private theorem side_sign {n : Nat} {r : ℝ} {p : Fin n → Point ℝ}
    {x y : Cut r p} (eq : (x : ConnectedComponents (Cut r p))=y)
    (i j k : Fin n) (hij : i < j) (hjk : j < k) :
    (0 < side (p i) (p j) (p k) x.val) ↔ (0 < side (p i) (p j) (p k) y.val) := by
  let f : Cut r p → ℝ := fun z => side (p i) (p j) (p k) z.val
  have cont : Continuous f := by
    change Continuous (fun z : {q : Point ℝ // _} => side (p i) (p j) (p k) z.val)
    unfold side
    fun_prop
  have nz (z : Cut r p) : f z ≠ 0 := z.property.2 i j k hij hjk
  have one {u v : Cut r p} (h : (u : ConnectedComponents (Cut r p))=v)
      (p0 : 0 < f u) : 0 < f v := by
    by_contra! nv
    have hu := ConnectedComponents.coe_eq_coe'.mp h
    obtain ⟨z,_,zero⟩ := (isPreconnected_connectedComponent (x:=v)).intermediate_value₂
      mem_connectedComponent hu cont.continuousOn
      (continuousOn_const (c:=(0:ℝ))) nv p0.le
    exact nz z zero
  exact ⟨one eq,one eq.symm⟩

private def realPt (v : Point ℤ) : Point ℝ := (v.1,v.2.1,v.2.2)
private theorem sq_cast (v : Point ℤ) : sq (realPt v)=(sq v:ℤ) := by
  simp [sq,realPt]
private theorem side_cast (a b c x : Point ℤ) :
    side (realPt a) (realPt b) (realPt c) (realPt x)=(side a b c x:ℤ) := by
  simp [side,realPt]

private def vertices : Fin 5 → Point ℤ :=
  ![(0,3192,-2394),
    (2660,-2660,-1330),
    (-2660,2660,-1330),
    (-1710,-1140,3420),
    (2660,2660,1330)]

private def samples : Fin 54 → Point ℤ :=
  ![(-1365,-1365,3150),
    (-1365,-1365,3045),
    (2100,-3150,-1050),
    (3570,-1365,-210),
    (-1365,-1365,3255),
    (3570,840,945),
    (-1365,-1155,3465),
    (3570,-1365,-1050),
    (3570,840,210),
    (-1365,-1365,-315),
    (-1365,-1365,-2625),
    (-3780,840,-315),
    (-3780,840,-945),
    (-1365,-840,2730),
    (-1365,840,-420),
    (-1365,-840,3045),
    (-1365,840,315),
    (-1365,420,1785),
    (-1365,840,840),
    (840,-1365,-3570),
    (-1365,-1365,-3465),
    (-1890,2100,-2415),
    (840,2100,-2205),
    (840,2100,-2625),
    (840,840,-3780),
    (840,840,-1575),
    (-1365,1575,-1365),
    (-1365,2100,-2520),
    (840,2520,-1575),
    (840,2100,-1050),
    (840,3045,-1260),
    (-1365,2100,-1470),
    (-1365,2100,-1890),
    (840,2520,-315),
    (-1365,2520,-1260),
    (-1365,3045,-2100),
    (840,3570,-1470),
    (840,3570,-840),
    (-1365,3045,-1785),
    (-1365,3045,-1995),
    (-1365,-1050,3570),
    (-1365,-840,3360),
    (840,2100,3045),
    (-3780,840,210),
    (-3150,2205,-1050),
    (-1890,-840,3150),
    (-3045,2520,-525),
    (-1365,840,1470),
    (-1365,1050,1155),
    (-1365,3570,-210),
    (-1365,2520,0),
    (1050,3780,-630),
    (-1365,3570,-735),
    (-1365,3570,-1050)]

private def triangles : Fin 10 → Fin 5 × Fin 5 × Fin 5 :=
  ![(0,1,2),
    (0,1,3),
    (0,1,4),
    (0,2,3),
    (0,2,4),
    (0,3,4),
    (1,2,3),
    (1,2,4),
    (1,3,4),
    (2,3,4)]

private def valAt (s : Fin 54) (t : Fin 10) : ℤ :=
  let q := triangles t
  side (vertices q.1) (vertices q.2.1) (vertices q.2.2) (samples s)

private def code (s : Fin 54) : Nat :=
  ∑ t : Fin 10, if 0 < valAt s t then 2^t.val else 0

private theorem triangles_cover (i j k : Fin 5) (a : i < j) (b : j < k) :
    ∃ t, triangles t=(i,j,k) := by
  revert i j k
  decide +kernel

private theorem triangles_ordered : ∀ t : Fin 10, (triangles t).1 < (triangles t).2.1 ∧
    (triangles t).2.1 < (triangles t).2.2 := by decide +kernel

private theorem vertex_check : (∀ i : Fin 5, sq (vertices i)=(3990:ℤ)^2) ∧
    (∀ i j : Fin 5, (vertices i).1=(vertices j).1 →
      (vertices i).2.1=(vertices j).2.1 → (vertices i).2.2=(vertices j).2.2 → i=j) ∧
    (∀ i j k l : Fin 5, i < j → j < k → k < l →
      side (vertices i) (vertices j) (vertices k) (vertices l)≠0) := by decide +kernel

private theorem samples_check : ∀ s : Fin 54,
    sq (samples s)<(3990:ℤ)^2 ∧ ∀ t : Fin 10, valAt s t ≠ 0 := by decide +kernel

private theorem codes_strict : StrictMono code := by
  apply Fin.strictMono_iff_lt_succ.mpr
  decide +kernel

private def config (i : Fin 5) := realPt (vertices i)
private theorem valid_config : valid 3990 config := by
  refine ⟨by norm_num,?_,?_,?_⟩
  · intro i j h
    have ih : (realPt (vertices i))=(realPt (vertices j)) := h
    apply vertex_check.2.1 i j
    · have eq := congrArg (fun x : Point ℝ => x.1) ih
      change ((vertices i).1:ℝ)=((vertices j).1:ℝ) at eq
      exact_mod_cast eq
    · have eq := congrArg (fun x : Point ℝ => x.2.1) ih
      change ((vertices i).2.1:ℝ)=((vertices j).2.1:ℝ) at eq
      exact_mod_cast eq
    · have eq := congrArg (fun x : Point ℝ => x.2.2) ih
      change ((vertices i).2.2:ℝ)=((vertices j).2.2:ℝ) at eq
      exact_mod_cast eq
  · intro i
    unfold config
    rw [sq_cast]
    exact_mod_cast vertex_check.1 i
  · intro i j k l h1 h2 h3
    unfold config
    rw [side_cast]
    exact_mod_cast vertex_check.2.2 i j k l h1 h2 h3

private def sample (s : Fin 54) : Cut 3990 config := by
  refine ⟨realPt (samples s),?_,?_⟩
  · rw [sq_cast]
    exact_mod_cast (samples_check s).1
  · intro i j k hij hjk
    obtain ⟨t,ht⟩ := triangles_cover i j k hij hjk
    have v := (samples_check s).2 t
    simp only [valAt,ht] at v
    unfold config
    rw [side_cast]
    exact_mod_cast v

theorem fifty_four_regions : attainable 5 54 := by
  refine ⟨3990,config,valid_config,⟨⟨fun s => (sample s : ConnectedComponents (Cut 3990 config)),?_⟩⟩⟩
  intro i j eq
  apply codes_strict.injective
  unfold code
  apply Finset.sum_congr rfl
  intro t _
  obtain ⟨u,v⟩ := triangles_ordered t
  have h := side_sign eq _ _ _ u v
  change (0 < side (realPt _) (realPt _) (realPt _) (realPt _)) ↔
    (0 < side (realPt _) (realPt _) (realPt _) (realPt _)) at h
  rw [side_cast,side_cast] at h
  have e : (0 < valAt i t) ↔ (0 < valAt j t) := by exact_mod_cast h
  simp only [e]

theorem rejects_formula : ¬ ∀ n : Nat, IsGreatest {m | attainable n m} (formula n) := by
  intro h
  have bad := (h 5).2 fifty_four_regions
  exact (by decide : ¬ 54 ≤ formula 5) bad

end OMA.S_oeis_a144841.Proof

open OMA.S_oeis_a144841.Proof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a144841.main) := by
  exact rejects_formula
