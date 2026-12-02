import OMAStatements.S_arxiv_2007_01660

/-!
# Disproof of `arxiv-2007.01660` (Trivial-bundle embedding for Yang-Mills extensions)

Disproves `OMA.S_arxiv_2007_01660.main` by choosing `P = H = G = Ghat = V = Unit`,
`A = C = F = B = ℝ`, trivial `MulAction Unit ℝ`, `includeGauge = MonoidHom.id Unit`,
`vertical _ _ v = v`, and zero `curvature`, `pairing`, `integrate` (so `ymtAction = 0`).
On the full domain `d = full`, consider the two extensions `x0` and `x1` with identically zero
action, correction, and delta, and distinct singleton correction domains `{⟨0, trivial⟩}` and
`{⟨1, trivial⟩}`. Both satisfy `IsSum x0 x0 x0` and `IsSum x1 x1 x1`, which under the assumed
`AddCommGroup` structure compatible with `IsSum` forces `x0 + x0 = x0` and `x1 + x1 = x1`,
hence `x0 = 0 = x1`, contradicting `0 ≠ 1`.
-/

namespace OMA.D_arxiv_2007_01660

open Set
open OMA.S_arxiv_2007_01660

private local instance : MulAction Unit ℝ where
  smul _ a := a
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

private theorem disproof_main : ¬ (type_of% @OMA.S_arxiv_2007_01660.main) := by
  intro hmain
  let curv : ℝ → ℝ := fun _ => 0
  let pair : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ := 0
  let integ : ℝ →ₗ[ℝ] ℝ := 0
  let vert : ℝ → Unit → Unit → Unit := fun _ _ v => v
  have hne : {a : ℝ | ∀ (p : Unit) (v : Unit), vert a p v = v}.Nonempty :=
    ⟨0, fun _ _ => rfl⟩
  have hemb := hmain Unit ℝ ℝ Unit Unit Unit Unit ℝ ℝ
    (MonoidHom.id Unit) vert curv pair integ Function.injective_id hne
  rcases hemb with ⟨R, Γ, _, _, _, add, _, _, _, hsum, _⟩
  let d := full {a : ℝ | ∀ (p : Unit) (v : Unit), vert a p v = v} (fun (h : Unit) (a : ℝ) => h • a)
  letI : AddCommGroup (Extension (ymtAction curv pair integ) (fun (h : Unit) (a : ℝ) => h • a) d.val) :=
    add d
  let p0 : d.val := ⟨0, trivial⟩
  let p1 : d.val := ⟨1, trivial⟩
  let x0 : Extension (ymtAction curv pair integ) (fun (h : Unit) (a : ℝ) => h • a) d.val :=
    { correctionDomain := {p0}
      nonempty := ⟨p0, rfl⟩
      extendedAction := fun _ => 0
      gaugeInvariant := fun _ _ _ => rfl
      correction := fun _ => 0
      delta := fun _ => 0
      agrees := fun _ => by simp [ymtAction, pair, integ] }
  let x1 : Extension (ymtAction curv pair integ) (fun (h : Unit) (a : ℝ) => h • a) d.val :=
    { correctionDomain := {p1}
      nonempty := ⟨p1, rfl⟩
      extendedAction := fun _ => 0
      gaugeInvariant := fun _ _ _ => rfl
      correction := fun _ => 0
      delta := fun _ => 0
      agrees := fun _ => by simp [ymtAction, pair, integ] }
  have hs0 : IsSum x0 x0 x0 :=
    ⟨fun _ => by norm_num, fun _ => by simp, fun _ _ _ _ => by simp [x0]⟩
  have hs1 : IsSum x1 x1 x1 :=
    ⟨fun _ => by norm_num, fun _ => by simp, fun _ _ _ _ => by simp [x1]⟩
  have hadd0 : x0 + x0 = x0 := hsum d x0 x0 x0 hs0
  have hadd1 : x1 + x1 = x1 := hsum d x1 x1 x1 hs1
  have hz0 : x0 = 0 := add_left_cancel (hadd0.trans (add_zero x0).symm)
  have hz1 : x1 = 0 := add_left_cancel (hadd1.trans (add_zero x1).symm)
  have heq : x0 = x1 := hz0.trans hz1.symm
  have hdom : x0.correctionDomain = x1.correctionDomain := congrArg Extension.correctionDomain heq
  have hmem : p0 ∈ x1.correctionDomain := hdom ▸ (rfl : p0 ∈ ({p0} : Set d.val))
  have hp01 : p0 = p1 := hmem
  have h01 : (0 : ℝ) = 1 := congrArg Subtype.val hp01
  norm_num at h01

end OMA.D_arxiv_2007_01660

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2007_01660.main) :=
  OMA.D_arxiv_2007_01660.disproof_main
