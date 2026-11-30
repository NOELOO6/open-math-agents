import OMAReductions.R_mo_440308_R1
open Filter Set Topology


namespace GaussianModes

/-- A finite set of local maxima implies that every local maximum is strict. -/
theorem strict_of_finite {X : Type*} [TopologicalSpace X] [T1Space X]
    (f : X → ℝ) (hf : {z | IsLocalMax f z}.Finite) {y : X} (hy : IsLocalMax f y) :
    ∀ᶠ z in 𝓝[≠] y, f z < f y := by
  have h : ∀ᶠ z in 𝓝 y, f z ≤ f y := hy
  let T := {z | IsLocalMax f z} \ {y}
  have hc : IsClosed T := (hf.diff (t:={y})).isClosed
  have out : Tᶜ ∈ 𝓝 y := hc.isOpen_compl.mem_nhds (by simp [T])
  filter_upwards [h.filter_mono nhdsWithin_le_nhds,
    h.eventually_nhds.filter_mono nhdsWithin_le_nhds,
    (show ∀ᶠ z in 𝓝 y, z ∈ Tᶜ from out).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin (a:=y) (s:={y}ᶜ)] with z hz hz' hne hzy
  exact lt_of_le_of_ne hz (by
    intro eq
    have hzmax : IsLocalMax f z := by change ∀ᶠ w in 𝓝 z, f w ≤ f z; rw [eq]; exact hz'
    exact hne ⟨hzmax,hzy⟩)
end GaussianModes


theorem OMA.solution : OMA.R_mo_440308_R1.H2 := by
  intro X _ _ f h y hy
  exact GaussianModes.strict_of_finite f h hy
