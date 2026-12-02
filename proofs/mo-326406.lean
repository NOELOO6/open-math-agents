import OMAStatements.S_mo_326406

open DihedralGroup

theorem OMA.solution : type_of% @OMA.S_mo_326406.main := by
  refine ⟨DihedralGroup 4 × DihedralGroup 1, inferInstance, inferInstance, inferInstance, ?_⟩
  let D : Finset (DihedralGroup 4 × DihedralGroup 1) :=
    {(r 0, r 0), (r 0, sr 0), (sr 0, r 0), (sr 1, r 0), (sr 2, r 0), (sr 3, sr 0)}
  refine ⟨D, 2, by decide, ?_, by decide, ?_, by decide, ?_⟩
  · simp [Fintype.card_prod, DihedralGroup.card]
  · rintro ⟨a | a, b | b⟩ hg <;> fin_cases a <;> fin_cases b <;>
      first
      | exact absurd rfl hg
      | decide
  · exact ⟨(r 1, r 0), (sr 0, r 0), by decide⟩
