import OMAStatements.S_mo_441614

/-!
# Proof of mo-441614

For any category `C`, the category `Type w` has all small limits (hence all equalizers), so it is
idempotent complete via `isIdempotentComplete_iff_hasEqualizer_of_id_and_idempotent`. By
`functor_category_isIdempotentComplete`, the presheaf category `Cᵒᵖ ⥤ Type w` is idempotent
complete, and `Karoubi C` is idempotent complete directly by its Mathlib instance.
-/

open CategoryTheory CategoryTheory.Idempotents

universe u v w

private lemma isIdempotentComplete_presheaf (C : Type u) [Category.{v} C] :
    IsIdempotentComplete (Cᵒᵖ ⥤ Type w) := by
  have : IsIdempotentComplete (Type w) :=
    (isIdempotentComplete_iff_hasEqualizer_of_id_and_idempotent (Type w)).mpr
      fun _ _ _ => inferInstance
  infer_instance

theorem OMA.solution : type_of% @OMA.S_mo_441614.main :=
  fun C _ => ⟨isIdempotentComplete_presheaf C, inferInstance⟩
