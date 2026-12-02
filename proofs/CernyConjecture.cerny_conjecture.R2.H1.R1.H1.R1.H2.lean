import OMAReductions.R_CernyConjecture_cerny_conjecture_R2_H1_R1_H1_R1

/-!
# Averaging identity for Eulerian automata (`CernyConjecture.cerny_conjecture.R2.H1.R1.H1.R1.H2`)

For any finite DFA `M` in which every state has in-degree `|α|`, summing the preimage size
`|S w⁻¹|` over all `|α|^m` words `w` of length `m` equals `|α|^m * |S|`.

The proof proceeds by induction on `m`, splitting each word of length `m + 1` into its first
letter `a : α` and tail `w : Fin m → α` and applying the one-step double-counting identity
`∑ a : α, |{q // M.step q a ∈ T}| = |α| * |T|`.
-/

theorem OMA.solution : OMA.R_CernyConjecture_cerny_conjecture_R2_H1_R1_H1_R1.H2 := by
  intro α σ _ _ M heul m
  classical
  have hstep : ∀ T : Set σ,
      ∑ a : α, Nat.card {q : σ // M.step q a ∈ T} = Fintype.card α * Nat.card T := by
    intro T
    simp only [Nat.card_eq_fintype_card]
    have heul' : ∀ q : σ, Fintype.card {t : σ × α // M.step t.1 t.2 = q} = Fintype.card α := by
      intro q
      simpa only [Nat.card_eq_fintype_card] using heul q
    let e1 : (Σ a : α, {q : σ // M.step q a ∈ T}) ≃ {t : σ × α // M.step t.1 t.2 ∈ T} :=
      { toFun := fun ⟨a, ⟨q, h⟩⟩ => ⟨(q, a), h⟩
        invFun := fun ⟨⟨q, a⟩, h⟩ => ⟨a, ⟨q, h⟩⟩
        left_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
    let e2 : (Σ q : {q : σ // q ∈ T}, {t : σ × α // M.step t.1 t.2 = q.1}) ≃
        {t : σ × α // M.step t.1 t.2 ∈ T} :=
      { toFun := fun ⟨⟨_, hq⟩, ⟨t, ht⟩⟩ => ⟨t, ht.symm ▸ hq⟩
        invFun := fun ⟨t, ht⟩ => ⟨⟨M.step t.1 t.2, ht⟩, ⟨t, rfl⟩⟩
        left_inv := fun ⟨⟨q, hq⟩, ⟨t, ht⟩⟩ => by cases ht; rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    calc
      ∑ a : α, Fintype.card {q : σ // M.step q a ∈ T}
          = Fintype.card (Σ a : α, {q : σ // M.step q a ∈ T}) := (Fintype.card_sigma).symm
      _ = Fintype.card {t : σ × α // M.step t.1 t.2 ∈ T} := Fintype.card_congr e1
      _ = Fintype.card (Σ q : {q : σ // q ∈ T}, {t : σ × α // M.step t.1 t.2 = q.1}) :=
            (Fintype.card_congr e2).symm
      _ = ∑ q : {q : σ // q ∈ T}, Fintype.card {t : σ × α // M.step t.1 t.2 = q.1} :=
            Fintype.card_sigma
      _ = ∑ _q : {q : σ // q ∈ T}, Fintype.card α :=
            Finset.sum_congr rfl fun q _ => heul' q.1
      _ = Fintype.card α * Fintype.card {q : σ // q ∈ T} := by
            simp [Finset.sum_const, Finset.card_univ, mul_comm]
  induction m with
  | zero =>
    intro S
    rw [pow_zero, one_mul]
    have huniq : ∀ v : Fin 0 → α, v = Fin.elim0 := fun v => funext fun i => i.elim0
    rw [Fintype.sum_eq_single Fin.elim0 (fun v hv => absurd (huniq v) hv)]
    rfl
  | succ m ih =>
    intro S
    let e : α × (Fin m → α) ≃ (Fin (m + 1) → α) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun v => (v 0, fun i => v i.succ)
        left_inv := fun ⟨a, w⟩ => by
          ext
          · rfl
          · rfl
        right_inv := fun v => by
          funext i
          exact Fin.cases rfl (fun _ => rfl) i }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type_right]
    have hinner (w : Fin m → α) :
        ∑ a : α, Nat.card {q : σ // M.evalFrom q (List.ofFn (e (a, w))) ∈ S} =
          Fintype.card α * Nat.card {q : σ // M.evalFrom q (List.ofFn w) ∈ S} := by
      have hterm (a : α) :
          Nat.card {q : σ // M.evalFrom q (List.ofFn (e (a, w))) ∈ S} =
            Nat.card {q : σ // M.step q a ∈ {q' : σ | M.evalFrom q' (List.ofFn w) ∈ S}} := by
        have hlist : List.ofFn (e (a, w)) = a :: List.ofFn w := List.ofFn_succ
        simp only [hlist, Set.mem_ofPred_eq]
        rfl
      simp_rw [hterm]
      exact hstep {q' : σ | M.evalFrom q' (List.ofFn w) ∈ S}
    simp_rw [hinner, ← Finset.mul_sum, ih S, pow_succ', mul_assoc]
