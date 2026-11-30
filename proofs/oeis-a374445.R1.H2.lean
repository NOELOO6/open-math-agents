import OMAReductions.R_oeis_a374445_R1

/-! A bounded set of candidates cannot contain infinitely many distinct greedy choices.
This proves the support-propagation step of the A374445 reduction. -/
open Finset Nat OMA.S_oeis_a374445
namespace PrimorialWalk

theorem hit {S : Finset ℕ} (h : (fun S : Finset ℕ => ∀ N, ∃ n ≥ N, (((terms n).headD 0)).primeFactors = S) S) {x : ℕ} (hx : 0 < x)
    (he : (fun (S T : Finset ℕ) => Disjoint S T ∧ ∃ k, S ∪ T = primesLE k) S x.primeFactors) : ∃ n, ((terms n).headD 0) = x := by
  by_contra! hmiss
  obtain ⟨N,hN⟩ := b_escape x
  obtain ⟨n,hn,hs⟩ := h N
  rw [←hs] at he
  obtain ⟨hc,hr⟩ := (edge_iff hx (b_pos n)).mp (edge_symm he)
  have hcan : (fun (l : List ℕ) (x : ℕ) => 0 < x ∧ x ∉ l ∧ x.Coprime (l.headD 0) ∧ IsPrimorial (rad (x * l.headD 0))) (terms n) x := ⟨hx,fun hmem => by
    obtain ⟨j,_,hj⟩ := mem_terms.mp hmem
    exact hmiss j hj,hc,hr⟩
  have hu := (b_step n).2 hcan
  have hl := hN (n+1) (by omega)
  omega

end PrimorialWalk

theorem OMA.solution : OMA.R_oeis_a374445_R1.H2 := by
  intro S hS x hx he
  exact PrimorialWalk.hit hS hx he
