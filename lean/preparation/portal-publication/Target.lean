import Mathlib

def wishpool_target_prop : Prop := by
  classical
  exact ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
    let p : Polynomial ℚ :=
      Finset.sum ((Finset.univ : Finset (Fin n)).powerset) (fun S =>
        if (∀ v : Fin n, v ∈ S ∨ ∃ u ∈ S, G.Adj v u) then
          Polynomial.X ^ S.card
        else 0)
    Nat.card p.Gal = 3 ∧ IsCyclic p.Gal
