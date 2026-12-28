import Target
import Contradiction
open DomTrace Polynomial

open Classical in
lemma DomTrace.frozen (n : ℕ) (G : SimpleGraph (Fin n)) :
    poly ℚ G =
      Finset.sum ((Finset.univ : Finset (Fin n)).powerset) (fun S =>
        if (∀ v : Fin n, v ∈ S ∨ ∃ u ∈ S, G.Adj v u) then
          (Polynomial.X : Polynomial ℚ) ^ S.card
        else 0) := by
  unfold poly sets
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro S _
  by_cases e : hit G S
  · rw [ite_eq_left e]
    unfold hit at e
    rw [ite_eq_left e]
  rw [ite_eq_right e]
  unfold hit at e
  rw [ite_eq_right e]

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  classical
  unfold wishpool_target_prop
  rintro ⟨n,G,h⟩
  have e := impossible G
  rw [frozen n G] at e
  exact e h.1
