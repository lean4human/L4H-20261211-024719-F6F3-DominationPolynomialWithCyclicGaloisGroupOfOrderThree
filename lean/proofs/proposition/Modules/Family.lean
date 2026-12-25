import Mathlib
import Target
open Finset Polynomial
namespace DomTrace
variable {V : Type} [Fintype V]

def hit (G : SimpleGraph V) (S : Finset V) :=
  ∀ v : V, v ∈ S ∨ ∃ u ∈ S, G.Adj v u

open Classical in
noncomputable def sets (G : SimpleGraph V) :=
  (univ : Finset V).powerset.filter (hit G)

@[simp] lemma mem_sets {G : SimpleGraph V} {S : Finset V} : S ∈ sets G ↔ hit G S := by
  classical
  simp [sets]

noncomputable def poly (R : Type) [CommRing R] (G : SimpleGraph V) : R[X] :=
  ∑ S ∈ sets G, X^S.card

lemma poly_map {R T : Type} [CommRing R] [CommRing T] (G : SimpleGraph V) (f : R →+* T) :
    (poly R G).map f = poly T G := by simp [poly,Polynomial.map_sum]

lemma poly_coeff (R : Type) [CommRing R] (G : SimpleGraph V) (i : ℕ) :
    (poly R G).coeff i = ((sets G).filter (fun S => S.card = i)).card := by
  simp [poly,finsetSum_coeff,coeff_X_pow,eq_comm]

lemma top_set (G : SimpleGraph V) : univ ∈ sets G := by
  exact mem_sets.mpr fun v => Or.inl (mem_univ v)

lemma deg (R : Type) [CommRing R] [Nontrivial R] (G : SimpleGraph V) :
    (poly R G).natDegree = Fintype.card V ∧ (poly R G).Monic := by
  have h : (poly R G).coeff (Fintype.card V) = 1 := by
    rw [poly_coeff]
    have e : ((sets G).filter fun S => S.card = Fintype.card V) = {univ} := by
      ext S
      rw [mem_filter,mem_singleton,card_eq_iff_eq_univ]
      exact and_iff_right_of_imp fun e => e.symm ▸ top_set G
    simp [e]
  have ub : (poly R G).natDegree ≤ Fintype.card V := by
    apply natDegree_sum_le_of_forall_le
    intro S _
    rw [natDegree_X_pow]
    exact card_le_univ _
  have eq := le_antisymm ub (le_natDegree_of_ne_zero (h ▸ one_ne_zero))
  exact ⟨eq,by rw [Monic,leadingCoeff,eq,h]⟩

lemma no_positive (G : SimpleGraph V) (x : ℝ) (hx : 0 < x) :
    0 < (poly ℝ G).eval x := by
  simp only [poly,eval_finsetSum,eval_pow,eval_X]
  exact sum_pos (fun _ _ => pow_pos hx _) ⟨_,top_set G⟩
end DomTrace
