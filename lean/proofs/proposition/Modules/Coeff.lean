import Leaves
import RealSum
open Finset Polynomial
namespace DomTrace
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

lemma live_sub (S : Finset V) (h : hit G Sᶜ) : S ⊆ live G := by
  classical
  intro v hv
  obtain z|⟨u,_,e⟩ := h v
  · exact (mem_compl.mp z hv).elim
  exact mem_filter.mpr ⟨mem_univ _,u,e⟩

open Classical in
noncomputable def good (k : ℕ) :=
  ((live G).powersetCard k).filter fun T => hit G Tᶜ

lemma reverse_coeff (k : ℕ) : (poly ℝ G).reverse.coeff k = (good G k).card := by
  classical
  rw [coeff_reverse,(deg ℝ G).1,poly_coeff]
  congr 1
  refine card_bij' (fun s _ => sᶜ) (fun t _ => tᶜ) ?_ ?_ ?_ ?_
  · intro s hs
    obtain ⟨e,h⟩ := mem_filter.mp hs
    have y : hit G sᶜᶜ := by simpa using (mem_sets.mp e)
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨live_sub G sᶜ y,?_⟩,y⟩
    have := card_le_univ s
    rw [card_compl]
    by_cases u : k ≤ Fintype.card V
    · rw [revAt_le u] at h; omega
    rw [revAt_eq_self_of_lt (by omega)] at h
    omega
  · intro t ht
    obtain ⟨e,g⟩ := mem_filter.mp ht
    obtain ⟨_,rfl⟩ := mem_powersetCard.mp e
    exact mem_filter.mpr ⟨mem_sets.mpr g, by rw [card_compl,revAt_le (card_le_univ _)]⟩
  · intro s _;exact compl_compl _
  · intro t _;exact compl_compl _

lemma one : good G 1 = (live G).powersetCard 1 := by
  classical
  refine filter_true_of_mem ?_
  intro S h
  obtain ⟨ss,k⟩ := mem_powersetCard.mp h
  obtain ⟨x,rfl⟩ := card_eq_one.mp k
  obtain ⟨y,hy⟩ := (mem_filter.mp (ss (mem_singleton_self x))).2
  intro v
  by_cases e : v=x
  · subst v
    exact Or.inr ⟨y,mem_compl.mpr (by simpa using hy.ne.symm),hy⟩
  exact Or.inl (by simpa using e)

theorem graph_moment : moment (poly ℝ G).reverse = 2*(bad G).card := by
  classical
  unfold moment
  rw [reverse_coeff,reverse_coeff,one,card_powersetCard,Nat.choose_one_right]
  have h : (good G 2).card + (bad G).card = (live G).card.choose 2 := by
    unfold good bad
    rw [card_filter_add_card_filter_not,card_powersetCard]
  have z : 2*((good G 2).card + (bad G).card)+(live G).card = (live G).card^2 := by
    rw [h,Nat.choose_two_right]
    have k : 2 ∣ (live G).card * ((live G).card-1) := by
      rcases Nat.even_or_odd (live G).card with e|e
      · exact dvd_mul_of_dvd_left e.two_dvd _
      obtain ⟨v,q⟩ := e
      rw [q,Nat.add_sub_cancel]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    rw [Nat.mul_div_cancel' k,pow_two,Nat.mul_sub,Nat.mul_one,Nat.sub_add_cancel
      (Nat.le_mul_self _)]
  have y : 2*((good G 2).card + ((bad G).card:ℝ))+(live G).card = ((live G).card:ℝ)^2 :=
    by exact_mod_cast z
  linarith
end DomTrace
