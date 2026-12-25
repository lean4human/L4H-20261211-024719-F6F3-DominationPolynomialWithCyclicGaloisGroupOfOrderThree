import Family
open Finset Polynomial
namespace DomTrace
variable {V : Type} [Fintype V] (G : SimpleGraph V)
open Classical in
noncomputable def far (S : Finset V) :=
  univ.filter fun v => ¬ (v ∈ S ∨ ∃ u ∈ S, G.Adj v u)

lemma far_sym (S T : Finset V) : T ⊆ far G S ↔ S ⊆ far G T := by
  classical
  suffices h : ∀ A B, B ⊆ far G A → A ⊆ far G B from ⟨h S T,h T S⟩
  intro A B h a ha
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  rintro (b|⟨v,hv,e⟩)
  · exact (mem_filter.mp (h b)).2 (.inl ha)
  exact (mem_filter.mp (h hv)).2 (.inr ⟨a,ha,e.symm⟩)

lemma far_zero (S : Finset V) : far G S = ∅ ↔ hit G S := by
  classical
  simp [far,Finset.ext_iff,hit]
  grind

lemma parity : (sets G).card % 2 = 1 := by
  classical
  let F := (univ : Finset V).powerset
  let f (p : Finset V × Finset V) : ZMod 2 := if p.2 ⊆ far G p.1 then 1 else 0
  have main : ∑ p ∈ F ×ˢ F, f p = 1 := by
    let z : Finset V × Finset V := (∅,∅)
    have hz : z ∈ F ×ˢ F := by simp [F,z]
    rw [← add_sum_erase _ f hz]
    have e : f z = 1 := by simp [f,z]
    rw [e]
    apply add_eq_left.mpr
    apply sum_involution (fun p _ => p.swap)
    · rintro ⟨S,T⟩ _
      simp only [f,Prod.swap,far_sym G S T]
      split <;> decide
    · rintro ⟨S,T⟩ h hf g
      have st : T = S := congrArg Prod.fst g
      subst T
      have u : S ⊆ far G S := by
        by_contra n
        exact hf (ite_eq_right n)
      have es : S = ∅ := eq_empty_iff_forall_notMem.mpr fun a ha =>
        (mem_filter.mp (u ha)).2 (.inl ha)
      exact (mem_erase.mp h).1 (by rw [es])
    · intros; rfl
    · rintro ⟨S,T⟩ h
      simp [z,F,ne_eq] at h ⊢
      tauto
  have row (S : Finset V) : ∑ T ∈ F, f (S,T) = if hit G S then 1 else 0 := by
    have e : F.filter (fun T => T ⊆ far G S) = (far G S).powerset := by
      ext; simp [F]
    simp only [f,← sum_filter,e,sum_const,nsmul_eq_mul,mul_one,card_powerset,Nat.cast_pow]
    rw [show ((2:ℕ):ZMod 2) = 0 by decide]
    split
    · rename_i h
      rw [(far_zero G S).mpr h,card_empty,pow_zero]
    · rename_i h
      exact zero_pow (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr ((far_zero G S).not.mpr h)))
  rw [sum_product] at main
  simp_rw [row] at main
  have e : ((sets G).card : ZMod 2) = 1 := by
    simpa only [← sum_filter,sum_const,nsmul_eq_mul,mul_one,sets,F] using main
  simpa [show ZMod.val (1 : ZMod 2) = 1 by decide] using congrArg ZMod.val e
end DomTrace
