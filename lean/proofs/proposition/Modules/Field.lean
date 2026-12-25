import Mathlib
open Polynomial NumberField NumberField.InfinitePlace
namespace DomTrace

theorem real (p : ℚ[X]) (c : Nat.card p.Gal = 3) :
    Nonempty (p.SplittingField →+* ℝ) := by
  let K := p.SplittingField
  classical
  have : NumberField K := {}
  have : IsGalois ℚ K := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  have f : Module.finrank ℚ K = 3 := by
    rw [← IsGalois.card_aut_eq_finrank]
    exact c
  have g := card_add_two_mul_card_eq_rank K
  rw [f] at g
  obtain ⟨w,hw⟩ := Fintype.card_pos_iff.mp
    (show 0 < nrRealPlaces K by omega)
  exact ⟨embedding_of_isReal hw⟩

variable {K : Type} [Field K] [CharZero K]

lemma fixed [FiniteDimensional ℚ K] [IsGalois ℚ K] (x : K) (h : IsIntegral ℤ x)
    (hx : ∀ f : K ≃ₐ[ℚ] K, f x = x) : ∃ a : ℤ, x = a := by
  obtain ⟨q,rfl⟩ := IntermediateField.mem_bot.mp ((IsGalois.mem_bot_iff_fixed x).mpr hx)
  obtain ⟨a,rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp (isIntegral_algebraMap_iff.mp h)
  exact ⟨a, by simp⟩

lemma three {G : Type} [Group G] (c : Nat.card G = 3) :
    ∃ s : G, s ≠ 1 ∧ s^3 = 1 ∧ ∀ g : G, g = 1 ∨ g = s ∨ g = s*s := by
  classical
  have := Nat.finite_of_card_ne_zero (by omega : Nat.card G ≠ 0)
  let := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card] at c
  have := Fintype.one_lt_card_iff_nontrivial.mp (by omega : 1 < Fintype.card G)
  obtain ⟨s,hs⟩ := exists_ne (1:G)
  have p : s^3 = 1 := by rw [← c];exact pow_card_eq_one
  have ss : s*s ≠ 1 := by
    intro h
    rw [pow_succ,pow_two,h,one_mul] at p
    exact hs p
  have st : s ≠ s*s := by
    intro h
    exact hs (mul_left_cancel (show s*s=s*1 by rw [← h,mul_one]))
  have eq : ({1,s,s*s} : Finset G) = Finset.univ := by
    apply Finset.eq_univ_of_card
    simp [hs.symm,ss.symm,st,c]
  refine ⟨s,hs,p,fun g => ?_⟩
  have h : g ∈ ({1,s,s*s} : Finset G) := by rw [eq];simp
  simpa using h
end DomTrace
