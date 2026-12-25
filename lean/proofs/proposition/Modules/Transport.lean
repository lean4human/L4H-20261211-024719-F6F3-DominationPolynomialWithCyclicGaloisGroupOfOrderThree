import Family
open Polynomial
namespace DomTrace
variable {V K : Type} [Fintype V] [Field K] [CharZero K] (G : SimpleGraph V)
omit [CharZero K] in
lemma move (h : (poly K G).Splits) {L : Type} [Field L] (E : K →+* L) :
    (poly K G).roots.map E = (poly L G).roots := by
  rw [roots_map_of_injective_of_card_eq_natDegree E.injective (splits_iff_card_roots.mp h),poly_map]

omit [CharZero K] in
lemma integral {x : K} (h : x ∈ (poly K G).roots) : IsIntegral ℤ x := by
  refine ⟨poly ℤ G,(deg ℤ G).2,?_⟩
  rw [eval₂_eq_eval_map,poly_map]
  exact (mem_roots (deg K G).2.ne_zero).mp h

lemma permute (h : (poly K G).Splits) (σ : K ≃ₐ[ℚ] K) :
    (poly K G).roots.map σ = (poly K G).roots :=
  move G h σ.toRingEquiv.toRingHom

lemma npos (h : (poly K G).Splits) (E : K →+* ℝ) {x : K}
    (hx : x ∈ (poly K G).roots) (σ : K ≃ₐ[ℚ] K) : E (σ x) ≤ 0 := by
  have u : σ x ∈ (poly K G).roots := by
    have m := Multiset.mem_map_of_mem σ hx
    rwa [permute G h] at m
  have m := Multiset.mem_map_of_mem E u
  rw [move G h] at m
  by_contra! f
  exact (no_positive G _ f).ne' ((mem_roots (deg ℝ G).2.ne_zero).mp m)

omit [CharZero K] in
lemma moved (σ : (poly ℚ G).Gal) (h : σ ≠ 1) :
    ∃ x ∈ (poly (poly ℚ G).SplittingField G).roots, σ x ≠ x := by
  classical
  by_contra! f
  apply h
  apply Polynomial.Gal.ext
  intro x hx
  apply f
  rw [← poly_map G (algebraMap ℚ (poly ℚ G).SplittingField)]
  exact (mem_rootSet.mp hx).2 |> fun e =>
    (mem_roots ((deg ℚ G).2.map _).ne_zero).mpr (by rw [IsRoot,eval_map_algebraMap];exact e)

lemma sum_triple {A : Type} (s : Multiset A) (f g h : A → ℝ)
    (pos : ∀ x ∈ s, 0 ≤ f x + g x + h x)
    (has : ∃ x ∈ s, 0 < f x + g x + h x) :
    0 < (s.map f).sum + (s.map g).sum + (s.map h).sum := by
  have eq : (s.map (fun x => f x+g x+h x)).sum =
      (s.map f).sum + (s.map g).sum + (s.map h).sum := by
    clear pos has
    induction s using Multiset.induction_on with
    | empty => simp
    | cons x s ih => simp only [Multiset.map_cons,Multiset.sum_cons,ih];ring
  rw [← eq]
  obtain ⟨x,hx,hp⟩ := has
  refine hp.trans_le (Multiset.single_le_sum ?_ _ (Multiset.mem_map_of_mem _ hx))
  intro v hv
  obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp hv
  exact pos y hy
end DomTrace
