import Field
import Trace
open Polynomial
namespace DomTrace
variable {K : Type} [Field K] [CharZero K] [FiniteDimensional ℚ K] [IsGalois ℚ K]
  (s : K ≃ₐ[ℚ] K) (E : K →+* ℝ)

noncomputable def term (x : ℝ) : ℝ := if x = 0 then 0 else x^2+x-2

lemma orbit (cyc : ∀ x, s (s (s x)) = x)
    (gen : ∀ g : K ≃ₐ[ℚ] K, g = 1 ∨ g = s ∨ g = s*s)
    (x : K) (h : IsIntegral ℤ x)
    (le : ∀ g : K ≃ₐ[ℚ] K, E (g x) ≤ 0) (ex : x ≠ -1) :
    0 ≤ term (E x) + term (E (s x)) + term (E (s (s x))) ∧
    (s x ≠ x → 0 < term (E x) + term (E (s x)) + term (E (s (s x)))) := by
  have fix (u : K) (i : IsIntegral ℤ u) (f : s u = u) : ∃ a : ℤ, E u = a := by
    obtain ⟨a,rfl⟩ := fixed u i (by
      intro g
      rcases gen g with rfl|rfl|rfl
      · rfl
      · exact f
      · exact (congrArg s f).trans f)
    exact ⟨a,by simp⟩
  have l : E x ≤ 0 := le 1
  by_cases b : s x = x
  · obtain ⟨a,ea⟩ := fix x h b
    have az : a ≤ 0 := by exact_mod_cast (ea ▸ l : (a:ℝ) ≤ 0)
    have an : a ≠ -1 := by
      rintro rfl
      exact ex (E.injective (by simpa using ea))
    rw [b,b,ea]
    refine ⟨?_,fun n => (n rfl).elim⟩
    by_cases ae : a = 0
    · simp [term,ae]
    have al : (a:ℝ) ≤ -2 := by exact_mod_cast (show a ≤ -2 by omega)
    simp only [term,Int.cast_eq_zero,ae,ite_false]
    nlinarith
  have y := h.map (s.toAlgHom.restrictScalars ℤ)
  change IsIntegral ℤ (s x) at y
  have z := y.map (s.toAlgHom.restrictScalars ℤ)
  change IsIntegral ℤ (s (s x)) at z
  obtain ⟨t,ht⟩ := fix (-(x+s x+s (s x))) ((h.add y).add z).neg (by
    simp only [map_neg,map_add,cyc]; ring)
  obtain ⟨u,hu⟩ := fix (x*s x+s x*s (s x)+s (s x)*x)
    (((h.mul y).add (y.mul z)).add (z.mul h)) (by simp only [map_add,map_mul,cyc];ring)
  obtain ⟨v,hv⟩ := fix (-(x*s x*s (s x))) ((h.mul y).mul z).neg
    (by simp only [map_neg,map_mul,cyc];ring)
  have neq (g : K ≃ₐ[ℚ] K) (r : ℚ) : E (g x) ≠ r := by
    intro e
    have w : x = algebraMap ℚ K r := g.injective (E.injective (by simpa using e))
    exact b (by rw [w];simp)
  have nz (g : K ≃ₐ[ℚ] K) : E (g x) ≠ 0 := by simpa using neq g 0
  have pos (g : K ≃ₐ[ℚ] K) : 0 < -E (g x) := neg_pos.mpr (lt_of_le_of_ne (le g) (nz g))
  have one (g : K ≃ₐ[ℚ] K) : -E (g x) ≠ 1 := by
    intro e;exact neq g (-1) (by push_cast;linarith)
  have two (g : K ≃ₐ[ℚ] K) : -E (g x) ≠ 2 := by
    intro e;exact neq g (-2) (by push_cast;linarith)
  have a : x ≠ s (s x) := fun e => b ((congrArg s e).trans (cyc x))
  have q := strict _ _ _ t u v (pos 1) (pos s) (pos (s*s))
    (neg_injective.ne (E.injective.ne (Ne.symm b))) (neg_injective.ne (E.injective.ne a))
    (neg_injective.ne (E.injective.ne (s.injective.ne (Ne.symm b))))
    (one 1) (one s) (one (s*s)) (two 1) (two s) (two (s*s))
    (by rw [← ht];simp;ring) (by rw [← hu];simp) (by rw [← hv];simp)
  have k : 0 < term (E x) + term (E (s x)) + term (E (s (s x))) := by
    have n1 : E x ≠ 0 := nz 1
    have n2 : E (s (s x)) ≠ 0 := nz (s*s)
    simp only [term,n1,nz s,n2,ite_false]
    change 0 < (-E x)^2+(-E (s x))^2+(-E (s (s x)))^2 -
      (-E x + -E (s x) + -E (s (s x))) - 6 at q
    linarith
  exact ⟨k.le,fun _ => k⟩
end DomTrace
