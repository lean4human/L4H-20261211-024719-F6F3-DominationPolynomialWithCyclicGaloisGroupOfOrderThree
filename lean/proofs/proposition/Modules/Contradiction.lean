import Bound
import Transport
import TripleSum
open Polynomial
namespace DomTrace
variable {V : Type} [Fintype V] (G : SimpleGraph V)

theorem lower {K : Type} [Field K] [CharZero K] [FiniteDimensional ℚ K] [IsGalois ℚ K]
    (E : K →+* ℝ) (h : (poly K G).Splits)
    (s : K ≃ₐ[ℚ] K) (pow : s^3 = 1)
    (gen : ∀ g : K ≃ₐ[ℚ] K, g = 1 ∨ g = s ∨ g = s*s)
    (non : ∃ x ∈ (poly K G).roots, s x ≠ x) :
    0 < ((poly ℝ G).roots.map cost).sum := by
  let r := (poly K G).roots
  let f (x : K) := term (E x)
  have cyc (x : K) : s (s (s x)) = x := by
    have p : s*(s*s) = 1 := by rw [← pow_two,← pow_succ',pow]
    exact DFunLike.congr_fun p x
  have o (x : K) (hx : x ∈ r) :=
    orbit s E cyc gen x (integral G hx) (npos G h E hx) (not_one G hx)
  obtain ⟨x,hx,ne⟩ := non
  have a := sum_triple r f (f ∘ s) (f ∘ (s*s : K ≃ₐ[ℚ] K))
    (fun y hy => (o y hy).1) ⟨x,hx,(o x hx).2 ne⟩
  rw [← Multiset.map_map (g := f) (f := (⇑s)),← Multiset.map_map (g := f) (f := (⇑(s*s)))] at a
  have z (u : K ≃ₐ[ℚ] K) : r.map u = r := permute G h u
  rw [z,z] at a
  rw [← move G h E,Multiset.map_map]
  exact (show 0 < (r.map f).sum by linarith)

theorem impossible : Nat.card (poly ℚ G).Gal ≠ 3 := by
  intro c
  let p := poly ℚ G
  let K := p.SplittingField
  have : IsGalois ℚ K := isGalois_iff.mpr ⟨inferInstance,inferInstance⟩
  obtain ⟨E⟩ := real p c
  have sp : (poly K G).Splits := by
    rw [← poly_map G (algebraMap ℚ K)]
    exact SplittingField.splits p
  have hs : (poly ℝ G).Splits := by rw [← poly_map G E]; exact sp.map E
  obtain ⟨s,h,pow,gen⟩ := three (G := K ≃ₐ[ℚ] K) c
  exact (upper G hs).not_gt (lower G E sp s pow gen (moved G s h))

end DomTrace
