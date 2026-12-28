import Coeff
import RootSum
import Parity
open Polynomial Finset
namespace DomTrace
variable {V : Type} [Fintype V] (G : SimpleGraph V)

lemma upper (h : (poly ℝ G).Splits) : ((poly ℝ G).roots.map cost).sum ≤ 0 := by
  classical
  obtain ⟨S,hS,k⟩ := remove G
  have u : (poly ℝ G).natTrailingDegree ≤ S.card := by
    apply natTrailingDegree_le_of_ne_zero
    rw [poly_coeff]
    exact_mod_cast (show ((sets G).filter (fun T => T.card = S.card)).card ≠ 0 from
      card_ne_zero.mpr ⟨S,mem_filter.mpr ⟨hS,rfl⟩⟩)
  rw [total_cost _ (deg ℝ G).2 h, graph_moment, (deg ℝ G).1,← k]
  push_cast
  have e : ((poly ℝ G).natTrailingDegree:ℝ) ≤ S.card := by exact_mod_cast u
  linarith

lemma not_one {K : Type} [Field K] [CharZero K] {x : K}
    (h : x ∈ (poly K G).roots) : x ≠ -1 := by
  intro e
  subst x
  have ev := (mem_roots (deg K G).2.ne_zero).mp h
  have z : (poly ℤ G).eval (-1) = 0 := by
    apply FaithfulSMul.algebraMap_injective ℤ K
    rw [map_zero,← eval_map_apply,poly_map,map_neg,map_one]
    exact ev
  have u := congrArg (algebraMap ℤ (ZMod 2)) z
  rw [← eval_map_apply,poly_map,map_neg,map_one,map_zero,show (-1:ZMod 2)=1 by decide] at u
  simp only [poly,eval_finsetSum,eval_pow,eval_X,one_pow,sum_const,nsmul_eq_mul,mul_one] at u
  have r := congrArg ZMod.val u
  simp only [ZMod.val_natCast,ZMod.val_zero,parity] at r
  contradiction
end DomTrace
