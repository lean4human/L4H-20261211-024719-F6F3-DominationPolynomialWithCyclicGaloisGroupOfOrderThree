import RealSum
open Polynomial
namespace DomTrace

noncomputable def cost (x : ℝ) : ℝ := if x = 0 then 0 else x^2+x-2

lemma sum_cost (s : Multiset ℝ) :
    (s.map cost).sum =
    moment (s.map (fun x => X-C x)).prod.reverse -
      2*((s.card:ℝ) - (s.count 0:ℝ)) := by
  induction s using Multiset.induction_on with
  | empty => simp only [Multiset.map_zero, Multiset.sum_zero,Multiset.prod_zero, Multiset.card_zero, Multiset.count_zero]; norm_num [moment, coeff_reverse, revAt_eq_self_of_lt, coeff_one]
  | cons x s ih =>
    have m : (s.map fun x => X-C x).prod.Monic :=
      monic_multiset_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
    rw [Multiset.map_cons,Multiset.sum_cons,ih,Multiset.map_cons,Multiset.prod_cons,
      add_root _ m,Multiset.card_cons,Multiset.count_cons]
    by_cases e : x = 0
    · subst x; simp [cost]
    simp [cost,e,Ne.symm e];ring

lemma total_cost (p : ℝ[X]) (hp : p.Monic) (hs : p.Splits) :
    (p.roots.map cost).sum =
    moment p.reverse - 2*((p.natDegree:ℝ)-(p.natTrailingDegree:ℝ)) := by
  rw [sum_cost,← hs.eq_prod_roots_of_monic hp,splits_iff_card_roots.mp hs,count_roots,
    rootMultiplicity_eq_natTrailingDegree]
  simp
end DomTrace
