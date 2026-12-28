import Mathlib
namespace DomTrace

theorem strict (x y z : ℝ) (t u v : ℤ)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (x1 : x ≠ 1) (y1 : y ≠ 1) (z1 : z ≠ 1)
    (x2 : x ≠ 2) (y2 : y ≠ 2) (z2 : z ≠ 2)
    (ht : x+y+z = t) (hu : x*y+y*z+z*x = u) (hv : x*y*z = v) :
    0 < x^2+y^2+z^2 - (x+y+z) - 6 := by
  have var : 3*(u:ℝ) < t^2 := by
    rw [← hu,← ht]
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr xy),sq_nonneg (x-z),sq_nonneg (y-z)]
  have tr : 0 < (t:ℝ) := by rw [← ht]; positivity
  have sum : x^2+y^2+z^2 = (t:ℝ)^2-2*u := by rw [← ht,← hu];ring
  rw [sum,ht]
  by_cases hi : 6 ≤ (t:ℝ)
  · nlinarith
  have disc : (0:ℝ) < t^2*u^2 - 4*u^3 - 4*t^3*v - 27*v^2 + 18*t*u*v := by
    rw [← ht,← hu,← hv]
    convert sq_pos_of_ne_zero (mul_ne_zero
      (mul_ne_zero (sub_ne_zero.mpr xy) (sub_ne_zero.mpr xz)) (sub_ne_zero.mpr yz)) using 1
    ring
  have avoid : (1:ℝ)-t+u-v ≠ 0 := by
    rw [← ht,← hu,← hv]
    convert mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr x1.symm)
      (sub_ne_zero.mpr y1.symm)) (sub_ne_zero.mpr z1.symm) using 1
    ring
  have a : 0 < t := by exact_mod_cast tr
  have b : t < 6 := by exact_mod_cast lt_of_not_ge hi
  have c : 0 < u := by exact_mod_cast (show 0 < (u:ℝ) by rw [← hu]; positivity)
  have d : 3*u < t^2 := by exact_mod_cast var
  have e : 0 < v := by exact_mod_cast (show 0 < (v:ℝ) by rw [← hv]; positivity)
  have f : 0 < t^2*u^2 - 4*u^3 - 4*t^3*v - 27*v^2 + 18*t*u*v := by exact_mod_cast disc
  have g : 1-t+u-v ≠ 0 := by exact_mod_cast avoid
  suffices 0 < t^2-2*u-t-6 by exact_mod_cast this
  have avoid2 : (8:ℝ)-4*t+2*u-v ≠ 0 := by
    rw [← ht,← hu,← hv]
    convert mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr x2.symm)
      (sub_ne_zero.mpr y2.symm)) (sub_ne_zero.mpr z2.symm) using 1
    ring
  have g2 : 8-4*t+2*u-v ≠ 0 := by exact_mod_cast avoid2
  clear * - a b c d e f g g2
  have h : u ≤ 8 := by nlinarith
  interval_cases t <;> interval_cases u <;> norm_num at * <;> try nlinarith
  all_goals
    have cap : v ≤ 6 := by by_contra! bad; nlinarith
    interval_cases v <;> norm_num at *
end DomTrace
