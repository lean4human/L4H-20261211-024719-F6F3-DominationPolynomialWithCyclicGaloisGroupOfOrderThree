import Mathlib
open Polynomial
namespace DomTrace

noncomputable def moment (p : ℝ[X]) : ℝ :=
  (p.coeff 1)^2 - 2*p.coeff 2 - p.coeff 1

lemma coeff_one_mul (p q : ℝ[X]) :
    (p*q).coeff 1 = p.coeff 0*q.coeff 1 + p.coeff 1*q.coeff 0 := by
  rw [coeff_mul]
  rw [show Finset.HasAntidiagonal.antidiagonal 1 = ({(0,1),(1,0)} : Finset (ℕ × ℕ)) by decide]
  simp

lemma coeff_two_mul (p q : ℝ[X]) :
    (p*q).coeff 2 = p.coeff 0*q.coeff 2 + p.coeff 1*q.coeff 1 + p.coeff 2*q.coeff 0 := by
  rw [coeff_mul]
  rw [show Finset.HasAntidiagonal.antidiagonal 2 = ({(0,2),(1,1),(2,0)} : Finset (ℕ × ℕ)) by decide]
  simp [add_assoc]

lemma add_moment (p q : ℝ[X]) (hp : p.coeff 0 = 1) (hq : q.coeff 0 = 1) :
    moment (p*q) = moment p + moment q := by
  unfold moment
  rw [coeff_one_mul,coeff_two_mul,hp,hq]
  ring

lemma flip (x : ℝ) : (X - C x).reverse = 1 - C x * X := by
  ext n
  rw [coeff_reverse,natDegree_X_sub_C]
  cases n with
  | zero => rw [revAt_le (by omega)]; simp [coeff_one]
  | succ n =>
    cases n with
    | zero => rw [revAt_le (by omega)]; simp [coeff_one]
    | succ n => rw [revAt_eq_self_of_lt (by omega)]; simp [coeff_X,coeff_one]

lemma add_root (p : ℝ[X]) (hp : p.Monic) (x : ℝ) :
    moment ((X-C x)*p).reverse = x^2+x+moment p.reverse := by
  have h : p.reverse.coeff 0 = 1 := by
    rw [coeff_reverse,revAt_le (by omega),Nat.sub_zero]
    exact hp
  rw [reverse_mul_of_domain,flip,add_moment _ _ (by simp) h]
  congr 1
  simp [moment,coeff_one]
end DomTrace
