import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic

/-! Formal algebra for the normalized moment comparison. -/
namespace CircuitArray

open PowerSeries
open scoped PowerSeries

section
variable {R : Type*} [CommRing R]

def momentEquation (M : PowerSeries R) : Prop :=
  (1 - C R 16 * X) * (M + C R 3 * X * M^2) = 1

private def geom16 : PowerSeries R := PowerSeries.mk (fun n => (16 : R)^n)

private theorem geom16_mul :
    (1-C R 16 * X) * (geom16 : PowerSeries R) = 1 := by
  ext n
  cases n with
  | zero =>
    simp [geom16, coeff_zero_eq_constantCoeff_apply]
  | succ n =>
    simp [sub_mul, mul_assoc, geom16, pow_succ', coeff_one]

theorem momentEquation_rearrange (M : PowerSeries R) (h : momentEquation M) :
    M + C R 3 * X * M^2 = geom16 := by
  unfold momentEquation at h
  calc
    _ = ((1-C R 16*X) * geom16) * (M + C R 3*X*M^2) := by rw [geom16_mul, one_mul]
    _ = geom16 := by linear_combination geom16 * h

theorem moment_constant (M : PowerSeries R) (h : momentEquation M) :
    coeff R 0 M = 1 := by
  have hm := congrArg (constantCoeff R) (momentEquation_rearrange M h)
  simp only [map_add, map_mul, constantCoeff_C, constantCoeff_X, mul_zero, zero_mul,
    add_zero] at hm
  rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply, geom16,
    coeff_mk, pow_zero] at hm
  exact hm

theorem moment_recurrence (M : PowerSeries R) (h : momentEquation M) (n : ℕ) :
    coeff R (n+1) M =
      (16 : R)^(n+1) - 3 * ∑ p ∈ Finset.antidiagonal n, coeff R p.1 M * coeff R p.2 M := by
  have hh := congrArg (coeff R (n+1)) (momentEquation_rearrange M h)
  simp only [map_add, mul_assoc, coeff_C_mul, coeff_succ_X_mul,
    geom16, coeff_mk] at hh
  rw [pow_two, coeff_mul] at hh
  exact eq_sub_of_add_eq hh

theorem momentEquation_unique (M N : PowerSeries R)
    (hM : momentEquation M) (hN : momentEquation N) : M = N := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [moment_constant M hM, moment_constant N hN]
    | succ n =>
      rw [moment_recurrence M hM, moment_recurrence N hN]
      congr 2
      apply Finset.sum_congr rfl
      intro p hp
      have hs := Finset.mem_antidiagonal.mp hp
      rw [ih p.1 (by omega), ih p.2 (by omega)]

/-- Eliminate the constant tail from the Jacobi first-return equations. -/
theorem jacobi_equations_imply_moment (M T : PowerSeries R)
    (hT : (1-C R 10*X-C R 9*X^2*T)*T = 1)
    (hM : (1-C R 13*X-C R 9*X^2*T)*M = 1) :
    momentEquation M := by
  let a := C R 3*X
  have h9 : C R (9 : R)*X^2 = a^2 := by
    dsimp [a]
    rw [mul_pow, ← map_pow]
    norm_num
  have h10 : C R (13 : R)*X - a = C R 10*X := by
    dsimp [a]
    rw [← sub_mul, ← map_sub]
    norm_num
  have h16 : C R (13 : R)*X + a = C R 16*X := by
    dsimp [a]
    rw [← add_mul, ← map_add]
    norm_num
  have h1 : 1 + a*M = (1-C R 10*X-a^2*T)*M := by
    rw [h9] at hM
    rw [← h10]
    linear_combination -hM
  have h2 : ((1-C R 13*X)*M - 1) * (1+a*M) = a^2*M^2 := by
    rw [h1]
    rw [h9] at hM hT
    linear_combination (1-C R 10*X-a^2*T)*M*hM + a^2*M^2*hT
  unfold momentEquation
  rw [← h16]
  change (1-(C R 13*X+a))*(M+a*M^2) = 1
  linear_combination h2

/-- Remove the known constant term of the circuit's square-root series.
The assumption is the scalar circuit identity after substituting x=16X. -/
theorem circuit_equation_imply_moment (M : PowerSeries ℝ)
    (h : (1-C ℝ 16*X)*(C ℝ 2+C ℝ 12*X*M)^2 = C ℝ 4-C ℝ 16*X) :
    momentEquation M := by
  simp only [map_ofNat] at h
  unfold momentEquation
  simp only [map_ofNat]
  have he : X * (48 * ((1-16*X)*(M+3*X*M^2))) = X * (48 * 1) := by
    linear_combination h
  have hl := X_mul_cancel he
  have hu : C ℝ (1/48 : ℝ) * 48 = 1 := by
    rw [← map_ofNat (C ℝ) 48, ← map_mul]
    norm_num
  simpa only [← mul_assoc, hu, one_mul]
    using congrArg (fun y => C ℝ (1/48 : ℝ) * y) hl

end

#print axioms momentEquation_unique
#print axioms jacobi_equations_imply_moment
#print axioms circuit_equation_imply_moment
end CircuitArray
