import MomentEquation
import Mathlib.Tactic

/-! Weighted walks on the half-line, generating the infinite Jacobi
moments formally. No infinite matrix product is used. -/
namespace CircuitArray

open PowerSeries

section
variable {R : Type*} [CommRing R]

def diagonal (a : R) (i : ℕ) : R := if i = 0 then a else 10

def walk (a : R) : ℕ → ℕ → R
  | 0,i => if i = 0 then 1 else 0
  | n+1,i => diagonal a i * walk a n i +
      (if i = 0 then 0 else 3*walk a n (i-1)) + 3*walk a n (i+1)

def walkSeries (a : R) (i : ℕ) : PowerSeries R :=
  mk (fun j => walk a j i)

private theorem walkSeries_spec (a : R) (i : ℕ) :
    walkSeries a i = (if i=0 then 1 else 0) +
       (C R 3 * X) * (if i=0 then 0 else walkSeries a (i-1)) +
       C R (diagonal a i) * X * walkSeries a i +
       (C R 3 * X) * walkSeries a (i+1) := by
  ext j
  cases i with
  | zero =>
    cases j with
    | zero =>
      simp only [coeff_zero_eq_constantCoeff_apply, map_add, map_mul, constantCoeff_C,
        constantCoeff_X, mul_zero, zero_mul, add_zero, if_pos rfl, map_one]
      rw [← coeff_zero_eq_constantCoeff_apply]
      simp [walkSeries, walk]
    | succ j =>
      simp only [if_pos rfl, if_true, mul_zero, add_zero, map_add, mul_assoc, coeff_C_mul,
        coeff_succ_X_mul, coeff_one, if_neg (Nat.succ_ne_zero j), zero_add, walkSeries, coeff_mk, walk]
  | succ i =>
    cases j with
    | zero =>
      simp only [coeff_zero_eq_constantCoeff_apply, map_add, map_mul, constantCoeff_C,
        constantCoeff_X, mul_zero, zero_mul, add_zero, if_neg (Nat.succ_ne_zero i), map_zero]
      rw [← coeff_zero_eq_constantCoeff_apply]
      simp [walkSeries, walk]
    | succ j =>
      simp only [if_neg (Nat.succ_ne_zero i), zero_add, map_add, mul_assoc, coeff_C_mul,
        coeff_succ_X_mul, walkSeries, coeff_mk, walk]
      ring

def uniformRec (b : PowerSeries R) (P : ℕ → PowerSeries R) : Prop :=
  ∀ i, P i = (if i=0 then b else 0) + C R 3 * X * (if i=0 then 0 else P (i-1)) +
       C R 10 * X * P i + C R 3 * X * P (i+1)

private theorem uniform_unique {b : PowerSeries R} {P Q : ℕ → PowerSeries R}
    (hp : uniformRec b P) (hq : uniformRec b Q) : P = Q := by
  have hc (j : ℕ) : ∀ i, coeff R j (P i) = coeff R j (Q i) := by
    induction j with
    | zero =>
      intro i
      rw [hp i, hq i]
      simp only [coeff_zero_eq_constantCoeff_apply, map_add, map_mul,
        constantCoeff_X, mul_zero, zero_mul, add_zero]
    | succ j ih =>
      intro i
      rw [hp i, hq i]
      simp only [map_add, mul_assoc, coeff_C_mul, coeff_succ_X_mul, ih]
      by_cases hi : i = 0 <;> simp [hi,ih]
  funext i
  exact PowerSeries.ext (fun j => hc j i)

private theorem shifted_rec (a : R) :
    uniformRec (C R 3*X*walkSeries a 0) (fun i => walkSeries a (i+1)) := by
  intro i
  have h := walkSeries_spec a (i+1)
  have hs : (i+1)-1=i := by omega
  rw [if_neg (by omega : i+1 ≠ 0), zero_add, diagonal, if_neg (by omega : i+1 ≠ 0), hs] at h
  cases i with
  | zero => simpa using h
  | succ i => simpa using h

private theorem scaled_rec (b : PowerSeries R) :
    uniformRec b (fun i => b*walkSeries (10 : R) i) := by
  intro i
  have h := walkSeries_spec (10 : R) i
  have hd : diagonal (10 : R) i = 10 := by unfold diagonal; split <;> rfl
  rw [hd] at h
  have hm := congrArg (fun x : PowerSeries R => b*x) h
  by_cases hi : i=0 <;> simp only [hi, if_pos, if_neg, if_false, if_true, mul_zero, zero_add, add_zero, mul_one] at hm ⊢
  all_goals linear_combination hm

theorem walkSeries_shift (a : R) (i : ℕ) :
    walkSeries a (i+1) = (C R 3*X*walkSeries a 0)*walkSeries 10 i :=
  congrFun (uniform_unique (shifted_rec a) (scaled_rec (C R 3*X*walkSeries a 0))) i

private theorem moment_root (a : R) :
    (1-C R a*X-C R 9*X^2*walkSeries 10 0)*walkSeries a 0=1 := by
  have h := walkSeries_spec a 0
  rw [walkSeries_shift a 0] at h
  simp only [if_pos rfl, if_true, mul_zero, add_zero, diagonal] at h
  simp only [map_ofNat] at h ⊢
  linear_combination h

theorem walk_moment_equation :
    momentEquation (walkSeries (13 : R) 0) :=
  jacobi_equations_imply_moment _ _ (moment_root (10 : R)) (moment_root (13 : R))

theorem walk_zero_before_distance (a : R) (n i : ℕ) (hi : n < i) : walk a n i = 0 := by
  induction n generalizing i with
  | zero => simp [walk, show i ≠ 0 by omega]
  | succ n ih =>
    rw [walk, ih i (by omega), ih (i-1) (by omega), ih (i+1) (by omega)]
    simp

end
#print axioms walk_moment_equation
end CircuitArray
