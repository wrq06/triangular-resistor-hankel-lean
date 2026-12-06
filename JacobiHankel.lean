import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Block

/-! The finite Jacobi-moment Hankel determinant, for every positive size.
A separate argument is needed to identify the circuit-array moments with
these finite Jacobi moments in the required range. -/
namespace CircuitArray
noncomputable section
open Matrix BigOperators

def jacobi (n : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  fun i j => if i = j then (if i.val = 0 then 13 else 10)
    else if i.val + 1 = j.val ∨ j.val + 1 = i.val then 3 else 0

private theorem jacobi_symm (n : ℕ) : (jacobi n)ᵀ = jacobi n := by
  ext i j
  change jacobi n j i = jacobi n i j
  by_cases h : i = j
  · subst j
    rfl
  · simp [jacobi, h, Ne.symm h, or_comm]

private theorem jacobi_zero_of_gap (n : ℕ) (i k : Fin (n+1)) (h : k.val+1 < i.val) :
    jacobi n i k = 0 := by
  have hi : i ≠ k := fun e => by subst k; omega
  have h1 : i.val+1 ≠ k.val := by omega
  have h2 : k.val+1 ≠ i.val := by omega
  simp [jacobi, hi, h1, h2]

private theorem pow_column (n j : ℕ) (i : Fin (n+1)) :
    (j < i.val → (jacobi n ^ j) i 0 = 0) ∧
    (i.val = j → (jacobi n ^ j) i 0 = (3 : ℝ)^j) := by
  induction j generalizing i with
  | zero =>
    constructor
    · intro hi
      have hi0 : i ≠ 0 := fun e => by subst i; simp at hi
      simp [Matrix.one_apply, hi0]
    · intro hi
      have hi0 : i = 0 := Fin.ext (by simpa using hi)
      simp [hi0, Matrix.one_apply]
  | succ j IH =>
    rw [pow_succ', Matrix.mul_apply]
    constructor
    · intro hj
      apply Finset.sum_eq_zero
      intro k _
      by_cases hk : j < k.val
      · rw [(IH k).1 hk, mul_zero]
      · rw [jacobi_zero_of_gap n i k (by omega), zero_mul]
    · intro hi
      let k : Fin (n+1) := ⟨j, by omega⟩
      have hij : i ≠ k := fun e => by rw [e] at hi; simp [k] at hi
      have hik : k.val+1 = i.val := by simpa [k, Nat.succ_eq_add_one] using hi.symm
      rw [Finset.sum_eq_single k]
      · rw [(IH k).2 rfl]
        simp [jacobi, hij, hik, pow_succ']
      · intro l _ hl
        by_cases h : j < l.val
        · rw [(IH l).1 h, mul_zero]
        · have hl' : l.val ≠ j := fun e => hl (Fin.ext e)
          rw [jacobi_zero_of_gap n i l (by omega), zero_mul]
      · simp

def krylov (n : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  fun i j => (jacobi n ^ j.val) i 0

def jacobiHankel (n : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  fun i j => (jacobi n ^ (i.val+j.val)) 0 0

private theorem gram (n : ℕ) : (krylov n)ᵀ * krylov n = jacobiHankel n := by
  ext i j
  have h : (jacobi n ^ i.val)ᵀ = jacobi n ^ i.val := by
    rw [Matrix.transpose_pow, jacobi_symm]
  have hk (k : Fin (n+1)) : (jacobi n ^ i.val) k 0 = (jacobi n ^ i.val) 0 k :=
    congrFun (congrFun h 0) k
  simp only [Matrix.mul_apply, Matrix.transpose_apply, krylov, jacobiHankel, pow_add]
  simp only [Matrix.mul_apply, hk]

/-- For size n+1, the Gram factor has diagonal 3^0,…,3^n.
The exponent is twice the sum of the column indices. -/
theorem jacobiHankel_det (n : ℕ) :
    (jacobiHankel n).det = (9 : ℝ) ^ (∑ i : Fin (n+1), i.val) := by
  have htri : (krylov n).BlockTriangular id := by
    intro i j hij
    exact (pow_column n j.val i).1 hij
  rw [← gram, Matrix.det_mul, Matrix.det_transpose,
    Matrix.det_of_upperTriangular htri]
  have hdiag (i : Fin (n+1)) : krylov n i i = (3 : ℝ) ^ i.val :=
    (pow_column n i.val i).2 rfl
  simp only [hdiag]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum]
  norm_num [← mul_pow]

theorem jacobiHankel_det_closed (n : ℕ) :
    (jacobiHankel n).det = (9 : ℝ) ^ ((n+1)*n/2) := by
  rw [jacobiHankel_det, Fin.sum_univ_eq_sum_range (fun i : ℕ => i)]
  simpa using congrArg (fun j => (9 : ℝ)^j) (Finset.sum_range_id (n+1))

#print axioms jacobiHankel_det_closed
end
end CircuitArray
