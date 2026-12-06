import CircuitMoments
import JacobiBridge

/-!
Evans–Hendel, An Infinite 2-Dimensional Array Associated With Electric
Circuits (2022), Eq. (8.1) and Conjecture 13.1 with corrected matrix size.

For a matrix of size j = m+1, the determinant is 9^(j*(j-1)/2).
The finite network can be any unit grid of at least 8j rows.
-/
namespace CircuitArray

noncomputable section

def finiteGridHankel (m n : ℕ) : Matrix (Fin (m+1)) (Fin (m+1)) ℝ :=
  fun i j =>
    let s := i.val+j.val+2
    2*16^(i.val+j.val)*(finiteGrid n s (2*s-1) 1 : Edges ℝ).left

theorem original_grid_Hankel_det (m n : ℕ) (hn : 8*(m+1) ≤ n) :
    (finiteGridHankel m n).det = (9 : ℝ)^((m+1)*m/2) := by
  have hEq := momentEquation_unique _ _ grid_moment_equation (walk_moment_equation (R := ℝ))
  have hmat : finiteGridHankel m n = jacobiHankel m := by
    ext i j
    let k := i.val+j.val
    have hk : k ≤ 2*m := by
      dsimp [k]
      omega
    have hp := paper_left_eq n (k+1) (by omega)
    have hm := finiteRoot_eq m k (by omega)
    change 2*16^k*(finiteGrid n (k+1+1) (2*(k+1+1)-1) 1 : Edges ℝ).left =
      (jacobi m ^ k) 0 0
    rw [hp, hm, ← hEq, gridMoments, PowerSeries.coeff_mk, paperLeft_eq_boundary]
  rw [hmat, jacobiHankel_det_closed]

/-- The printed conjecture, at j=2, displays a 3-by-3 matrix but gives
the 2-by-2 exponent. This counterexample uses the actual finite grid. -/
theorem printed_conjecture_at_two :
    (finiteGridHankel 2 24).det = 729 ∧ (finiteGridHankel 2 24).det ≠ 9 := by
  rw [original_grid_Hankel_det 2 24 (by norm_num)]
  norm_num

end

#print axioms original_grid_Hankel_det
#print axioms printed_conjecture_at_two
end CircuitArray
