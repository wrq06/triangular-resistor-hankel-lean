import JacobiHankel
import JacobiMoments

namespace CircuitArray

noncomputable section

private theorem jacobi_split (n : ℕ) (i k : Fin (n+1)) :
    jacobi n i k =
      (if k=i then diagonal (13:ℝ) i.val else 0) +
      (if k.val+1=i.val then 3 else 0) +
      (if i.val+1=k.val then 3 else 0) := by
  unfold jacobi diagonal
  by_cases h0 : k = i
  · subst k
    simp
  · have hh : i ≠ k := Ne.symm h0
    by_cases h1 : k.val+1=i.val
    · have h2 : i.val+1 ≠ k.val := by omega
      simp [h0,hh,h1,h2]
    · by_cases h2 : i.val+1=k.val <;> simp [h0,hh,h1,h2]

private theorem sum_prev (n : ℕ) (i : Fin (n+1)) (f : Fin (n+1) → ℝ) :
    (∑ k, (if k.val+1=i.val then (3:ℝ) else 0)*f k) =
      if h : 0 < i.val then 3*f ⟨i.val-1, by omega⟩ else 0 := by
  by_cases hi : 0 < i.val
  · let j : Fin (n+1) := ⟨i.val-1, by omega⟩
    have hj : j.val+1=i.val := by dsimp [j]; omega
    rw [dif_pos hi, Finset.sum_eq_single j]
    · rw [if_pos hj]
    · intro k _ hk
      have hki : k.val+1 ≠ i.val := fun e => hk (Fin.ext (by omega))
      rw [if_neg hki, zero_mul]
    · simp
  · rw [dif_neg hi]
    apply Finset.sum_eq_zero
    intro k _
    rw [if_neg (by omega : k.val+1 ≠ i.val), zero_mul]

private theorem sum_next (n : ℕ) (i : Fin (n+1)) (f : Fin (n+1) → ℝ) :
    (∑ k, (if i.val+1=k.val then (3:ℝ) else 0)*f k) =
      if h : i.val < n then 3*f ⟨i.val+1, by omega⟩ else 0 := by
  by_cases hi : i.val < n
  · let j : Fin (n+1) := ⟨i.val+1, by omega⟩
    rw [dif_pos hi, Finset.sum_eq_single j]
    · rw [if_pos (show i.val+1=j.val from rfl)]
    · intro k _ hk
      have hki : i.val+1 ≠ k.val := fun e => hk (Fin.ext e.symm)
      rw [if_neg hki, zero_mul]
    · simp
  · rw [dif_neg hi]
    apply Finset.sum_eq_zero
    intro k _
    rw [if_neg (by omega : i.val+1 ≠ k.val), zero_mul]

private theorem step_mul (n : ℕ) (i : Fin (n+1)) (f : Fin (n+1) → ℝ) :
    (∑ k, jacobi n i k * f k) =
        diagonal (13:ℝ) i.val * f i +
        (if h : 0 < i.val then 3*f ⟨i.val-1, by omega⟩ else 0) +
        (if h : i.val < n then 3*f ⟨i.val+1, by omega⟩ else 0) := by
  simp only [jacobi_split, add_mul, Finset.sum_add_distrib]
  rw [sum_prev,sum_next]
  simp [ite_mul]

/-- The finite matrix equals the infinite walk whenever a route that
visits the first excluded vertex and ends at zero is too long. -/
theorem finite_column_eq (n l : ℕ) (i : Fin (n+1)) (hi : l+i.val < 2*(n+1)) :
    (jacobi n ^ l) i 0 = walk (13:ℝ) l i.val := by
  induction l generalizing i with
  | zero =>
    by_cases h : i=0
    · subst i; simp [walk, Matrix.one_apply]
    · have hv : i.val ≠ 0 := fun e => h (Fin.ext e)
      simp [walk, Matrix.one_apply, h, hv]
  | succ l ih =>
    rw [pow_succ', Matrix.mul_apply, step_mul, walk, ih i (by omega)]
    have he : (if h : 0 < i.val then 3*(jacobi n ^ l) (⟨i.val-1, by omega⟩ : Fin (n+1)) 0
        else 0) = (if i.val=0 then 0 else 3*walk (13:ℝ) l (i.val-1)) := by
      split_ifs with hp h0 h0
      · omega
      · rw [ih _ (by dsimp; omega)]
      · rfl
      · omega
    have hf : (if h : i.val < n then 3*(jacobi n ^ l) (⟨i.val+1, by omega⟩ : Fin (n+1)) 0
        else 0) = 3*walk (13:ℝ) l (i.val+1) := by
      split_ifs with hm
      · rw [ih _ (by dsimp; omega)]
      · rw [walk_zero_before_distance _ _ _ (by omega), mul_zero]
    rw [he,hf]

theorem finiteRoot_eq (n k : ℕ) (hk : k < 2*(n+1)) :
    (jacobi n ^ k) 0 0 = PowerSeries.coeff ℝ k (walkSeries 13 0) := by
  simpa [walkSeries] using finite_column_eq n k 0 (by simpa using hk)

end
#print axioms finiteRoot_eq
end CircuitArray
