import SchurTransport

/-!
Comparison with the finite network in Evans–Hendel, (8.1).
The finite-grid update copies the local operations of the companion
paper (arXiv:2207.11207, Section 4, Figures 5–8), including boundary sums.
-/
namespace CircuitArray
set_option linter.unusedSectionVars false

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

def rowAt (rs : List (F×F)) (i : ℕ) : F×F := (rs[i]?).getD (1,1)

@[simp] theorem row_nil (i : ℕ) : rowAt ([] : List (F×F)) i = (1,1) := by
  simp [rowAt]

@[simp] theorem row_cons_zero (r : F×F) (rs : List (F×F)) :
    rowAt (r::rs) 0 = r := rfl

@[simp] theorem row_cons_succ (r : F×F) (rs : List (F×F)) (i : ℕ) :
    rowAt (r::rs) (i+1) = rowAt rs i := rfl

private theorem head_rowAt (rs : List (F×F)) : rs.headD (1,1) = rowAt rs 0 := by
  cases rs <;> rfl
@[simp] private theorem headQ_rowAt (rs : List (F×F)) :
    rs.head?.getD (1,1) = rowAt rs 0 := by cases rs <;> rfl

private theorem nextSlant_at (rs : List (F×F)) :
    nextSlant rs = sideArm (rowAt rs 1) + 2*outerArm (rowAt rs 0) := by
  cases rs with
  | nil => simp [nextSlant]; norm_num [sideArm, outerArm]
  | cons r rs => simp [nextSlant, head_rowAt, List.head?_eq_getElem?, rowAt]

private theorem reducedTail_at (rs : List (F×F)) (i : ℕ) :
    rowAt (reducedTail rs) i =
      (2*sideArm (rowAt rs (i+1))+
          (sideArm (rowAt rs (i+1)))^2/outerArm (rowAt rs i),
        sideArm (rowAt rs (i+2))+2*outerArm (rowAt rs (i+1))) := by
  induction rs generalizing i with
  | nil => simp [reducedTail]; norm_num [sideArm, outerArm]
  | cons r rs ih =>
    cases i with
    | zero => simp [reducedTail, head_rowAt, nextSlant_at, pow_two, List.head?_eq_getElem?, rowAt]
    | succ i => simpa [reducedTail] using ih i

private theorem a_first (rs : List (F×F)) :
    (rowAt (reducedRows rs) 0).1 = 2*sideArm (rowAt rs 0) := by
  simp [reducedRows, head_rowAt, List.head?_eq_getElem?, rowAt]

private theorem a_succ (rs : List (F×F)) (i : ℕ) :
    (rowAt (reducedRows rs) (i+1)).1 =
        2*sideArm (rowAt rs (i+1))+
          (sideArm (rowAt rs (i+1)))^2/outerArm (rowAt rs i) := by
  simp [reducedRows, reducedTail_at]

private theorem b_all (rs : List (F×F)) (i : ℕ) :
    (rowAt (reducedRows rs) i).2 =
      sideArm (rowAt rs (i+1)) + 2*outerArm (rowAt rs i) := by
  cases i with
  | zero => simp [reducedRows, nextSlant_at]
  | succ i => simp [reducedRows, reducedTail_at]

structure Edges (F : Type*) where
  left : F
  right : F
  base : F

namespace Edges

def top (T : Edges F) : F := T.left*T.right/(T.left+T.right+T.base)
def lowerLeft (T : Edges F) : F := T.left*T.base/(T.left+T.right+T.base)
def lowerRight (T : Edges F) : F := T.right*T.base/(T.left+T.right+T.base)

private theorem ext_eq (T U : Edges F) (hL : T.left = U.left)
    (hR : T.right = U.right) (hB : T.base = U.base) : T = U := by
  cases T; cases U; congr

end Edges

def joinArms (u v w : F) : F := u+v+u*v/w

def gridStep (m : ℕ) (G : ℕ → ℕ → Edges F) (r d : ℕ) : Edges F :=
  let T := G r d
  let BL := G (r+1) d
  let BR := G (r+1) (d+1)
  ⟨if d=1 then T.lowerLeft+BL.top
      else joinArms T.lowerLeft BL.top (G r (d-1)).lowerRight,
   if d=r then T.lowerRight+BR.top
      else joinArms T.lowerRight BR.top (G r (d+1)).lowerLeft,
   if r+1=m then BL.lowerRight+BR.lowerLeft
      else joinArms BL.lowerRight BR.lowerLeft (G (r+2) (d+1)).top⟩

def finiteGrid (n : ℕ) : ℕ → ℕ → ℕ → Edges F
  | 0, _, _ => ⟨1,1,1⟩
  | k+1, r, d => gridStep (n-k) (finiteGrid n k) r d

def stripTriangle (rs : List (F×F)) (d : ℕ) : Edges F :=
  ⟨(rowAt rs (d-1)).1, (rowAt rs (d-1)).2, (rowAt rs (d-1)).2⟩

@[simp] private theorem stripTop (rs : List (F×F)) (d : ℕ) :
    (stripTriangle rs d).top = sideArm (rowAt rs (d-1)) := by
  simp only [stripTriangle, Edges.top, sideArm]
  ring_nf

@[simp] private theorem stripLL (rs : List (F×F)) (d : ℕ) :
    (stripTriangle rs d).lowerLeft = sideArm (rowAt rs (d-1)) := by
  exact stripTop rs d

@[simp] private theorem stripLR (rs : List (F×F)) (d : ℕ) :
    (stripTriangle rs d).lowerRight = outerArm (rowAt rs (d-1)) := by
  simp only [stripTriangle, Edges.lowerRight, outerArm]
  ring_nf

private theorem rowAt_pos (rs : List (F×F)) (i : ℕ)
    (hp : ∀ a ∈ rs, 0 < a.1 ∧ 0 < a.2) :
    0 < (rowAt rs i).1 ∧ 0 < (rowAt rs i).2 := by
  induction rs generalizing i with
  | nil => simp
  | cons r rs ih =>
    cases i with
    | zero => exact hp r (by simp)
    | succ i => exact ih i (fun a ha => hp a (List.mem_cons_of_mem _ ha))

private theorem rowAt_side_ne (rs : List (F×F)) (i : ℕ)
    (hp : ∀ a ∈ rs, 0 < a.1 ∧ 0 < a.2) :
    sideArm (rowAt rs i) ≠ 0 := by
  obtain ⟨h1,h2⟩ := rowAt_pos rs i hp
  unfold sideArm
  positivity

private theorem gridStep_strip (rs : List (F×F)) (m r d : ℕ)
    (hd : 1 ≤ d) (hr : d < r) (hm : r+1 < m)
    (hp : ∀ a ∈ rs, 0 < a.1 ∧ 0 < a.2) :
    gridStep m (fun _ j => stripTriangle rs j) r d =
      stripTriangle (reducedRows rs) d := by
  apply Edges.ext_eq
  · by_cases he : d = 1
    · subst d
      simp [gridStep, stripTriangle, Edges.lowerLeft, Edges.top, a_first, sideArm]
      ring_nf
    · obtain ⟨i,hi⟩ : ∃ i : ℕ, d = i+2 := ⟨d-2, by omega⟩
      subst d
      simp only [gridStep, show i+2 ≠ 1 by omega, if_false, stripLL, stripLR, stripTop]
      change joinArms (sideArm (rowAt rs (i+1))) (sideArm (rowAt rs (i+1)))
        (outerArm (rowAt rs i)) = (rowAt (reducedRows rs) (i+1)).1
      rw [a_succ]
      unfold joinArms
      ring
  · have hk := rowAt_side_ne rs d hp
    have h1 : (d+1)-1 = d := by omega
    simp only [gridStep, Nat.ne_of_lt hr, if_false, stripLL, stripLR, stripTop, h1]
    change joinArms (outerArm (rowAt rs (d-1))) (sideArm (rowAt rs d))
      (sideArm (rowAt rs d)) = (rowAt (reducedRows rs) (d-1)).2
    rw [b_all, show d-1+1=d by omega]
    unfold joinArms
    field_simp [hk]
    ring
  · have hk := rowAt_side_ne rs d hp
    have h1 : (d+1)-1 = d := by omega
    simp only [gridStep, Nat.ne_of_lt hm, if_false, stripLL, stripLR, stripTop, h1]
    change joinArms (outerArm (rowAt rs (d-1))) (sideArm (rowAt rs d))
      (sideArm (rowAt rs d)) = (rowAt (reducedRows rs) (d-1)).2
    rw [b_all, show d-1+1=d by omega]
    unfold joinArms
    field_simp [hk]
    ring

/-- All three edges agree with the strip whenever their backward
dependency region stays away from the right and base boundaries. -/
theorem cone_eq (n k r d : ℕ) (hd : 1 ≤ d) (hR : d+k ≤ r) (hB : r+2*k < n) :
    (finiteGrid n k r d : Edges F) = stripTriangle (stageRows k) d := by
  induction k generalizing r d with
  | zero => simp [finiteGrid, stageRows, stripTriangle]
  | succ k ih =>
    have h0 := ih r d hd (by omega) (by omega)
    have h1 := ih (r+1) d hd (by omega) (by omega)
    have h2 := ih (r+1) (d+1) (by omega) (by omega) (by omega)
    have h3 := ih r (d+1) (by omega) (by omega) (by omega)
    have h4 := ih (r+2) (d+1) (by omega) (by omega) (by omega)
    have hL (h : d ≠ 1) := ih r (d-1) (by omega) (by omega) (by omega)
    have hr : d < r := by omega
    have hm : r+1 < n-k := by omega
    rw [finiteGrid, stageRows, ← gridStep_strip _ _ _ _ hd hr hm (stageRows_pos k)]
    unfold gridStep
    rw [h0,h1,h2,h3,h4]
    by_cases he : d = 1
    · simp [he]
    · rw [hL he]

/-- Eq. (8.1), in the original finite n-row grid. Boundary is zero-based:
boundary s is the resistance after s+1 reductions. -/
theorem paper_left_eq (n s : ℕ) (hn : 4*(s+1) ≤ n) :
    (finiteGrid n (s+1) (2*(s+1)-1) 1 : Edges ℝ).left = boundary s := by
  cases s with
  | zero => norm_num [finiteGrid, gridStep, Edges.lowerLeft, Edges.top, boundary, stageRows, sideArm]
  | succ s =>
    have h := cone_eq (F := ℝ) n (s+1+1) (2*(s+1+1)-1) 1 (by omega) (by omega) (by omega)
    rw [h]
    change (rowAt (stageRows (s+1+1)) 0).1 = boundary (s+1)
    rw [stageRows, a_first]
    simp [boundary, head_rowAt, List.head?_eq_getElem?, rowAt]

/-- The original left-diagonal entry after s+1 reductions. Choosing a
grid of size 4(s+1) is harmless by paper_left_eq for all larger grids. -/
noncomputable def paperLeft (s : ℕ) : ℝ :=
  (finiteGrid (4*(s+1)) (s+1) (2*(s+1)-1) 1 : Edges ℝ).left

theorem paperLeft_eq_boundary (s : ℕ) : paperLeft s = boundary s :=
  paper_left_eq _ _ (le_refl _)

/-- The exact expansion of the unit-grid impedance in terms of entries
of the paper's finite triangular grid, with explicit remainder. -/
theorem paper_expansion (n : ℕ) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    4*stageImpedance 0 x =
      (∑ i ∈ Finset.range n, paperLeft i*x^i) + x^n*(4*stageImpedance n x) := by
  simpa only [zero_add, paperLeft_eq_boundary] using finite_boundary_expansion 0 n x hx0 hx1

/-- The algebraic equation of the exact unit-tail impedance. -/
theorem circuit_square (x : ℝ) (hx1 : x < 1) :
    (1-x)*(1+3*(4*stageImpedance 0 x)/2)^2 = 4-x := by
  let d := 1-x
  let a := Real.sqrt (d*(4-x))
  have hd : 0 < d := sub_pos.mpr hx1
  have h4 : 0 < 4-x := by linarith
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hs : a^2 = d*(4-x) := Real.sq_sqrt (mul_nonneg hd.le h4.le)
  have hda : d+a ≠ 0 := (add_pos_of_pos_of_nonneg hd ha).ne'
  change d*(1+3*(4*(2*(d+a))⁻¹)/2)^2 = 4-x
  have hratio : 1+3*(4*(2*(d+a))⁻¹)/2 = a/d := by
    field_simp [hd.ne', hda]
    dsimp [d] at hs ⊢
    linear_combination -4*hs
  rw [hratio]
  field_simp [hd.ne']
  linear_combination d*hs

#print axioms paper_left_eq
#print axioms paper_expansion
#print axioms circuit_square
end CircuitArray
