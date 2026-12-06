import FiniteGridBridge
import Jets
import MomentEquation

namespace CircuitArray

open Filter Set PowerSeries
open scoped Topology

private theorem suffix_regular (rs : List (ℝ×ℝ))
    (hp : ∀ r ∈ rs, 0 < r.1 ∧ 0 < r.2) :
    ContinuousAt (fun t => originalSuffix t (unitAdmittance t) rs) 0 ∧
    0 < originalSuffix 0 (unitAdmittance 0) rs := by
  induction rs with
  | nil =>
    simp only [originalSuffix]
    constructor
    · unfold unitAdmittance
      fun_prop
    · unfold unitAdmittance
      positivity
  | cons r rs ih =>
    have ⟨hc,h0⟩ := ih (fun w hw => hp w (List.mem_cons_of_mem _ hw))
    have ⟨ha,hb⟩ := hp r (by simp)
    simp only [originalSuffix, strip]
    constructor
    · have h1 : 0 < r.2 * (r.2 * originalSuffix 0 (unitAdmittance 0) rs + 2) := by positivity
      fun_prop (disch := first | exact ha.ne' | exact hb.ne' | exact h1.ne')
    · have h1 : 0 < 4/r.1 + 2/r.2 := by positivity
      simpa using h1

theorem stage_cont (s : ℕ) : ContinuousAt (stageImpedance s) 0 := by
  obtain ⟨h,h0⟩ := suffix_regular (stageRows s) (stageRows_pos s)
  exact h.inv₀ h0.ne'

noncomputable def gridMoments : PowerSeries ℝ :=
  mk (fun n => 2*16^n*paperLeft (n+1))

noncomputable def physicalM (t : ℝ) : ℝ :=
  (4*stageImpedance 0 (16*t)-2/3)/(8*t)

private theorem first_L : paperLeft 0 = 2/3 := by
  rw [paperLeft_eq_boundary]
  norm_num [boundary, stageRows, sideArm]

private theorem positive_small : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ 16*t < 1 := by
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioi (0:ℝ) := self_mem_nhdsWithin
  have hq : ∀ᶠ t : ℝ in 𝓝[>] 0, t < (1/16:ℝ) :=
    nhdsWithin_le_nhds (Iio_mem_nhds (show (0:ℝ) < 1/16 by norm_num))
  filter_upwards [hp,hq] with t ht ht'
  exact ⟨ht, by linarith⟩

theorem circuit_jet : Jet physicalM gridMoments := by
  intro n
  have hc : ContinuousAt (fun t : ℝ => (16:ℝ)^n*8 * stageImpedance (n+1) (16*t)) 0 := by
    have h : ContinuousAt (fun t : ℝ => 16*t) 0 := by fun_prop
    have h' := (stage_cont (n+1)).comp_of_eq h (by norm_num : (16:ℝ)*0=0)
    exact continuousAt_const.mul h'
  refine ⟨_, hc, ?_⟩
  filter_upwards [positive_small] with t ht
  have hp : 0 < t := ht.1
  have hex := paper_expansion (n+1) (16*t) (by positivity : 0 ≤ 16*t) ht.2
  rw [Finset.sum_range_succ', first_L, pow_zero, mul_one] at hex
  have hsum : (∑ i ∈ Finset.range n, paperLeft (i+1)*(16*t)^(i+1)) =
      8*t*(trunc n gridMoments).eval t := by
    rw [Polynomial.eval, PowerSeries.eval₂_trunc_eq_sum_range, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [gridMoments, coeff_mk, RingHom.id_apply, mul_pow, pow_succ]
    ring
  unfold physicalM
  rw [hsum] at hex
  apply (div_eq_iff (by positivity : (8:ℝ)*t ≠ 0)).2
  rw [mul_pow, pow_succ, pow_succ] at hex
  linear_combination hex

/-- The normalized coefficients of the original finite circuits satisfy
the same quadratic formal series identity as the Jacobi moments. -/
theorem grid_moment_equation : momentEquation gridMoments := by
  apply circuit_equation_imply_moment
  have hX := jet_X
  have hM := circuit_jet
  have hA := jet_sub (jet_C 1) (jet_mul (jet_C 16) hX)
  have hB := jet_add (jet_C 2) (jet_mul (jet_mul (jet_C 12) hX) hM)
  have hl := jet_mul hA (jet_mul hB hB)
  have hr := jet_sub (jet_C 4) (jet_mul (jet_C 16) hX)
  have hEq : (fun t : ℝ => (1-16*t)*((2+12*t*physicalM t)*(2+12*t*physicalM t))) =ᶠ[𝓝[>] 0]
      (fun t : ℝ => 4-16*t) := by
    filter_upwards [positive_small] with t ht
    have ht0 : t ≠ 0 := ht.1.ne'
    have he := circuit_square (16*t) ht.2
    have hB : 2+12*t*physicalM t = 1+3*(4*stageImpedance 0 (16*t))/2 := by
      unfold physicalM
      field_simp [ht0]
      ring
    rw [hB, pow_two] at *
    exact he
  have he := jet_unique (jet_congr hEq hl) hr
  simpa only [map_one, ← pow_two] using he

#print axioms grid_moment_equation
end CircuitArray
