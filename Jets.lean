import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic

/-! Finite asymptotic expansions with continuous remainders, approaching
0 from the right; no convergence assumption on the formal series. -/
namespace CircuitArray

open PowerSeries Filter Set
open scoped Topology

def Jet (f : ℝ → ℝ) (S : PowerSeries ℝ) : Prop :=
  ∀ n : ℕ, ∃ g : ℝ → ℝ, ContinuousAt g 0 ∧
    ∀ᶠ t : ℝ in 𝓝[>] 0, f t = (trunc n S).eval t + t^n * g t

theorem jet_congr {f g : ℝ → ℝ} {S : PowerSeries ℝ}
    (h : f =ᶠ[𝓝[>] 0] g) (hf : Jet f S) : Jet g S := by
  intro n
  obtain ⟨r,hr,hfr⟩ := hf n
  refine ⟨r, hr, ?_⟩
  filter_upwards [h,hfr] with x hh hf'
  exact hh.symm.trans hf'

theorem jet_polynomial (p : Polynomial ℝ) : Jet (fun t => p.eval t) p := by
  intro n
  have h : Polynomial.X^n ∣ p - trunc n (p : PowerSeries ℝ) := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    simp [coeff_trunc, hd, Polynomial.coeff_coe]
  obtain ⟨q, hq⟩ := h
  refine ⟨fun t => q.eval t, q.continuousAt, Filter.Eventually.of_forall fun t => ?_⟩
  have h' := congrArg (Polynomial.eval t) hq
  rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at h'
  linarith

theorem jet_C (a : ℝ) : Jet (fun _ => a) (C ℝ a) := by
  have h := jet_polynomial (Polynomial.C a)
  simpa using h

theorem jet_X : Jet (fun t => t) (X : PowerSeries ℝ) := by
  have h := jet_polynomial (Polynomial.X : Polynomial ℝ)
  simpa using h

theorem jet_add {f g : ℝ → ℝ} {S T : PowerSeries ℝ}
    (hf : Jet f S) (hg : Jet g T) : Jet (fun t => f t+g t) (S+T) := by
  intro n
  obtain ⟨a,ha,hfa⟩ := hf n
  obtain ⟨b,hb,hgb⟩ := hg n
  refine ⟨fun t => a t+b t, ha.add hb, ?_⟩
  filter_upwards [hfa,hgb] with t hft hgt
  rw [hft,hgt,trunc_add,Polynomial.eval_add]
  ring

theorem jet_neg {f : ℝ → ℝ} {S : PowerSeries ℝ} (hf : Jet f S) :
    Jet (fun t => -f t) (-S) := by
  intro n
  obtain ⟨a,ha,hfa⟩ := hf n
  refine ⟨fun t => -a t, ha.neg, ?_⟩
  filter_upwards [hfa] with t hft
  have hneg : trunc n (-S) = -(trunc n S) := by
    ext d
    by_cases h : d < n <;> simp [coeff_trunc, h]
  rw [hft, hneg, Polynomial.eval_neg]
  ring

theorem jet_sub {f g : ℝ → ℝ} {S T : PowerSeries ℝ}
    (hf : Jet f S) (hg : Jet g T) : Jet (fun t => f t-g t) (S-T) := by
  simpa only [sub_eq_add_neg] using jet_add hf (jet_neg hg)

theorem jet_mul {f g : ℝ → ℝ} {S T : PowerSeries ℝ}
    (hf : Jet f S) (hg : Jet g T) : Jet (fun t => f t*g t) (S*T) := by
  intro n
  obtain ⟨a,ha,hfa⟩ := hf n
  obtain ⟨b,hb,hgb⟩ := hg n
  have h : Polynomial.X^n ∣ trunc n S * trunc n T - trunc n (S*T) := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    simp only [Polynomial.coeff_sub, coeff_trunc, if_pos hd]
    rw [coeff_mul_eq_coeff_trunc_mul_trunc S T hd, ← Polynomial.coe_mul, Polynomial.coeff_coe, sub_self]
  obtain ⟨q, hq⟩ := h
  let A := fun t => (trunc n S).eval t
  let B := fun t => (trunc n T).eval t
  have hA : ContinuousAt A 0 := (trunc n S).continuousAt
  have hB : ContinuousAt B 0 := (trunc n T).continuousAt
  have hQ : ContinuousAt (fun t => q.eval t) 0 := q.continuousAt
  have hX : ContinuousAt (fun t : ℝ => t^n) 0 := continuousAt_id.pow n
  refine ⟨fun t => q.eval t+A t*b t+B t*a t+t^n*a t*b t,
    (((hQ.add (hA.mul hb)).add (hB.mul ha)).add ((hX.mul ha).mul hb)), ?_⟩
  filter_upwards [hfa,hgb] with t hft hgt
  have h' := congrArg (Polynomial.eval t) hq
  rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X] at h'
  change A t*B t - (trunc n (S*T)).eval t = t^n*q.eval t at h'
  rw [hft,hgt]
  change (A t+t^n*a t)*(B t+t^n*b t) = _
  linear_combination h'

theorem jet_unique {f : ℝ → ℝ} {S T : PowerSeries ℝ}
    (hf : Jet f S) (hg : Jet f T) : S = T := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have ht : trunc n S = trunc n T := by
      ext d
      by_cases hd : d < n
      · simpa [coeff_trunc,hd] using ih d hd
      · simp [coeff_trunc,hd]
    obtain ⟨a,ha,hfa⟩ := hf (n+1)
    obtain ⟨b,hb,hgb⟩ := hg (n+1)
    let c := coeff ℝ n S - coeff ℝ n T
    have h0 : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioi (0:ℝ) := self_mem_nhdsWithin
    have he : (fun _ : ℝ => c) =ᶠ[𝓝[>] 0] (fun t => t*(b t-a t)) := by
      filter_upwards [h0,hfa,hgb] with t ht0 hft hgt
      rw [trunc_succ, ht, Polynomial.eval_add, Polynomial.eval_monomial, pow_succ] at hft
      rw [trunc_succ, Polynomial.eval_add, Polynomial.eval_monomial, pow_succ] at hgt
      apply mul_left_cancel₀ (pow_ne_zero n (ne_of_gt ht0))
      dsimp [c]
      linear_combination hgt - hft
    have hlim : Tendsto (fun t => t*(b t-a t)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      have hcont : ContinuousAt (fun t => t*(b t-a t)) 0 :=
        continuousAt_id.mul (hb.sub ha)
      simpa [ContinuousWithinAt] using (hcont.continuousWithinAt (s := Ioi (0:ℝ)))
    have hc : c = 0 := tendsto_nhds_unique tendsto_const_nhds (hlim.congr' he.symm)
    exact sub_eq_zero.mp hc

#print axioms jet_mul
#print axioms jet_unique
end CircuitArray
