import Mathlib.Tactic
import Mathlib.Data.Real.Sqrt

/-!
An exact local identity for the triangular resistor strip. This is a
component of the all-orders proof, not a formalization of the entire array.
-/
namespace CircuitArray

section
variable {F : Type*} [Field F] [CharZero F]

/-- A strip with horizontal resistance a, two slants of resistance b, and
lower-suffix admittance y. -/
def strip (x a b y : F) : F :=
  4 * (1 - x) / a + 2 / b - 4 * x / (b * (b * y + 2))

/-- At one step of the strip reduction, u and v are the boundary and
interior star arms. The new slant is k + 2v and the adjustment of the
following horizontal row is -2(1-x)/(k+2v). -/
theorem schur_transport (x a b k t : F)
    (ha : a ≠ 0) (hb : b ≠ 0) (ht : t ≠ 0) (hd : a + 2*b ≠ 0)
    (hz : k/2 + x/t ≠ 0)
    (hp : (b+k)*t+2*x ≠ 0)
    (hB : k+2*(b*b/(a+2*b)) ≠ 0)
    (hq : (k+2*(b*b/(a+2*b)))*t+2*x ≠ 0)
    (hn : (a*b/(a+2*b))*t+(1-x)*((k+2*(b*b/(a+2*b)))*t+2*x) ≠ 0) :
    let u := a*b/(a+2*b)
    let B := k+2*(b*b/(a+2*b))
    (strip x a b ((k/2+x/t)⁻¹))⁻¹ =
      u/2 + x / strip x (2*u) B (t-2*(1-x)/B) := by
  let d := a + 2*b
  let u := a*b/d
  let v := b*b/d
  let B := k+2*v
  let z := k/2+x/t
  let P := (b+k)*t+2*x
  let Q := B*t+2*x
  let N := u*t+(1-x)*Q
  change (strip x a b z⁻¹)⁻¹ = u/2 + x / strip x (2*u) B (t-2*(1-x)/B)
  change d ≠ 0 at hd
  change z ≠ 0 at hz
  change P ≠ 0 at hp
  change B ≠ 0 at hB
  change Q ≠ 0 at hq
  change N ≠ 0 at hn
  have hu : u ≠ 0 := div_ne_zero (mul_ne_zero ha hb) hd
  have huv : u + 2*v = b := by
    dsimp [u, v, d]
    field_simp [show a+2*b ≠ 0 from hd]
    ring
  have htP : t*(b+2*z) = P := by
    dsimp [z, P]
    field_simp
    ring
  have hP : u*t + Q = P := by
    dsimp [Q, B, P]
    linear_combination t * huv
  have hNP : N + x*Q = P := by
    dsimp [N]
    linear_combination hP
  have hE : b*z⁻¹ + 2 = P/(t*z) := by
    apply (eq_div_iff (mul_ne_zero ht hz)).2
    calc
      _ = t*(b+2*z) := by field_simp [hz]; ring
      _ = P := htP
  have hF : B*(t-2*(1-x)/B)+2 = Q := by
    dsimp [Q]
    field_simp
    ring
  have hU : strip x (2*u) B (t-2*(1-x)/B) = 2*N/(u*Q) := by
    rw [strip, hF]
    dsimp [N]
    field_simp
    dsimp [Q]
    ring
  have hS : strip x a b z⁻¹ = 2*N/(u*P) := by
    rw [strip, hE]
    have hdiv : 4*x/(b*(P/(t*z))) = (4*x*(t*z))/(b*P) := by
      field_simp [hb, hp, ht, hz]
    rw [hdiv]
    dsimp [N, Q, B, u, v, z, d]
    field_simp [ha, hb, ht, hp, show a+2*b ≠ 0 from hd]
    dsimp [P]
    ring
  rw [hS, hU, inv_div, div_div_eq_mul_div]
  have h2N : 2*N ≠ 0 := mul_ne_zero (by norm_num) hn
  apply (div_eq_iff h2N).2
  calc
    u*P = u*(N+x*Q) := congrArg (fun y => u*y) hNP.symm
    _ = _ := by field_simp [h2N]; ring

/-- The two unit-tail base identities follow from one quadratic. -/
theorem unit_tail (x y : F) (h : y^2 - 4*(1-x)*y - 12*(1-x) = 0)
    (hy : y ≠ 0) (hy2 : y+2 ≠ 0) (hyt : y+2*(1-x) ≠ 0) :
    strip x 1 1 y = y ∧ y⁻¹ = 1/6 + x/(y+2*(1-x)) := by
  constructor
  · unfold strip
    field_simp [hy2]
    linear_combination -h
  · field_simp [hy, hyt]
    linear_combination -h

/-- Translating the boundary strip to the following interior row changes
only the horizontal conductance; this is the adjustment in the transport. -/
theorem interior_shift (x v k : F) (hv : v ≠ 0) (hk : k ≠ 0)
    (hb : k+2*v ≠ 0) :
    4*(1-x)*(1/(2*k+k*k/v)-1/(2*k)) = -2*(1-x)/(k+2*v) := by
  have h : 2*k+k*k/v = k*(k+2*v)/v := by field_simp [hv]; ring
  rw [h]
  field_simp [hv, hk, hb]
  ring


/-- Star arm of an isosceles cell next to its horizontal edge. -/
def sideArm (r : F × F) : F := r.1*r.2/(r.1+2*r.2)

/-- The remaining star arm. -/
def outerArm (r : F × F) : F := r.2*r.2/(r.1+2*r.2)

/-- The modified rows of a strip, in shallow-to-deep order. Past the end
of the list all rows are unit rows with uniform-tail admittance y. -/
def originalSuffix (x y : F) : List (F × F) → F
  | [] => y
  | r::rs => strip x r.1 r.2 (originalSuffix x y rs)

/-- Successive horizontal-conductance shifts in the decimated strip.
At the uniform tail only the boundary horizontal edge changes, 1 to 2/3. -/
def reducedSuffix (x y : F) : List (F × F) → F
  | [] => y+2*(1-x)
  | r::rs =>
    let k := sideArm (rs.headD (1,1))
    let B := k+2*outerArm r
    strip x (2*sideArm r) B (reducedSuffix x y rs-2*(1-x)/B)

/-- Nonzero denominators for each elimination, listed separately from
the theorem. In the physical use the specialization x=0 is positive. -/
def stripValid (x y : F) : List (F × F) → Prop
  | [] => True
  | r::rs =>
    let a := r.1
    let b := r.2
    let k := sideArm (rs.headD (1,1))
    let t := reducedSuffix x y rs
    let B := k+2*outerArm r
    let P := (b+k)*t+2*x
    let Q := B*t+2*x
    let N := sideArm r*t+(1-x)*Q
    a ≠ 0 ∧ b ≠ 0 ∧ t ≠ 0 ∧ a+2*b ≠ 0 ∧
      k/2+x/t ≠ 0 ∧ P ≠ 0 ∧ B ≠ 0 ∧ Q ≠ 0 ∧ N ≠ 0 ∧ stripValid x y rs

/-- The boundary impedance relation for any finite number of non-unit
rows, by elimination from the unit tail toward the port. -/
theorem finite_strip_transport (x y : F)
    (h : y^2 - 4*(1-x)*y - 12*(1-x) = 0)
    (hy : y ≠ 0) (hy2 : y+2 ≠ 0) (hyt : y+2*(1-x) ≠ 0)
    (rs : List (F × F)) (hv : stripValid x y rs) :
    (originalSuffix x y rs)⁻¹ =
      sideArm (rs.headD (1,1))/2 + x/reducedSuffix x y rs := by
  induction rs with
  | nil =>
    change y⁻¹ = sideArm (1,1)/2 + x/(y+2*(1-x))
    have hs : sideArm ((1,1) : F × F)/2 = 1/6 := by norm_num [sideArm]
    rw [hs]
    exact (unit_tail x y h hy hy2 hyt).2
  | cons r rs ih =>
    rcases hv with ⟨ha, hb, ht, hd, hz, hp, hB, hq, hn, hrest⟩
    have hs := congrArg (fun a : F => a⁻¹) (ih hrest)
    simp only [inv_inv] at hs
    simp only [originalSuffix, reducedSuffix, List.headD_cons]
    rw [hs]
    exact schur_transport x r.1 r.2 (sideArm (rs.headD (1,1)))
      (reducedSuffix x y rs) ha hb ht hd hz hp hB hq hn


/-- Slant resistance after one Delta-to-Wye / Wye-to-Delta step.
The two slants in each row agree by reflection. -/
def nextSlant : List (F × F) → F
  | [] => 1
  | r::rs => sideArm (rs.headD (1,1)) + 2*outerArm r

/-- New interior horizontal resistances and their corresponding slants.
The terminal interior row may change even beyond the old modified rows. -/
def reducedTail : List (F × F) → List (F × F)
  | [] => []
  | r::rs =>
    let k := sideArm (rs.headD (1,1))
    (2*k+k*k/outerArm r, nextSlant rs)::reducedTail rs

def reducedRows (rs : List (F × F)) : List (F × F) :=
  (2*sideArm (rs.headD (1,1)), nextSlant rs)::reducedTail rs

/-- The modified horizontal conductance representation is exactly the
one obtained by applying the row-level resistor recurrence. -/
theorem decimation_rows (x y : F)
    (h : y^2 - 4*(1-x)*y - 12*(1-x) = 0)
    (hy : y ≠ 0) (hy2 : y+2 ≠ 0) (hyt : y+2*(1-x) ≠ 0)
    (rs : List (F × F)) (hv : stripValid x y rs)
    (harms : ∀ r ∈ rs, sideArm r ≠ 0 ∧ outerArm r ≠ 0) :
    originalSuffix x y (reducedRows rs) = reducedSuffix x y rs := by
  induction rs with
  | nil =>
    have hbase := (unit_tail x y h hy hy2 hyt).1
    have hr : reducedRows ([] : List (F×F)) = [(2/3,1)] := by
      unfold reducedRows sideArm
      simp only [List.headD_nil, nextSlant, reducedTail]
      norm_num
    rw [hr]
    simp only [originalSuffix, reducedSuffix]
    unfold strip at hbase ⊢
    linear_combination hbase
  | cons r rs ih =>
    rcases hv with ⟨_, _, _, _, _, _, hB, _, _, hrest⟩
    let k := sideArm (rs.headD (1,1))
    let v := outerArm r
    have hkv : k ≠ 0 := by
      cases rs with
      | nil => norm_num [k, sideArm]
      | cons a as => exact (harms a (by simp)).1
    have hv0 : v ≠ 0 := (harms r (by simp)).2
    have ih' := ih hrest (fun a ha => harms a (List.mem_cons_of_mem _ ha))
    have hshift := interior_shift x v k hv0 hkv hB
    let U := originalSuffix x y (reducedTail rs)
    have hrow : strip x (2*k+k*k/v) (nextSlant rs) U =
        strip x (2*k) (nextSlant rs) U-2*(1-x)/(k+2*v) := by
      unfold strip
      linear_combination hshift
    change strip x (2*sideArm r) (k+2*v) (strip x (2*k+k*k/v) (nextSlant rs) U) =
      strip x (2*sideArm r) (k+2*v) (reducedSuffix x y rs-2*(1-x)/(k+2*v))
    rw [hrow]
    change strip x (2*k) (nextSlant rs) U = reducedSuffix x y rs at ih'
    rw [ih']

/-- Boundary impedance transport stated on the original and the actual
row-decimated resistance lists (not on a modified synthetic admittance). -/
theorem decimation_impedance (x y : F)
    (h : y^2 - 4*(1-x)*y - 12*(1-x) = 0)
    (hy : y ≠ 0) (hy2 : y+2 ≠ 0) (hyt : y+2*(1-x) ≠ 0)
    (rs : List (F × F)) (hv : stripValid x y rs)
    (harms : ∀ r ∈ rs, sideArm r ≠ 0 ∧ outerArm r ≠ 0) :
    (originalSuffix x y rs)⁻¹ =
      sideArm (rs.headD (1,1))/2 + x/originalSuffix x y (reducedRows rs) := by
  rw [decimation_rows x y h hy hy2 hyt rs hv harms]
  exact finite_strip_transport x y h hy hy2 hyt rs hv

end


section Ordered

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

private theorem side_pos (r : F × F) (ha : 0 < r.1) (hb : 0 < r.2) :
    0 < sideArm r := by
  unfold sideArm
  positivity

private theorem outer_pos (r : F × F) (ha : 0 < r.1) (hb : 0 < r.2) :
    0 < outerArm r := by
  unfold outerArm
  positivity

private theorem head_side_pos (rs : List (F × F))
    (hp : ∀ r ∈ rs, 0 < r.1 ∧ 0 < r.2) :
    0 < sideArm (rs.headD (1,1)) := by
  cases rs with
  | nil => norm_num [sideArm]
  | cons r rs => exact side_pos r (hp r (by simp)).1 (hp r (by simp)).2

private theorem next_slant_pos (rs : List (F × F))
    (hp : ∀ r ∈ rs, 0 < r.1 ∧ 0 < r.2) :
    0 < nextSlant rs := by
  cases rs with
  | nil => simp [nextSlant]
  | cons r rs =>
    have hk := head_side_pos rs (fun a ha => hp a (List.mem_cons_of_mem _ ha))
    have hv := outer_pos r (hp r (by simp)).1 (hp r (by simp)).2
    simp only [nextSlant]
    positivity

private theorem tail_pos (rs : List (F × F))
    (hp : ∀ r ∈ rs, 0 < r.1 ∧ 0 < r.2) :
    ∀ r ∈ reducedTail rs, 0 < r.1 ∧ 0 < r.2 := by
  induction rs with
  | nil => simp [reducedTail]
  | cons r rs ih =>
    have hs : ∀ r ∈ rs, 0 < r.1 ∧ 0 < r.2 :=
      fun a ha => hp a (List.mem_cons_of_mem _ ha)
    have hk := head_side_pos rs hs
    have hv := outer_pos r (hp r (by simp)).1 (hp r (by simp)).2
    have hsl := next_slant_pos rs hs
    intro w hw
    simp only [reducedTail, List.mem_cons] at hw
    rcases hw with (rfl | hw)
    · exact ⟨by dsimp; positivity, hsl⟩
    · exact ih hs w hw

theorem reducedRows_pos (rs : List (F × F))
    (hp : ∀ r ∈ rs, 0 < r.1 ∧ 0 < r.2) :
    ∀ r ∈ reducedRows rs, 0 < r.1 ∧ 0 < r.2 := by
  have hs := head_side_pos rs hp
  intro r hr
  simp only [reducedRows, List.mem_cons] at hr
  rcases hr with (rfl | hr)
  · exact ⟨by dsimp; positivity, next_slant_pos rs hp⟩
  · exact tail_pos rs hp r hr

private theorem strip_pos (x a b y : F)
    (hx : x < 1) (ha : 0 < a) (hb : 0 < b) (hy : 0 < y) :
    0 < strip x a b y := by
  have hc : 0 < 1-x := sub_pos.mpr hx
  have he : 0 < b*y+2 := by positivity
  have h1 : 0 < (2*(b*y)+4*(1-x))/(b*(b*y+2)) := by
    apply div_pos <;> positivity
  have h2 : 2/b-4*x/(b*(b*y+2)) = (2*(b*y)+4*(1-x))/(b*(b*y+2)) := by
    field_simp [hb.ne', he.ne']
    ring
  unfold strip
  rw [add_sub_assoc, h2]
  positivity

private theorem old_pos (x y : F) (hx : x < 1) (hy : 0 < y)
    (rs : List (F × F)) (hp : ∀ r ∈ rs, 0 < r.1 ∧ 0 < r.2) :
    0 < originalSuffix x y rs := by
  induction rs with
  | nil => exact hy
  | cons r rs ih =>
    exact strip_pos x r.1 r.2 _ hx (hp r (by simp)).1 (hp r (by simp)).2
      (ih (fun w hw => hp w (List.mem_cons_of_mem _ hw)))

/-- No denominator conditions are required separately in the physical
range: the assumptions reduce to positive resistances, a positive unit
tail, and the Fourier parameter in [0,1). -/
theorem physical_valid (x y : F) (hx0 : 0 ≤ x) (hx1 : x < 1) (hy : 0 < y)
    (h : y^2 - 4*(1-x)*y - 12*(1-x) = 0)
    (rs : List (F × F)) (hp : ∀ r ∈ rs, 0 < r.1 ∧ 0 < r.2) :
    stripValid x y rs := by
  have hc : 0 < 1-x := sub_pos.mpr hx1
  have hy2 : y+2 ≠ 0 := by positivity
  have hyt : y+2*(1-x) ≠ 0 := by positivity
  induction rs with
  | nil => trivial
  | cons r rs ih =>
    have htail : ∀ a ∈ rs, 0 < a.1 ∧ 0 < a.2 :=
      fun a ha => hp a (List.mem_cons_of_mem _ ha)
    have hrec := ih htail
    have ha := (hp r (by simp)).1
    have hb := (hp r (by simp)).2
    have hu := side_pos r ha hb
    have hv := outer_pos r ha hb
    have hk := head_side_pos rs htail
    have ht : 0 < reducedSuffix x y rs := by
      rw [← decimation_rows x y h hy.ne' hy2 hyt rs hrec]
      · exact old_pos x y hx1 hy (reducedRows rs) (reducedRows_pos rs htail)
      · intro a hm
        exact ⟨(side_pos a (htail a hm).1 (htail a hm).2).ne',
          (outer_pos a (htail a hm).1 (htail a hm).2).ne'⟩
    unfold stripValid
    dsimp only
    refine ⟨ha.ne', hb.ne', ht.ne', ?_, ?_, ?_, ?_, ?_, ?_, hrec⟩ <;> positivity

/-- Stage s of the homogeneous triangular half-plane. Unit rows are
implicit after the listed rows. -/
def stageRows : ℕ → List (F × F)
  | 0 => []
  | s+1 => reducedRows (stageRows s)

theorem stageRows_pos (s : ℕ) : ∀ r ∈ (stageRows s : List (F × F)), 0 < r.1 ∧ 0 < r.2 := by
  induction s with
  | zero => simp [stageRows]
  | succ s ih => exact reducedRows_pos _ ih

/-- All-step impedance relation for the explicit positive half-plane
resistor recurrence, in the physical range. -/
theorem physical_stage_impedance (x y : F) (hx0 : 0 ≤ x) (hx1 : x < 1) (hy : 0 < y)
    (h : y^2 - 4*(1-x)*y - 12*(1-x) = 0) (s : ℕ) :
    (originalSuffix x y (stageRows s))⁻¹ =
      sideArm ((stageRows s).headD (1,1))/2 + x/originalSuffix x y (stageRows (s+1)) := by
  have hc : 0 < 1-x := sub_pos.mpr hx1
  have hy2 : y+2 ≠ 0 := by positivity
  have hyt : y+2*(1-x) ≠ 0 := by positivity
  apply decimation_impedance x y h hy.ne' hy2 hyt (stageRows s)
  · exact physical_valid x y hx0 hx1 hy h (stageRows s) (stageRows_pos s)
  · intro r hr
    have hp := stageRows_pos s r hr
    exact ⟨(side_pos r hp.1 hp.2).ne', (outer_pos r hp.1 hp.2).ne'⟩

end Ordered


/-- Positive branch of the quadratic for the uniform tail. -/
noncomputable def unitAdmittance (x : ℝ) : ℝ :=
  2*(1-x+Real.sqrt ((1-x)*(4-x)))

noncomputable def stageImpedance (s : ℕ) (x : ℝ) : ℝ :=
  (originalSuffix x (unitAdmittance x) (stageRows s))⁻¹

/-- Left-boundary resistance after s+1 decimations. -/
noncomputable def boundary (s : ℕ) : ℝ :=
  2*sideArm ((stageRows s).headD (1,1))

/-- The actual half-plane strip relation at every stage and real
Fourier parameter. Here s is zero-based in the boundary label. -/
theorem boundary_impedance (s : ℕ) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    4*stageImpedance s x = boundary s + 4*x*stageImpedance (s+1) x := by
  have h1 : 0 < 1-x := sub_pos.mpr hx1
  have h4 : 0 < 4-x := by linarith
  have hs := Real.sq_sqrt (mul_nonneg h1.le h4.le)
  have hy : 0 < unitAdmittance x := by
    unfold unitAdmittance
    linarith [Real.sqrt_nonneg ((1-x)*(4-x))]
  have hq : (unitAdmittance x)^2 - 4*(1-x)*unitAdmittance x - 12*(1-x) = 0 := by
    unfold unitAdmittance
    linear_combination 4*hs
  have he := physical_stage_impedance x (unitAdmittance x) hx0 hx1 hy hq s
  unfold stageImpedance boundary
  rw [he, div_eq_mul_inv]
  ring


/-- Exact finite expansion at any stage, including the explicit residual. -/
theorem finite_boundary_expansion (s n : ℕ) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    4*stageImpedance s x =
      (∑ i ∈ Finset.range n, boundary (s+i)*x^i) + x^n*(4*stageImpedance (s+n) x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ih, Finset.sum_range_succ, boundary_impedance (s+n) x hx0 hx1, pow_succ]
    simp only [Nat.add_succ]
    ring

#print axioms schur_transport
#print axioms unit_tail
#print axioms interior_shift
#print axioms finite_strip_transport
#print axioms decimation_impedance
#print axioms physical_stage_impedance
#print axioms boundary_impedance
#print axioms finite_boundary_expansion
end CircuitArray
