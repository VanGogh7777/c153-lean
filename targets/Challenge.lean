/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/

module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Mathlib.Topology.Covering.FundamentalGroupCircle
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Tactic

/-! C153 v0.11 §3 p. 2. Necessary algebraicity, the fixed-target Fourier floor and its transfer to total variation. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Filter Set Polynomial MeasureTheory
open scoped Topology LaurentPolynomial
-- The model and phase-loop dependencies used the field metric in the accepted sources.
attribute [-instance] instCommCStarAlgebraComplex

namespace C153.FiniteSampleCH

open Finset Matrix
open scoped Norms.Operator

structure Model (q R : ℕ) where
  rates : Fin q → Fin q → ℤ → ℝ
  rates_nonneg : ∀ a b r, 0 ≤ rates a b r
  rates_support : ∀ a b r, r < -(R : ℤ) ∨ (R : ℤ) < r → rates a b r = 0
  preparation : Fin q → ℝ
  preparation_nonneg : ∀ b, 0 ≤ preparation b
  preparation_sum : ∑ b, preparation b = 1

def Model.exitRate {q R : ℕ} (m : Model q R) (b : Fin q) : ℝ :=
  ∑ a, ∑ r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), m.rates a b r

def Model.tilted {q R : ℕ} (m : Model q R) (z : ℂ) : Matrix (Fin q) (Fin q) ℂ :=
  fun a b =>
    (∑ r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), (m.rates a b r : ℂ) * z ^ r) -
      if a = b then (m.exitRate b : ℂ) else 0

def visible {q : ℕ} (A : Matrix (Fin q) (Fin q) ℂ) (π : Fin q → ℂ) : ℂ :=
  ∑ a, ∑ b, A a b * π b

def Model.endpoint {q R : ℕ} (m : Model q R) (z : ℂ) (n : ℕ) : ℂ :=
  visible (NormedSpace.exp (n • m.tilted z)) (fun b => (m.preparation b : ℂ))

end C153.FiniteSampleCH

namespace C153.NormalizedCompactness

abbrev Coord (q R : ℕ) :=
  Σ s : Fin (q + 1),
    {r : ℤ // r ∈ Finset.Icc (-(((q - s.val) * R : ℕ) : ℤ)) (((q - s.val) * R : ℕ) : ℤ)}

local notation "LP" => LaurentPolynomial ℂ

def coordCoeff {q R : ℕ} (a : Coord q R → ℂ)
    (s : Fin (q + 1)) : LP :=
  ∑ r : {r : ℤ // r ∈ Finset.Icc (-(((q - s.val) * R : ℕ) : ℤ)) (((q - s.val) * R : ℕ) : ℤ)},
    LaurentPolynomial.C (a ⟨s, r⟩) * LaurentPolynomial.T r.val

def polyOfCoords {q R : ℕ} (a : Coord q R → ℂ) : LP[X] :=
  ∑ s : Fin (q + 1), Polynomial.monomial s.val (coordCoeff a s)

end C153.NormalizedCompactness

namespace C153.AnalyticComposition

open C153.NormalizedCompactness

def finiteEvalComplex {q R : ℕ} (a : Coord q R → ℂ) (z u : ℂ) : ℂ :=
  ∑ s : Fin (q + 1),
    ∑ r : {r : ℤ // r ∈ Finset.Icc (-(((q - s.val) * R : ℕ) : ℤ)) (((q - s.val) * R : ℕ) : ℤ)},
      a ⟨s, r⟩ * z ^ r.val * u ^ s.val

end C153.AnalyticComposition

namespace C153.AnnularLogLift

def strip (ρ : ℝ) : Set ℂ := {t | -ρ < t.re ∧ t.re < ρ}

def annulus (ρ : ℝ) : Set ℂ := {z | Real.exp (-ρ) < ‖z‖ ∧ ‖z‖ < Real.exp ρ}

def period : ℂ := 2 * (Real.pi : ℂ) * Complex.I

theorem zero_mem_strip {ρ : ℝ} (hρ : 0 < ρ) : (0 : ℂ) ∈ strip ρ := by
  simp [strip, hρ]

theorem exp_mem_annulus {ρ : ℝ} {t : ℂ} (ht : t ∈ strip ρ) :
    Complex.exp t ∈ annulus ρ := by
  change Real.exp (-ρ) < ‖Complex.exp t‖ ∧ ‖Complex.exp t‖ < Real.exp ρ
  rw [Complex.norm_exp]
  exact ⟨Real.exp_lt_exp.mpr ht.1, Real.exp_lt_exp.mpr ht.2⟩

theorem one_mem_annulus {ρ : ℝ} (hρ : 0 < ρ) : (1 : ℂ) ∈ annulus ρ := by
  simpa using exp_mem_annulus (zero_mem_strip hρ)

theorem exp_add_int_period (t : ℂ) (b : ℤ) :
    Complex.exp (t + b • period) = Complex.exp t := by
  simpa only [period, zsmul_eq_mul] using (Complex.exp_periodic.int_mul b) t

end C153.AnnularLogLift

namespace C153.AnnularWinding

open C153.AnnularLogLift

def circuit (x : ℝ) : ℂ := (x : ℂ) * period

@[fun_prop] theorem continuous_circuit : Continuous circuit := by unfold circuit; fun_prop

theorem exp_period : Complex.exp period = 1 := by
  simpa using exp_add_int_period 0 (1 : ℤ)

end C153.AnnularWinding

namespace C153.CircleWinding

open C153.AnnularLogLift C153.AnnularWinding unitInterval
local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

theorem exp_circuit_norm (x : ℝ) : ‖Complex.exp (circuit x)‖ = 1 := by
  simp [Complex.norm_exp, circuit, period, Complex.mul_re, Complex.mul_im]

/-- The normalized target has phase zero at the start of the unit-circle circuit. -/
theorem circleLoop_source (T : ℂ → ℂ) (hT1 : T 1 = 1) :
    (Complex.arg (T (Complex.exp (circuit ((0 : I) : ℝ)))) : Real.Angle) = 0 := by
  simp [circuit, hT1]

/-- The normalized target has phase zero at the end of the unit-circle circuit. -/
theorem circleLoop_target (T : ℂ → ℂ) (hT1 : T 1 = 1) :
    (Complex.arg (T (Complex.exp (circuit ((1 : I) : ℝ)))) : Real.Angle) = 0 := by
  simp [circuit, exp_period, hT1]

/-- Along the unit-circle circuit the nonzero target has a continuous phase in `Real.Angle`. -/
theorem circleLoop_continuous (T : ℂ → ℂ) (hTc : ContinuousOn T {z : ℂ | ‖z‖ = 1})
    (hT0 : ∀ z : ℂ, ‖z‖ = 1 → T z ≠ 0) :
    Continuous (fun t : I => (Complex.arg (T (Complex.exp (circuit (t : ℝ)))) : Real.Angle)) := by
  have htc : Continuous (fun t : I => T (Complex.exp (circuit (t : ℝ)))) :=
    hTc.comp_continuous (by fun_prop) (fun t => exp_circuit_norm _)
  apply continuous_iff_continuousAt.mpr
  intro t
  exact (Complex.continuousAt_arg_coe_angle (hT0 _ (exp_circuit_norm (t : ℝ)))).comp
    (f := fun t : I => T (Complex.exp (circuit (t : ℝ)))) htc.continuousAt

/-- The phase loop uses the target's values and continuity on the unit circle. -/
def circleLoop (T : ℂ → ℂ) (hTc : ContinuousOn T {z : ℂ | ‖z‖ = 1})
    (hT0 : ∀ z : ℂ, ‖z‖ = 1 → T z ≠ 0) (hT1 : T 1 = 1) :
    Path (0 : Real.Angle) 0 where
  toFun t := (Complex.arg (T (Complex.exp (circuit (t : ℝ)))) : Real.Angle)
  source' := circleLoop_source T hT1
  target' := circleLoop_target T hT1
  continuous_toFun := circleLoop_continuous T hTc hT0

local instance positiveCirclePeriodFact : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

def circleWinding (T : ℂ → ℂ) (hTc : ContinuousOn T {z : ℂ | ‖z‖ = 1})
    (hT0 : ∀ z : ℂ, ‖z‖ = 1 → T z ≠ 0) (hT1 : T 1 = 1) : ℤ :=
  letI := positiveCirclePeriodFact
  AddCircle.windingNumber (.of (.mk (circleLoop T hTc hT0 hT1)))

theorem circle_subset_annulus {ρ : ℝ} (hρ : 0 < ρ) :
    {z : ℂ | ‖z‖ = 1} ⊆ annulus ρ := by
  intro z hz
  change Real.exp (-ρ) < ‖z‖ ∧ ‖z‖ < Real.exp ρ
  rw [hz]
  simpa [annulus] using one_mem_annulus hρ

end C153.CircleWinding

-- Restore the accepted complex normed-space instance lane for the target statements.
attribute [instance] instCommCStarAlgebraComplex

namespace C153.GeneralTargetMargin

attribute [-instance] instCommCStarAlgebraComplex

theorem normalized_of_probability_characteristic {T : ℂ → ℂ} (p : PMF ℤ)
    (hchar : ∀ z : ℂ, ‖z‖ = 1 →
      T z = ∫ x : ℤ, z ^ x ∂p.toMeasure) : T 1 = 1 := by
  simpa using hchar 1 (by simp)

attribute [instance] instCommCStarAlgebraComplex

end C153.GeneralTargetMargin

namespace C153.GeneralAlgebraicity

open C153.NormalizedCompactness C153.FiniteSampleCH

theorem probability_target_local_algebraicity {q R : ℕ} (hq : 0 < q)
    (p : PMF ℤ) (T : ℂ → ℂ)
    (hT : AnalyticAt ℂ T 1)
    (hchar : ∀ z : ℂ, ‖z‖ = 1 →
      T z = ∫ x : ℤ, z ^ x ∂p.toMeasure)
    (m : ℕ → Model q R)
    (e : ℕ → ℝ) (he : ∀ j, 0 ≤ e j)
    (he0 : Tendsto e atTop (𝓝 0))
    (happrox : ∀ j, ∀ k ∈ Finset.range (q + 1), k ≠ 0 →
      ∀ z : ℂ, ‖z‖ = 1 →
        ‖(T z)^k - (m j).endpoint z k‖ ≤ e j) :
    ∃ a : Coord q R → ℂ, ∃ F : (LaurentPolynomial ℂ)[X],
      ∃ ε : ℝ, 0 < ε ∧ ‖a‖ = 1 ∧ F = polyOfCoords a ∧ F ≠ 0 ∧
        EqOn (fun z : ℂ => C153.AnalyticComposition.finiteEvalComplex a z
          (Complex.log (T z))) 0 (Metric.ball 1 ε) := by
  sorry

end C153.GeneralAlgebraicity

namespace C153.GeneralFullFloor

open C153.FiniteSampleCH C153.AnnularLogLift

theorem positive_fourier_floor_of_circle_winding {q R : ℕ} (hq : 0 < q)
    (p : PMF ℤ) (T : ℂ → ℂ) {σ : ℝ} (hσ : 0 < σ)
    (hT : AnalyticOnNhd ℂ T (annulus σ))
    (hTcircle : ∀ z : ℂ, ‖z‖ = 1 → T z ≠ 0)
    (hchar : ∀ z : ℂ, ‖z‖ = 1 →
      T z = ∫ x : ℤ, z ^ x ∂p.toMeasure)
    (hw : C153.CircleWinding.circleWinding T
      (hT.continuousOn.mono (C153.CircleWinding.circle_subset_annulus hσ))
      hTcircle
      (C153.GeneralTargetMargin.normalized_of_probability_characteristic p hchar)
      ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ m : Model q R,
      ∃ k ∈ Finset.range (q + 1), k ≠ 0 ∧
        ∃ z : ℂ, ‖z‖ = 1 ∧ δ < ‖(T z)^k - m.endpoint z k‖ := by
  sorry

end C153.GeneralFullFloor

namespace C153.PhysicalEndpointLaw

open Matrix Finset C153.FiniteSampleCH

def stepMass {q R : ℕ} (m : Model q R) (Ω : ℝ)
    (b a : Fin q) (r : ℤ) : ℝ :=
  m.rates a b r / Ω +
    if a = b ∧ r = 0 then 1 - m.exitRate b / Ω else 0

theorem stepMass_nonneg {q R : ℕ} (m : Model q R) (Ω : ℝ)
    (hΩ : 0 < Ω) (hΩb : ∀ b : Fin q, m.exitRate b ≤ Ω)
    (b a : Fin q) (r : ℤ) : 0 ≤ stepMass m Ω b a r := by
  unfold stepMass
  have hrate : 0 ≤ m.rates a b r / Ω :=
    div_nonneg (m.rates_nonneg a b r) hΩ.le
  split_ifs with h
  · have hhold : 0 ≤ 1 - m.exitRate b / Ω := by
      have hdiv : m.exitRate b / Ω ≤ 1 := (div_le_one hΩ).mpr (hΩb b)
      linarith
    linarith
  · simpa using hrate

theorem stepMass_total {q R : ℕ} (m : Model q R) (Ω : ℝ)
    (_hΩ : 0 < Ω) (b : Fin q) :
    ∑ a : Fin q, ∑ r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
      stepMass m Ω b a r = 1 := by
  have hzero : (0 : ℤ) ∈ Finset.Icc (-(R : ℤ)) (R : ℤ) := by simp
  have hbase :
      (∑ a : Fin q, ∑ r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
        m.rates a b r / Ω) = m.exitRate b / Ω := by
    simp [Model.exitRate, Finset.sum_div]
  have hhold :
      (∑ a : Fin q, ∑ r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ),
        if a = b ∧ r = 0 then 1 - m.exitRate b / Ω else 0) =
      1 - m.exitRate b / Ω := by
    have hnested (a : Fin q) (r : ℤ) :
        (if a = b ∧ r = 0 then 1 - m.exitRate b / Ω else 0) =
        if a = b then (if r = 0 then 1 - m.exitRate b / Ω else 0) else 0 := by
      by_cases hab : a = b <;> by_cases hr : r = 0 <;> simp [hab, hr]
    simp_rw [hnested]
    simp [hzero]
  calc
    ∑ a : Fin q, ∑ r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), stepMass m Ω b a r =
        m.exitRate b / Ω + (1 - m.exitRate b / Ω) := by
      simp only [stepMass, Finset.sum_add_distrib]
      rw [hbase, hhold]
    _ = 1 := by ring

def stepPMF {q R : ℕ} (m : Model q R) (Ω : ℝ)
    (hΩ : 0 < Ω) (hΩb : ∀ b : Fin q, m.exitRate b ≤ Ω)
    (b : Fin q) : PMF (Fin q × ℤ) := by
  classical
  let I : Finset ℤ := Finset.Icc (-(R : ℤ)) (R : ℤ)
  let f : Fin q × ℤ → ENNReal := fun p =>
    if p.2 ∈ I then ENNReal.ofReal (stepMass m Ω b p.1 p.2) else 0
  have hsum : ∑ p ∈ (Finset.univ : Finset (Fin q)).product I, f p = 1 := by
    calc
      (∑ p ∈ (Finset.univ : Finset (Fin q)).product I, f p) =
          ∑ a : Fin q, ∑ r ∈ I, f (a, r) := Finset.sum_product _ _ _
      _ = ∑ a : Fin q, ∑ r ∈ I, ENNReal.ofReal (stepMass m Ω b a r) := by
        apply Finset.sum_congr rfl
        intro a ha
        apply Finset.sum_congr rfl
        intro r hr
        simp [f, hr]
      _ = ENNReal.ofReal
          (∑ a : Fin q, ∑ r ∈ I, stepMass m Ω b a r) := by
        rw [ENNReal.ofReal_sum_of_nonneg]
        · apply Finset.sum_congr rfl
          intro a ha
          rw [ENNReal.ofReal_sum_of_nonneg]
          intro r hr
          exact stepMass_nonneg m Ω hΩ hΩb b a r
        · intro a ha
          exact Finset.sum_nonneg (fun r hr => stepMass_nonneg m Ω hΩ hΩb b a r)
      _ = 1 := by rw [stepMass_total m Ω hΩ b]; norm_num
  exact PMF.ofFinset f ((Finset.univ : Finset (Fin q)).product I) hsum (by
    intro p hp
    have hr : p.2 ∉ I := by
      intro h
      exact hp (Finset.mem_product.mpr ⟨Finset.mem_univ _, h⟩)
    simp [f, hr])

def initialPMF {q R : ℕ} (m : Model q R) : PMF (Fin q) :=
  PMF.ofFintype (fun b => ENNReal.ofReal (m.preparation b)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ => m.preparation_nonneg b)]
    rw [m.preparation_sum]
    norm_num)

def uniformizedStep {q R : ℕ} (m : Model q R) (Ω : ℝ)
    (hΩ : 0 < Ω) (hΩb : ∀ b : Fin q, m.exitRate b ≤ Ω)
    (s : ℤ × Fin q) : PMF (ℤ × Fin q) :=
  (stepPMF m Ω hΩ hΩb s.2).map (fun ar => (s.1 + ar.2, ar.1))

def tickStateLaw {q R : ℕ} (m : Model q R) (Ω : ℝ)
    (hΩ : 0 < Ω) (hΩb : ∀ b : Fin q, m.exitRate b ≤ Ω) :
    ℕ → PMF (ℤ × Fin q)
  | 0 => (initialPMF m).map (fun b => (0,b))
  | k + 1 => (tickStateLaw m Ω hΩ hΩb k).bind
      (uniformizedStep m Ω hΩ hΩb)

def poissonizedDisplacementLaw {q R : ℕ} (m : Model q R) (Ω : ℝ)
    (hΩ : 0 < Ω) (hΩb : ∀ b : Fin q, m.exitRate b ≤ Ω) : PMF ℤ := by
  let rate : NNReal := ⟨Ω, hΩ.le⟩
  letI : MeasureTheory.IsProbabilityMeasure (ProbabilityTheory.poissonMeasure rate) := inferInstance
  exact ((ProbabilityTheory.poissonMeasure rate).toPMF).bind
    (fun k => (tickStateLaw m Ω hΩ hΩb k).map Prod.fst)

def physicalUniformRate {q R : ℕ} (m : Model q R) : ℝ :=
  1 + ∑ b : Fin q, m.exitRate b

theorem physicalUniformRate_pos {q R : ℕ} (m : Model q R) :
    0 < physicalUniformRate m := by
  have hexit_nonneg (b : Fin q) : 0 ≤ m.exitRate b := by
    unfold Model.exitRate
    apply Finset.sum_nonneg
    intro a ha
    apply Finset.sum_nonneg
    intro r hr
    exact m.rates_nonneg a b r
  unfold physicalUniformRate
  have hsum : 0 ≤ ∑ b : Fin q, m.exitRate b :=
    Finset.sum_nonneg (fun b hb => hexit_nonneg b)
  linarith

theorem physicalUniformRate_exit_le {q R : ℕ} (m : Model q R)
    (b : Fin q) : m.exitRate b ≤ physicalUniformRate m := by
  have hexit_nonneg (a : Fin q) : 0 ≤ m.exitRate a := by
    unfold Model.exitRate
    apply Finset.sum_nonneg
    intro c hc
    apply Finset.sum_nonneg
    intro r hr
    exact m.rates_nonneg c a r
  have hle : m.exitRate b ≤ ∑ a : Fin q, m.exitRate a :=
    Finset.single_le_sum (fun a ha => hexit_nonneg a) (Finset.mem_univ b)
  unfold physicalUniformRate
  linarith

def physicalDisplacementLaw {q R : ℕ} (m : Model q R) : PMF ℤ :=
  poissonizedDisplacementLaw m (physicalUniformRate m)
    (physicalUniformRate_pos m) (physicalUniformRate_exit_le m)

end C153.PhysicalEndpointLaw

namespace C153.PhysicalTimeK

open C153.FiniteSampleCH C153.PhysicalEndpointLaw

def scaledModel {q R : ℕ} (m : Model q R) (k : ℕ) : Model q R where
  rates := fun a b r => (k : ℝ) * m.rates a b r
  rates_nonneg := by
    intro a b r
    exact mul_nonneg (Nat.cast_nonneg k) (m.rates_nonneg a b r)
  rates_support := by
    intro a b r hr
    simp [m.rates_support a b r hr]
  preparation := m.preparation
  preparation_nonneg := m.preparation_nonneg
  preparation_sum := m.preparation_sum

def physicalTimeLaw {q R : ℕ} (m : Model q R) (k : ℕ) : PMF ℤ :=
  physicalDisplacementLaw (scaledModel m k)

end C153.PhysicalTimeK

namespace C153.FourierTV

open MeasureTheory

def tvDistance (p r : PMF ℤ) : ℝ :=
  (1 / ((2 : ℕ) : ℝ) : ℝ) * ∑' x : ℤ, |(p x).toReal - (r x).toReal|

end C153.FourierTV

namespace C153.GeneralTV

open C153.FiniteSampleCH C153.FourierTV C153.AnnularLogLift

/-- The law of the sum of two independent integer variables. -/
def sumLaw (p r : PMF ℤ) : PMF ℤ :=
  p.bind (fun a => r.map (fun b => a + b))

/-- The law of the sum of `k` independent increments with common law `p`. -/
def convolutionPower (p : PMF ℤ) (k : ℕ) : PMF ℤ :=
  Nat.rec (PMF.pure 0) (fun _ previous => sumLaw p previous) k

/-- A fixed analytic probability target with a circle point gap and nonzero winding
has a strictly positive first-`q` total-variation floor against the physical integer-time
endpoint laws of all `q`-state models of a fixed finite range. -/
theorem positive_tv_floor_of_circle_winding {q R : ℕ} (hq : 0 < q)
    (p : PMF ℤ) (T : ℂ → ℂ) {σ : ℝ} (hσ : 0 < σ)
    (hT : AnalyticOnNhd ℂ T (annulus σ))
    (hTcircle : ∀ z : ℂ, ‖z‖ = 1 → T z ≠ 0)
    (hchar : ∀ z : ℂ, ‖z‖ = 1 → T z = ∫ x : ℤ, z ^ x ∂p.toMeasure)
    (hw : C153.CircleWinding.circleWinding T
      (hT.continuousOn.mono (C153.CircleWinding.circle_subset_annulus hσ))
      hTcircle
      (C153.GeneralTargetMargin.normalized_of_probability_characteristic p hchar) ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ m : Model q R,
      ∃ k ∈ Finset.range (q + 1), k ≠ 0 ∧
        ε < tvDistance (convolutionPower p k) (C153.PhysicalTimeK.physicalTimeLaw m k) := by
  sorry

end C153.GeneralTV
