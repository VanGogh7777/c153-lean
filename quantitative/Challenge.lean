/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/

module

public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Tactic

/-! C153 v0.11, Theorems 2 and 3, the explicit lower bound and prepared ring. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace C153.FiniteSampleCH

open Finset

structure Model (q R : ℕ) where
  rates : Fin q → Fin q → ℤ → ℝ
  rates_nonneg : ∀ a b r, 0 ≤ rates a b r
  rates_support : ∀ a b r, r < -(R : ℤ) ∨ (R : ℤ) < r → rates a b r = 0
  preparation : Fin q → ℝ
  preparation_nonneg : ∀ b, 0 ≤ preparation b
  preparation_sum : ∑ b, preparation b = 1

def Model.exitRate {q R : ℕ} (m : Model q R) (b : Fin q) : ℝ :=
  ∑ a, ∑ r ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), m.rates a b r

end C153.FiniteSampleCH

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

namespace C153.NoisyTargetPMF

open MeasureTheory

def poissonPMF (r : NNReal) : PMF ℕ :=
  (ProbabilityTheory.poissonMeasure r).toPMF

def noisyShiftLaw (D : ℝ) (hD : 0 ≤ D) (k : ℕ) : PMF ℤ :=
  let r : NNReal := ⟨(k : ℝ) * D, mul_nonneg (Nat.cast_nonneg k) hD⟩
  (poissonPMF r).bind (fun a : ℕ =>
    (poissonPMF r).map (fun b : ℕ => (k : ℤ) + (a : ℤ) - (b : ℤ)))

end C153.NoisyTargetPMF

namespace C153.FourierTV

open MeasureTheory

def tvDistance (p r : PMF ℤ) : ℝ :=
  (1 / ((2 : ℕ) : ℝ) : ℝ) * ∑' x : ℤ, |(p x).toReal - (r x).toReal|

end C153.FourierTV

namespace C153.Memory

open Asymptotics Filter Finset
open scoped BigOperators ENNReal Topology
open C153.FiniteSampleCH C153.FourierTV C153.NoisyTargetPMF C153.PhysicalTimeK

/-- The number of sampled Fourier nodes in Appendix A. -/
def witnessNodes (R q : ℕ) : ℕ := (q + 1) * (R * q + 1)

/-- The order of the spatial quotient, with the literal Appendix A ceiling. -/
noncomputable def witnessModulus (R : ℕ) (D : ℝ) (q : ℕ) : ℕ :=
  ⌈((128 : ℕ) : ℝ) * (1 + D) * (q : ℝ) * (witnessNodes R q : ℝ) ^ 2⌉₊

/-- The minimum product of integer distances in (A1) occurs in the denominator of `K`. -/
noncomputable def witnessK (R : ℕ) (D W : ℝ) (q : ℕ) : ℝ :=
  ((2 : ℕ) : ℝ) * witnessNodes R q * (q + 1) * q.factorial *
    (witnessModulus R D q : ℝ) ^ (witnessNodes R q + q - 1) / W

/-- The quantitative error floor from (A2) using the supplied minimum product `W`. -/
noncomputable def witnessError (R : ℕ) (D W : ℝ) (q : ℕ) : ℝ :=
  (((2 : ℕ) : ℝ) * witnessK R D W q * (((32 : ℕ) : ℝ) * (witnessModulus R D q : ℝ) * q) ^ q *
    (((2 : ℕ) : ℝ) ^ q - 1))⁻¹

/-- The integer band for the Hermite interpolation in (A1). -/
def witnessBand (R q : ℕ) : Finset ℤ := Icc (-(R : ℤ) * q) ((R : ℤ) * q)

/-- Multiplicity `q + 1 - ceil (|s| / R)` from (A1). -/
noncomputable def witnessMultiplicity (R q : ℕ) (s : ℤ) : ℕ :=
  q + 1 - ⌈(s.natAbs : ℝ) / (R : ℝ)⌉₊

/-- The product at the center `r`, omitting that center. -/
noncomputable def witnessProductAt (R q : ℕ) (r : ℤ) : ℝ :=
  ∏ s ∈ (witnessBand R q).erase r, ((s - r).natAbs : ℝ) ^ witnessMultiplicity R q s

theorem band_nonempty (R q : ℕ) : (witnessBand R q).Nonempty :=
  ⟨0, Finset.mem_Icc.mpr
    ⟨Int.mul_nonpos_of_nonpos_of_nonneg (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg R))
      (Int.natCast_nonneg q), Int.mul_nonneg (Int.natCast_nonneg R) (Int.natCast_nonneg q)⟩⟩

/-- The minimum `W` in (A1). -/
noncomputable def witnessProduct (R q : ℕ) : ℝ :=
  (witnessBand R q).inf' (band_nonempty R q) (witnessProductAt R q)

/-- The manuscript's uniform endpoint accuracy for a fixed phase count and jump radius. -/
def PhaseFeasible (R : ℕ) (D : ℝ) (hD : 0 ≤ D) (ε : ℝ) (q : ℕ) : Prop :=
  0 < q ∧ ∃ model : Model q R, ∀ n : ℕ, 1 ≤ n →
    tvDistance (physicalTimeLaw model n) (noisyShiftLaw D hD n) ≤ ε

/-- The least feasible physical count, taking the total value zero when the set is empty. -/
noncomputable def minimumPhases (R : ℕ) (D : ℝ) (hD : 0 ≤ D) (ε : ℝ) : ℕ := by
  classical
  exact if h : ∃ q, PhaseFeasible R D hD ε q then Nat.find h else 0

theorem noisy_shift_explicit_finite_floor {q R : ℕ} (model : Model q R)
    (D : ℝ) (hq : 0 < q) (hR : 0 < R) (hD : 0 < D) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ q ∧
      witnessError R D (witnessProduct R q) q ≤
        tvDistance (physicalTimeLaw model n) (noisyShiftLaw D hD.le n) := by
  sorry

theorem noisy_shift_certificate_asymptotics {R : ℕ} (hR : 0 < R)
    {D : ℝ} (hD : 0 < D) :
    (∀ q : ℕ, 0 < q → 0 < witnessError R D (witnessProduct R q) q) ∧
      (fun q : ℕ => Real.log (witnessError R D (witnessProduct R q) q)⁻¹ -
        4 * (R : ℝ) * (q : ℝ) ^ 2 * Real.log q)
        =O[atTop] (fun q : ℕ => (q : ℝ) ^ 2) := by
  sorry

theorem minimum_phases_memory_lower_bound {R : ℕ} (hR : 0 < R) {D : ℝ} (hD : 0 < D) :
    ENNReal.ofReal (1 / Real.sqrt (2 * R)) ≤
      liminf (fun ε => ENNReal.ofReal ((minimumPhases R D hD.le ε : ℝ) *
        Real.sqrt (Real.log (Real.log (1 / ε)) / Real.log (1 / ε)))) (𝓝[>] (0 : ℝ)) := by
  sorry

end C153.Memory

namespace C153.PreparedRing

open C153.FiniteSampleCH C153.FourierTV C153.NoisyTargetPMF C153.PhysicalTimeK

theorem prepared_autonomous_ring_endpoint {q : ℕ} (hq3 : 3 ≤ q) (ho : Odd q)
    (D : ℝ) (hD : 0 < D) :
    ∃ m : Model q 1,
      (∀ (a b : Fin q) (r : ℤ),
        m.rates a b r =
          (if a.val = (b.val + 1) % q ∧ r = (if b.val + 1 = q then 1 else 0)
            then (q : ℝ) else 0) +
          (if a = b ∧ r = 1 then D else 0) + (if a = b ∧ r = -1 then D else 0)) ∧
      (∀ b : Fin q, m.preparation b = if b.val = (q - 1) / 2 then 1 else 0) ∧
      ∀ n : ℕ, 0 < n →
        tvDistance (physicalTimeLaw m n) (noisyShiftLaw D hD.le n) ≤
          43 / (9 * (q : ℝ) * Real.sqrt (D * n)) + 2 / (D * q) := by
  sorry

end C153.PreparedRing
