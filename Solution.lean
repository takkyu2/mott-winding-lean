module

public import PublicSpec
public import Specification
public import Winding.Combined
public import Winding.MacroUniform
public import Winding.MacroPair
public import Winding.RouteMain
public import Winding.MacroStrong
public import Winding.TagMain
public import Winding.TagFixed
public import Winding.JointMain

/-! # Three-dimensional Bose–Hubbard per-cycle winding and counterflow cancellation

All twenty-five public theorems in `MottWinding` are proved unconditionally from
the canonical labelled path-integral library (`Mott/` and `Winding/`) without
importing `Challenge`. The standalone specification module `PublicSpec` matches
`Challenge` definition-for-definition, and the internal bridge below identifies
the three recursive list definitions (`legal`, `ordered`, `clocks`) with those
in `Winding.TimeStatement` and `Winding.TimedStatement`.
-/

@[expose] public section
noncomputable section

namespace MottWinding

private theorem legal_eq {L : ℕ} (x : Mott.Named L) (v : List (Mott.Wind.Spec.Hop L)) :
    MottWinding.legal x v = Mott.Wind.Spec.legal x v := by
  induction v generalizing x with
  | nil => rfl
  | cons e tail ih =>
    change (x e.2 = Mott.src e.1 ∧
        MottWinding.legal (Mott.Wind.Spec.updateLabel x e) tail) =
      (x e.2 = Mott.src e.1 ∧
        Mott.Wind.Spec.legal (Mott.Wind.Spec.updateLabel x e) tail)
    rw [ih]

private theorem ordered_eq {L : ℕ} (U t β : ℝ) (x : Mott.Named L) (v : List (Mott.Wind.Spec.Hop L)) :
    MottWinding.ordered U t β x v = Mott.Wind.Spec.ordered U t β x v := by
  induction v generalizing β x with
  | nil => rfl
  | cons e tail ih =>
    change (if x e.2 = Mott.src e.1 then
        ∫ u in (0:ℝ)..β, Real.exp (-(β - u) * U * Mott.potential (Mott.occupation x)) *
          t * MottWinding.ordered U t u (Mott.Wind.Spec.updateLabel x e) tail
      else 0) =
      (if x e.2 = Mott.src e.1 then
        ∫ u in (0:ℝ)..β, Real.exp (-(β - u) * U * Mott.potential (Mott.occupation x)) *
          t * Mott.Wind.Spec.ordered U t u (Mott.Wind.Spec.updateLabel x e) tail
      else 0)
    by_cases h : x e.2 = Mott.src e.1
    · simp only [h, ↓reduceIte]
      exact congrArg (fun f => intervalIntegral f 0 β MeasureTheory.volume)
        (funext fun u => congrArg _ (ih u _))
    · simp only [h, ↓reduceIte]

private theorem clocks_eq {L : ℕ} (U t β : ℝ) (x : Mott.Named L) (v : List (Mott.Wind.Spec.Hop L))
    (u : Fin v.length → ℝ) :
    MottWinding.clocks U t β x v u = Mott.Wind.Spec.clocks U t β x v u := by
  induction v generalizing β x with
  | nil => rfl
  | cons e tail ih =>
    change (if x e.2 = Mott.src e.1 ∧ 0 < u 0 ∧ u 0 < β then
        Real.exp (-(β - u 0) * U * Mott.potential (Mott.occupation x)) * t *
          MottWinding.clocks U t (u 0) (Mott.Wind.Spec.updateLabel x e) tail
            (fun j => u j.succ)
      else 0) =
      (if x e.2 = Mott.src e.1 ∧ 0 < u 0 ∧ u 0 < β then
        Real.exp (-(β - u 0) * U * Mott.potential (Mott.occupation x)) * t *
          Mott.Wind.Spec.clocks U t (u 0) (Mott.Wind.Spec.updateLabel x e) tail
            (fun j => u j.succ)
      else 0)
    by_cases h : x e.2 = Mott.src e.1 ∧ 0 < u 0 ∧ u 0 < β
    · simp only [h]
      exact congrArg _ (ih (u 0) _ _)
    · simp only [h, ↓reduceIte]

private theorem legal_fn_eq {L : ℕ} :
    @MottWinding.legal L = @Mott.Wind.Spec.legal L :=
  funext fun x => funext fun v => legal_eq x v

private theorem ordered_fn_eq {L : ℕ} :
    @MottWinding.ordered L = @Mott.Wind.Spec.ordered L :=
  funext fun U => funext fun t => funext fun β => funext fun x => funext fun v =>
    ordered_eq U t β x v

private theorem pathMass_fn_eq {L : ℕ} :
    @MottWinding.pathMass L = @Mott.Wind.Spec.pathMass L := by
  funext U t β p
  change (if Mott.Wind.Spec.endpoint p.2.1 p.2.2 = p.2.1 ∘ p.1 then
      MottWinding.ordered U t β p.2.1 p.2.2 / (Nat.factorial (L^3) * Mott.Z L (t/U) (β*U))
    else 0) =
    (if Mott.Wind.Spec.endpoint p.2.1 p.2.2 = p.2.1 ∘ p.1 then
      Mott.Wind.Spec.ordered U t β p.2.1 p.2.2 / (Nat.factorial (L^3) * Mott.Z L (t/U) (β*U))
    else 0)
  rw [ordered_eq]

private theorem stampDensity_fn_eq {L : ℕ} :
    @MottWinding.stampDensity L = @Mott.Wind.Spec.stampDensity L := by
  funext U t β z
  change (if Mott.Wind.Spec.endpoint z.1.2.1 z.1.2.2 = z.1.2.1 ∘ z.1.1 then
      (Nat.factorial (L^3) * Mott.Z L (t/U) (β*U))⁻¹ *
        MottWinding.clocks U t β z.1.2.1 z.1.2.2 z.2
    else 0) =
    (if Mott.Wind.Spec.endpoint z.1.2.1 z.1.2.2 = z.1.2.1 ∘ z.1.1 then
      (Nat.factorial (L^3) * Mott.Z L (t/U) (β*U))⁻¹ *
        Mott.Wind.Spec.clocks U t β z.1.2.1 z.1.2.2 z.2
    else 0)
  rw [clocks_eq]

private theorem timedGibbs_fn_eq (L : ℕ) :
    MottWinding.timedGibbs L = Mott.Wind.Spec.timedGibbs L := by
  funext U t β
  change (Mott.Wind.Spec.timedBase L).withDensity
      (fun z => ENNReal.ofReal (MottWinding.stampDensity U t β z)) =
    (Mott.Wind.Spec.timedBase L).withDensity
      (fun z => ENNReal.ofReal (Mott.Wind.Spec.stampDensity U t β z))
  rw [stampDensity_fn_eq]

private theorem timedI_fn_eq (L : ℕ) :
    MottWinding.timedI L = Mott.Wind.Spec.timedI L := by
  funext U t β i
  change (∫ z, Mott.Wind.Spec.pathSelf i z.1 ∂MottWinding.timedGibbs L U t β) =
    (∫ z, Mott.Wind.Spec.pathSelf i z.1 ∂Mott.Wind.Spec.timedGibbs L U t β)
  rw [timedGibbs_fn_eq]

private theorem timedJ_fn_eq (L : ℕ) :
    MottWinding.timedJ L = Mott.Wind.Spec.timedJ L := by
  funext U t β i
  change (∫ z, Mott.Wind.Spec.pathCross i z.1 ∂MottWinding.timedGibbs L U t β) =
    (∫ z, Mott.Wind.Spec.pathCross i z.1 ∂Mott.Wind.Spec.timedGibbs L U t β)
  rw [timedGibbs_fn_eq]

private theorem admissible_fn_eq {L : ℕ} :
    @MottWinding.admissible L = @Mott.Wind.Spec.admissible L := by
  funext β z
  change (StrictAnti z.2 ∧ (∀ j, z.2 j ∈ Set.Ioo (0:ℝ) β) ∧
      MottWinding.legal z.1.2.1 z.1.2.2 ∧
      Mott.Wind.Spec.endpoint z.1.2.1 z.1.2.2 = z.1.2.1 ∘ z.1.1 ∧
      ∀ i : Mott.Axis, (∀ A ∈ Mott.Wind.cycles z.1.1, ∃ k : ℤ, Mott.Wind.Spec.pathLift i z.1 A = L * k) ∧
        ∃ k : ℤ, (z.1.2.2.map fun e => Mott.step e.1 i).sum = L * k ∧ Mott.Wind.Spec.totalTurns i z.1 = k) =
    (StrictAnti z.2 ∧ (∀ j, z.2 j ∈ Set.Ioo (0:ℝ) β) ∧
      Mott.Wind.Spec.legal z.1.2.1 z.1.2.2 ∧
      Mott.Wind.Spec.endpoint z.1.2.1 z.1.2.2 = z.1.2.1 ∘ z.1.1 ∧
      ∀ i : Mott.Axis, (∀ A ∈ Mott.Wind.cycles z.1.1, ∃ k : ℤ, Mott.Wind.Spec.pathLift i z.1 A = L * k) ∧
        ∃ k : ℤ, (z.1.2.2.map fun e => Mott.step e.1 i).sum = L * k ∧ Mott.Wind.Spec.totalTurns i z.1 = k)
  rw [legal_eq]

private theorem timedLaw_eq : MottWinding.TimedLaw = Mott.Wind.Spec.TimedLaw := by
  unfold MottWinding.TimedLaw Mott.Wind.Spec.TimedLaw
  simp only [timedGibbs_fn_eq, stampDensity_fn_eq, pathMass_fn_eq, admissible_fn_eq,
    timedI_fn_eq, timedJ_fn_eq]
  rfl

private theorem timedWQ_eq : MottWinding.TimedWQ = Mott.Wind.Spec.TimedWQ := by
  unfold MottWinding.TimedWQ Mott.Wind.Spec.TimedWQ
  simp only [timedGibbs_fn_eq, timedI_fn_eq, timedJ_fn_eq]
  rfl

private theorem timedCancellation_eq :
    MottWinding.TimedCancellation = Mott.Wind.Spec.TimedCancellation := by
  unfold MottWinding.TimedCancellation Mott.Wind.Spec.TimedCancellation
  simp only [timedGibbs_fn_eq, timedI_fn_eq, timedJ_fn_eq]
  rfl

private theorem giantCancellation_eq :
    MottWinding.GiantCancellation = Mott.Wind.Spec.GiantCancellation := by
  unfold MottWinding.GiantCancellation Mott.Wind.Spec.GiantCancellation
  simp only [timedGibbs_fn_eq]
  rfl

private theorem pathLaw_eq : MottWinding.PathLaw = Mott.Wind.Spec.PathLaw := by
  unfold MottWinding.PathLaw Mott.Wind.Spec.PathLaw
  simp only [pathMass_fn_eq]
  rfl

private theorem orderedTime_eq :
    MottWinding.OrderedTime = Mott.Wind.Spec.OrderedTime := by
  unfold MottWinding.OrderedTime Mott.Wind.Spec.OrderedTime
  simp only [ordered_fn_eq, pathMass_fn_eq, legal_fn_eq]
  rfl

private theorem fullSupport_eq :
    MottWinding.FullSupport = Mott.Wind.Spec.FullSupport := by
  unfold MottWinding.FullSupport Mott.Wind.Spec.FullSupport
  simp only [pathMass_fn_eq]
  rfl

private theorem macroMoment_eq :
    MottWinding.MacroMoment = Mott.Wind.Spec.MacroMoment := by
  unfold MottWinding.MacroMoment Mott.Wind.Spec.MacroMoment
  simp only [timedGibbs_fn_eq]
  rfl

private theorem macroPair_eq :
    MottWinding.MacroPair = Mott.Wind.Spec.MacroPair := by
  unfold MottWinding.MacroPair Mott.Wind.Spec.MacroPair
  simp only [timedGibbs_fn_eq]
  rfl

private theorem macroWinding_eq :
    MottWinding.MacroWinding = Mott.Wind.Spec.MacroWinding := by
  unfold MottWinding.MacroWinding Mott.Wind.Spec.MacroWinding
  simp only [timedGibbs_fn_eq]
  rfl

private theorem macroCancellation_eq :
    MottWinding.MacroCancellation = Mott.Wind.Spec.MacroCancellation := by
  unfold MottWinding.MacroCancellation Mott.Wind.Spec.MacroCancellation
  simp only [timedGibbs_fn_eq]
  rfl

private theorem taggedWinding_eq :
    MottWinding.TaggedWinding = Mott.Wind.Spec.TaggedWinding := by
  unfold MottWinding.TaggedWinding Mott.Wind.Spec.TaggedWinding
  simp only [timedGibbs_fn_eq]
  rfl

private theorem fixedTags_eq :
    MottWinding.FixedTags = Mott.Wind.Spec.FixedTags := by
  unfold MottWinding.FixedTags Mott.Wind.Spec.FixedTags
  simp only [timedGibbs_fn_eq]
  rfl

private theorem jointWinding_eq :
    MottWinding.JointWinding = Mott.Wind.Spec.JointWinding := by
  unfold MottWinding.JointWinding Mott.Wind.Spec.JointWinding
    MottWinding.JointAxis Mott.Wind.Spec.JointAxis
  simp only [timedGibbs_fn_eq, timedI_fn_eq, timedJ_fn_eq]
  rfl

/-- Constructs `timedGibbs` and proves normalization, positive-density support, integrability, character identity, and twist curvature. -/
theorem timed_law : TimedLaw := timedLaw_eq.mpr Mott.Wind.Time.timed_law

/-- Proves uniform per-cycle winding, exponential cancellation, macroscopic-cycle probability, and coexistence on continuous-time histories. -/
theorem timed_wq : TimedWQ := timedWQ_eq.mpr Mott.Wind.Time.timed_wq

/-- Isolates the exact neutral opposite-winding event on continuous-time histories with probability, moment, and remainder bounds. -/
theorem timed_cancellation : TimedCancellation :=
  timedCancellation_eq.mpr Mott.Wind.Time.timed_cancellation

/-- Restricts both winding moments on continuous-time histories to the macroscopic-cycle event while retaining exact neutral opposition. -/
theorem giant_cancellation : GiantCancellation :=
  giantCancellation_eq.mpr Mott.Wind.Time.giant_cancellation

/-- Constructs the pure hop-list Gibbs measure `pathGibbs` and proves normalization, marginals, integrability, and free-energy curvature. -/
theorem path_law : PathLaw := pathLaw_eq.mpr Mott.Wind.Time.path_law

/-- Proves uniform per-cycle winding, strict finite-volume positivity, exponential cancellation, and coexistence on pure hop-list histories. -/
theorem ordered_wq : OrderedWQ := Mott.Wind.Time.ordered_wq

/-- Identifies the physical untwisted and Peierls-twisted Hamiltonians with their rescaled counterparts and proves the cycle-character trace formula. -/
theorem model : Identification := Mott.Wind.identification

/-- Establishes the finite-volume discrete-history identities for all positive system sizes and nonnegative hopping, including twist curvature. -/
theorem finite : Finite := Mott.Wind.physical_finite

/-- Proves the uniform dimensionless winding-cancellation predicate with universal constants C, c, and s₀ chosen before s. -/
theorem wq : WQ := Mott.Wind.winding_uniform

/-- Proves the quantitative uniform theorem with a single r-independent volume threshold L₀(s) bounding P₂, giantMass, and cancellation ratios. -/
theorem uniform : Uniform := Mott.Wind.quantitative

/-- Deduces the fixed-parameter dimensionless winding-cancellation theorem as a corollary of the uniform bound. -/
theorem w3 : W3 := Mott.Wind.winding_fixed_of_uniform

/-- States fixed-parameter winding cancellation and macroscopic-cycle coexistence directly in physical couplings U, t, and β = s U / (2 t²). -/
theorem fixed_parameters : Physical := Mott.Wind.physical_parameters

/-- Proves the discrete-sum formulation of exact neutral counterflow with probability, self-moment, remainder bounds, and explicit witnesses. -/
theorem exact_event : CancellationEvent := Mott.Wind.exact_cancellation

/-- Formulates the finite-volume discrete-history expectations, twist curvature, exponential moments, and character identity as Bochner integrals. -/
theorem integrals : IntegralLaw := Mott.Wind.integral_law

/-- Combines uniform ratio convergence, coexistence, macroscopic-cycle probability, non-neutral tail, and neutral-opposition set integrals on `gibbs`. -/
theorem uniform_integrals : IntegralUniform := Mott.Wind.integral_uniform

/-- Proves interval integrability of the physical Duhamel recursion and shows that erasing waiting letters preserves probabilities and winding means. -/
theorem ordered_time : OrderedTime := orderedTime_eq.mpr Mott.Wind.Time.ordered_time

/-- Establishes extended-real lower and upper thermodynamic limits of I_L / L and J_L / L together with I_L + J_L → 0 and J_L / I_L → -1. -/
theorem physical_limits : PhysicalLimits := Mott.Wind.physical_limits

/-- Proves that at positive hopping every prescribed configuration, permutation, and integer winding 3-vector assignment carries positive probability. -/
theorem full_support : FullSupport := fullSupport_eq.mpr Mott.Wind.Time.full_support

/-- Proves a uniform linear lower bound on the squared winding sum restricted solely to macroscopic cycles of size at least δ L³. -/
theorem macro_moment : MacroMoment := macroMoment_eq.mpr Mott.Wind.macroscopic_moment

/-- Establishes simultaneous macroscopic size, order-√L winding on the same cycle, and exact neutrality with inverse-volume probability and exact cancellation. -/
theorem macro_pair : MacroPair := macroPair_eq.mpr Mott.Wind.Time.macro_pair

/-- Proves a volume-independent positive probability that a single macroscopic cycle of size at least δ L³ winds by at least b √L. -/
theorem macro_winding : MacroWinding := macroWinding_eq.mpr Mott.Wind.ScaleChoice.macro_winding

/-- Combines volume-independent positive probability of a winding macroscopic cycle with exact all-axis neutrality and exponentially small per-cycle residuals. -/
theorem macro_cancellation : MacroCancellation :=
  macroCancellation_eq.mpr Mott.Wind.Time.macro_cancellation

/-- Proves that any prescribed particle subset of size at most δ L³ / 2 belongs to a single neutral winding macroscopic cycle with equal signed probabilities. -/
theorem tagged_winding : TaggedWinding := taggedWinding_eq.mpr Mott.Wind.Tags.tagged_winding

/-- Fixes any positive number k of distinct particle labels and establishes volume-uniform equal positive probabilities for both winding signs. -/
theorem fixed_tags : FixedTags := fixedTags_eq.mpr Mott.Wind.Tags.fixed_tags

/-- Combines physical curvature, both cancellation ratios, macroscopic same-cycle winding probability, and prescribed-label bounds under shared thresholds. -/
theorem joint_winding : JointWinding := jointWinding_eq.mpr Mott.Wind.Time.joint_winding

end MottWinding
