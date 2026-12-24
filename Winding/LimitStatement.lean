module

public import Specification
public import Mathlib.Data.EReal.Basic

/-! # Thermodynamic limits in physical units with extended-real extremal limits -/

@[expose] public section
noncomputable section
open Filter
open scoped Topology
namespace Mott.Wind.Spec

/-- Extended reals allow for divergent I/L and J/L. All limits are in L
alone. The lower bounds also hold for each sufficiently large integer L. -/
def PhysicalLimits : Prop :=
  ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, s₀ ≤ s → ∃ R a C d : ℝ,
    0 < R ∧ 0 < a ∧ 0 < C ∧ 0 < d ∧
    ∀ U t : ℝ, 0 < U → 0 < t → t/U ≤ R →
      let r := t/U
      let β := s*U/(2*t^2)
      let B := β*U
      0 < β ∧ 2*β*t^2/U = s ∧ Coexist U s r ∧
      (∀ᶠ L : ℕ in atTop, d ≤ giantMass L r B d ∧
        ∀ i : Axis, a ≤ I L r B i / L ∧ J L r B i / L ≤ -(a/2) ∧
          (I L r B i + J L r B i) / L = β*helicity L U r β i ∧
          0 ≤ β*helicity L U r β i ∧
          β*helicity L U r β i ≤ C*Real.exp (-(L:ℝ)) / L) ∧
      ∀ i : Axis,
        0 < liminf (fun L : ℕ => (↑(I L r B i / L) : EReal)) atTop ∧
        limsup (fun L : ℕ => (↑(J L r B i / L) : EReal)) atTop < 0 ∧
        Tendsto (fun L : ℕ => I L r B i + J L r B i) atTop (𝓝 0) ∧
        Tendsto (fun L : ℕ => J L r B i / I L r B i) atTop (𝓝 (-1))

end Mott.Wind.Spec
