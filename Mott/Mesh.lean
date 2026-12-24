module

public import Mott.Canonical
public import Mott.Synchronous

/-! # A common finite mesh for the canonical trace and permutation law
The substep count tends to infinity at fixed torus and fixed layer count. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace Filter
open scoped Topology Matrix.Norms.Operator

namespace Mott

variable {S : Type} [Fintype S] [DecidableEq S] {p : ℕ}

def mesh (p M n : ℕ) (h w : ℝ) (B : Matrix S S ℝ) : Matrix (Config S p) (Config S p) ℝ :=
  (slice p h B (w / n) ^ n) ^ M

def symTrace (K : Matrix (Config S p) (Config S p) ℝ) : ℝ :=
  (∑ σ, insertedTrace K σ) / (p.factorial : ℝ)

theorem mesh_limit [Nonempty S] (p M : ℕ) (h w : ℝ) (B : Matrix S S ℝ) :
    Tendsto (fun n => mesh p M n h w B) atTop (𝓝 (exp ((M * w) • drift p h B))) := by
  have hm := (slice_limit p h w B).pow M
  rw [← Matrix.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul] at hm
  exact hm

omit [DecidableEq S] in
theorem continuous_inserted (σ : Wiring p) :
    Continuous (fun K : Matrix (Config S p) (Config S p) ℝ => insertedTrace K σ) :=
  continuous_finsetSum _ fun x _ => continuous_id.matrix_elem x (x ∘ σ)

omit [DecidableEq S] in
theorem continuous_symTrace :
    Continuous (fun K : Matrix (Config S p) (Config S p) ℝ => symTrace K) :=
  (continuous_finsetSum _ fun σ _ => continuous_inserted σ).div_const _

/-- Unnormalized same-cycle mass for a distinct uniform pair. -/
def pairTrace (K : Matrix (Config S p) (Config S p) ℝ) : ℝ :=
  (∑ σ, insertedTrace K σ * pair σ) / (p.factorial : ℝ)

omit [DecidableEq S] in
theorem continuous_pairTrace :
    Continuous (fun K : Matrix (Config S p) (Config S p) ℝ => pairTrace K) :=
  (continuous_finsetSum _ fun σ _ => (continuous_inserted σ).mul continuous_const).div_const _

variable {L : ℕ}

def cubicRates (L : ℕ) (r : ℝ) := traffic (src (L := L)) dst (fun _ => r)

theorem drift_cubic (L : ℕ) (h r : ℝ) :
    drift (L ^ 3) h (cubicRates L r) = -labelledH L r := by
  have e : (fun x : Named L => diagonalEnergy h (occupation x)) =
      (fun x => potential (occupation x)) := funext fun _ => diagonalEnergy_unit_filling _ _
  rw [drift, e, cubicRates, linearHop_traffic, ← Finset.smul_sum, labelledH, neg_sub,
    sub_eq_add_neg, add_comm]

def cubicMesh (L M n : ℕ) (r h w : ℝ) := mesh (L ^ 3) M n h w (cubicRates L r)

theorem cubicMesh_limit (hL : 0 < L) (M : ℕ) (r h w : ℝ) :
    Tendsto (fun n => cubicMesh L M n r h w) atTop (𝓝 (labelledThermal L r (M * w))) := by
  let : NeZero L := ⟨hL.ne'⟩
  have ht := mesh_limit (L ^ 3) M h w (cubicRates L r)
  rw [drift_cubic, smul_neg, ← neg_smul] at ht
  exact ht

theorem mesh_partition (hL : 0 < L) (M : ℕ) (r h w : ℝ) :
    Tendsto (fun n => symTrace (cubicMesh L M n r h w)) atTop (𝓝 (Z L r (M * w))) := by
  rw [← partition_trace]
  exact continuous_symTrace.continuousAt.tendsto.comp (cubicMesh_limit hL M r h w)

theorem mesh_G (hL : 0 < L) (M : ℕ) (r h w : ℝ) (hr : 0 ≤ r) (hw : 0 ≤ w) (x y : Site L) :
    Tendsto (fun n => symTrace (cubicMesh L M n r h w * move (L ^ 3) y x) /
      symTrace (cubicMesh L M n r h w)) atTop (𝓝 (G r (M * w) x y)) := by
  have hc : Continuous (fun K : Matrix (Named L) (Named L) ℝ =>
      symTrace (K * move (L ^ 3) y x)) :=
    continuous_symTrace.comp (continuous_id.matrix_mul continuous_const)
  have he : symTrace (labelledThermal L r (M * w) * move (L ^ 3) y x) /
      Z L r (M * w) = G r (M * w) x y := by
    rw [symTrace, div_div, onebody_trace]
  rw [← he]
  exact (hc.continuousAt.tendsto.comp (cubicMesh_limit hL M r h w)).div
    (mesh_partition hL M r h w) (Z_pos L hr (by positivity)).ne'

theorem pairTrace_eq (L : ℕ) (r β : ℝ) :
    pairTrace (labelledThermal L r β) / Z L r β = P₂ L r β := by
  simp only [P₂, average, prob, pairTrace, div_div, sum_div, div_mul_eq_mul_div]

theorem mesh_P₂ (hL : 0 < L) (M : ℕ) (r h w : ℝ) (hr : 0 ≤ r) (hw : 0 ≤ w) :
    Tendsto (fun n => pairTrace (cubicMesh L M n r h w) / symTrace (cubicMesh L M n r h w))
      atTop (𝓝 (P₂ L r (M * w))) := by
  rw [← pairTrace_eq]
  exact (continuous_pairTrace.continuousAt.tendsto.comp (cubicMesh_limit hL M r h w)).div
    (mesh_partition hL M r h w) (Z_pos L hr (by positivity)).ne'

end Mott
