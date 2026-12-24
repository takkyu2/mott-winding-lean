module

public import Winding.RecordWords

/-! # Continuum limit with simultaneous selection on individual lengths and turns -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix NormedSpace Filter
open scoped Topology Matrix.Norms.Operator
namespace Mott.Wind.Recorder
variable (P : Recorder) (g : ℕ → ℝ)
set_option synthInstance.maxSize 512

variable {L K n m : ℕ} {r B t : ℝ}


def observe (i : Axis) (h : History L n) :=
  ∑ C ∈ cycles h.1, g C.card * P.read (turn h.2.2 i C) 0 2

def exactMean (L : ℕ) (r B : ℝ) (i : Axis) :=
  ∑' n, block (L := L) r B (observe P g i) n

theorem sum_read (hL : 3 ≤ L) (r B h : ℝ) (i : Axis) :
    HasSum (fun n => block (L := L) r B (observe P g i) n)
      (measured g (propagated P (seam i) (L^3) h B (cubicRates L r)) / Z L r B) := by
  let J := propagated P (seam i) (L^3) h B (cubicRates L r)
  have hs (σ : Wiring (L^3)) (C : Finset (Particle L)) :
      HasSum (fun n => ∑ x : Named L, ∑ w : Word L n,
        mass r B (σ,x,w) * P.read (turn w i C) 0 2)
        (∑ x : Named L, J C (x,0) (x ∘ σ,2) / (Nat.factorial (L^3) * Z L r B)) :=
    hasSum_sum (s := univ) fun x _ => jet_mass P hL r B h i σ C x
  have ht (σ : Wiring (L^3)) := hasSum_sum (s := loops σ)
    (fun C _ => (hs σ C).mul_left (g C.card))
  have hu := hasSum_sum (s := univ) (fun σ _ => ht σ)
  have he (n : ℕ) (σ : Wiring (L^3)) :
      (∑ C ∈ loops σ, g C.card * ∑ x : Named L, ∑ w : Word L n,
        mass r B (σ,x,w) * P.read (turn w i C) 0 2) =
      ∑ x : Named L, ∑ w : Word L n, mass r B (σ,x,w) * observe P g i (σ,x,w) := by
    simp only [observe,loops_cycles,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun w _ => sum_congr rfl fun C _ => mul_left_comm _ _ _
  change HasSum (fun n => block (L := L) r B (observe P g i) n) (measured g J / Z L r B)
  simp_rw [he] at hu
  simpa only [block,History,Fintype.sum_prod_type,measured,div_div,sum_div,mul_sum,
    ← mul_div_assoc] using hu

theorem exact_read (hL : 3 ≤ L) (r B h : ℝ) (i : Axis) :
    measured g (propagated P (seam i) (L^3) h B (cubicRates L r)) / Z L r B =
      exactMean P g L r B i := by
  exact (sum_read P g hL r B h i).tsum_eq.symm

def meshMean (L K : ℕ) (hp : L^3 ≤ K) (n m : ℕ) {r w : ℝ} (h : ℝ)
    (hr : 0 ≤ r) (hw : 0 ≤ w) (i : Axis) :=
  (actual hp n m h (cubic_positive (L := L) hr) (div_nonneg hw (by positivity :
    0 ≤ ((n+1:ℕ):ℝ)))).eval (fun a => through P g (sectionAt (0,0)) (filmD hp (seam i) a.1) (dial a.2))

theorem mesh_limit (hL : 3 ≤ L) (hp : L^3 ≤ K) (m : ℕ) {w : ℝ} (h : ℝ)
    (hr : 0 ≤ r) (hw : 0 ≤ w) (i : Axis) :
    Tendsto (fun n : ℕ => meshMean P g L K hp n m h hr hw i) atTop
      (𝓝 (exactMean P g L r (((m+1:ℕ):ℝ)*w) i)) := by
  have : NeZero L := ⟨by omega⟩
  have hu := (continuous_measured (p := L^3) (S := Site L) g).continuousAt.tendsto.comp
    (meshed_limit P (seam_diag i) (L^3) m h w (cubicRates L r))
  have hz := (mesh_partition (by omega : 0 < L) (m+1) r h w).comp (tendsto_add_atTop_nat 1)
  have hd := hu.div hz (Z_pos L hr (by positivity)).ne'
  rw [← exact_read P g hL r _ h i]
  simp only [meshMean,actual_square P g]
  exact hd

end Mott.Wind.Recorder
