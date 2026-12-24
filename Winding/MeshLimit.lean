module

public import Winding.WordKernel

/-! # The continuum limit of the individual-loop second moments

The limit is taken at each fixed L, inverse temperature and hopping
ratio. The mesh observable depends on the routing, not only on its
initial occupation profile and terminal permutation.
-/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix NormedSpace Filter
open scoped Topology Matrix.Norms.Operator
namespace Mott.Wind
set_option synthInstance.maxSize 512

variable {L K n m : ℕ} {r B t : ℝ}

theorem loops_cycles {p : ℕ} (σ : Wiring p) : loops σ = cycles σ := by
  have e : loop σ = orbit σ := by
    funext a
    ext b
    simp [orbit]
  ext C
  simp only [loops,cycles,mem_image,e]

def classI (L : ℕ) (g : Wiring (L^3) → ℝ) (r B : ℝ) (i : Axis) :=
  ∑' n, block (L := L) r B (fun h => g h.1 * selfTerm i h) n

variable {g : Wiring (L^3) → ℝ}

theorem exact_quadratic (g : Wiring (L^3) → ℝ) (hL : 3 ≤ L) (r B h : ℝ) (i : Axis) :
    quadratic g (propagated (seam i) (L^3) h B (cubicRates L r)) / Z L r B = classI L g r B i := by
  let J := propagated (seam i) (L^3) h B (cubicRates L r)
  have hs (σ : Wiring (L^3)) (C : Finset (Particle L)) :
      HasSum (fun n => ∑ x : Named L, ∑ w : Word L n, mass r B (σ,x,w) * (turn w i C : ℝ)^2)
        (∑ x : Named L, J C (x,0) (x ∘ σ,2) / (Nat.factorial (L^3) * Z L r B)) :=
    hasSum_sum (s := univ) fun x _ => jet_mass hL r B h i σ C x
  have ht (σ : Wiring (L^3)) := hasSum_sum (s := loops σ) (fun C _ => hs σ C)
  have hu := hasSum_sum (s := univ) (fun σ _ => (ht σ).mul_left (g σ))
  unfold classI
  symm
  apply HasSum.tsum_eq
  have he (n : ℕ) (σ : Wiring (L^3)) :
      (∑ C ∈ loops σ, ∑ x : Named L, ∑ w : Word L n, mass r B (σ,x,w) * (turn w i C : ℝ)^2) =
      ∑ x : Named L, ∑ w : Word L n, mass r B (σ,x,w) * selfTerm i (σ,x,w) := by
    rw [loops_cycles,sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun w _ => (mul_sum _ _ _).symm
  change HasSum (fun n => block (L := L) r B (fun h => g h.1 * selfTerm i h) n) (quadratic g J / Z L r B)
  simpa only [block,History,Fintype.sum_prod_type,quadratic,he,div_div,sum_div,mul_sum,
    mul_left_comm (g _) (mass _ _ _),← mul_div_assoc] using hu

def classMesh (L K : ℕ) (g : Wiring (L^3) → ℝ) (hp : L^3 ≤ K) (n m : ℕ) {r w : ℝ} (h : ℝ)
    (hr : 0 ≤ r) (hw : 0 ≤ w) (i : Axis) :=
  (actual hp n m h (cubic_positive (L := L) hr) (div_nonneg hw (by positivity :
    0 ≤ ((n+1:ℕ):ℝ)))).eval (fun a => g (Mott.turn a.2) *
    self (filmD hp (seam i) a.1) (dial a.2))

theorem class_limit (hg : Central g) (hL : 3 ≤ L) (hp : L^3 ≤ K) (m : ℕ) {w : ℝ} (h : ℝ)
    (hr : 0 ≤ r) (hw : 0 ≤ w) (i : Axis) :
    Tendsto (fun n : ℕ => classMesh L K g hp n m h hr hw i) atTop
      (𝓝 (classI L g r (((m+1:ℕ):ℝ)*w) i)) := by
  have : NeZero L := ⟨by omega⟩
  have hu := (continuous_quadratic (p := L^3) (S := Site L) g).continuousAt.tendsto.comp
    (meshed_limit (seam_diag i) (L^3) m h w (cubicRates L r))
  have hz := (mesh_partition (by omega : 0 < L) (m+1) r h w).comp (tendsto_add_atTop_nat 1)
  have hd := hu.div hz (Z_pos L hr (by positivity)).ne'
  rw [← exact_quadratic g hL r _ h i]
  simp only [classMesh,actual_square hg]
  exact hd

def meshI (L K : ℕ) (hp : L^3 ≤ K) (n m : ℕ) {r w : ℝ} (h : ℝ)
    (hr : 0 ≤ r) (hw : 0 ≤ w) (i : Axis) :=
  (actual hp n m h (cubic_positive (L := L) hr) (div_nonneg hw (by positivity :
    0 ≤ ((n+1:ℕ):ℝ)))).eval (fun a => self (filmD hp (seam i) a.1) (dial a.2))

theorem meshI_limit (hL : 3 ≤ L) (hp : L^3 ≤ K) (m : ℕ) {w : ℝ} (h : ℝ)
    (hr : 0 ≤ r) (hw : 0 ≤ w) (i : Axis) :
    Tendsto (fun n : ℕ => meshI L K hp n m h hr hw i) atTop
      (𝓝 (I L r (((m+1:ℕ):ℝ)*w) i)) := by
  have hc : Central (fun _ : Wiring (L^3) => (1 : ℝ)) := fun _ _ => rfl
  simpa only [classMesh,one_mul,classI,meshI,I] using class_limit hc hL hp m h hr hw i

end Mott.Wind
