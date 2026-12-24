module

public import Mott.Canonical

public import Mott.Insertion
public import Mott.Curvature

public import Mott.Target

public import Mott.Charge

public import Mott.ChargeDecay

public import Mott.Exit

public import Mott.Separation

public import Mott.OneBody
public import Mott.Model

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix NormedSpace

open Filter
open scoped Topology
namespace Mott

/-- No occupation cutoff. Seam permutations and the square-root hopping factors
come from the same normalized labelled basis. -/
theorem particle_basis (N : ℕ) (S : Type) [Fintype S] [DecidableEq S] :
    Function.Surjective (occupation (S := S) (N := N)) ∧
    (∀ u : Occ S N, (labels u).card * seamFactor u = N.factorial) ∧
    (∀ x y : Config S N, Fintype.card (Seam x y) =
      if occupation x = occupation y then seamFactor (occupation x) else 0) ∧
    (inclusion S N)ᵀ * inclusion S N = 1 ∧
    (∀ a b : S, move N a b * inclusion S N = inclusion S N * boson N a b) ∧
    (∀ a : S, boson N a a = diagonal fun u => (number u a : ℝ)) ∧
    (∑ σ : Wiring N, insertedTrace (1 : Matrix (Config S N) (Config S N) ℝ) σ) /
      N.factorial = Fintype.card (Occ S N) :=
  ⟨occupation_surj, labels_count, seam_count, inclusion_orthonormal S N,
    move_intertwines N, boson_number N, identity_trace S N⟩

/-- The positive canonical partition function, the law of the closing
permutation and the one-body insertion at a common time cut. -/
theorem canonical_ensemble (L : ℕ) (hL : 3 ≤ L) (r β : ℝ) (hr : 0 ≤ r) (hb : 0 ≤ β) :
    Fintype.card (Site L) = L ^ 3 ∧ Fintype.card (Edge L) = 6 * L ^ 3 ∧
    (∀ x y : Site L, separation x y = 1 ↔ ∃! e : Edge L, src e = x ∧ dst e = y) ∧
    (∀ x : Site L, ∃ u : States L, number u x = L ^ 3) ∧
    0 < Z L r β ∧
    (∑ σ, insertedTrace (labelledThermal L r β) σ) / (Nat.factorial (L ^ 3) : ℝ) = Z L r β ∧
    (∀ σ, 0 < prob L r β σ) ∧ (∑ σ, prob L r β σ) = 1 ∧
    (∀ σ : Wiring (L ^ 3),
      pair σ = (∑ C ∈ univ.image (orbit σ), (C.card : ℝ) * (C.card - (1:ℝ))) /
        (((L^3:ℕ):ℝ) * (((L^3:ℕ):ℝ) - 1))) ∧
    P₂ L r β ∈ Set.Icc (0:ℝ) 1 ∧
    (∀ x y : Site L, (∑ σ, insertedTrace (labelledThermal L r β * move (L ^ 3) y x) σ) /
      (Nat.factorial (L ^ 3) * Z L r β) = G r β x y) ∧
    average (prob L r β) tag = 1 + (((L ^ 3 : ℕ) : ℝ) - 1) * P₂ L r β ∧
    (average (prob L r β) largest) ^ 2 ≤ P₂ L r β + 1 / ((L ^ 3 : ℕ) : ℝ) :=
  ⟨site_card L, edge_card L, nearest_iff hL, pile _, Z_pos L hr hb, partition_trace L r β,
    prob_pos hL hr hb,
    prob_total L hr hb, pair_by_cycles, pair_unit hL hr hb, onebody_trace r β, cubic_tag hL hr hb, cubic_pair hL hr hb⟩

/-- A single positive path expansion, with and without an open one-body insertion. -/
theorem joint_histories (L : ℕ) (r β : ℝ) (hr : 0 ≤ r) (hb : 0 ≤ β) :
    (∀ n (h : History L n), 0 ≤ mass r β h) ∧
    HasSum (fun n => ∑ h : History L n, mass r β h) 1 ∧
    (∀ σ : Wiring (L ^ 3),
      HasSum (fun n => ∑ x : Named L, ∑ w : Word L n, mass r β (σ, x, w)) (prob L r β σ)) ∧
    (∀ a b : Site L,
      HasSum (fun n => ∑ h : History L n, openMass r β a b h) (G r β a b)) ∧
    (∀ a b : Site L, ∀ n (h : History L n), 0 ≤ openMass r β a b h ∧
      (openMass r β a b h ≠ 0 → separation a b ≤ hops h.2.2)) ∧
    (∀ a b : Site L, 0 ≤ G r β a b) ∧
    (∑ a : Site L, G r β a a) = ((L ^ 3 : ℕ) : ℝ) ∧
    (∀ σ : Wiring (L ^ 3), insertedTrace (labelledThermal L 0 β) σ =
      ∑ x : Named L, if x = x ∘ σ then Real.exp (-β * potential (occupation x)) else 0) :=
  ⟨fun _ => mass_nonneg hr hb, mass_total L hr hb, mass_marginal L r β, open_series r β,
    fun a b _ h => ⟨open_nonneg hr hb a b h, open_support a b h⟩, G_nonneg hr hb, G_trace L hr hb,
    zero_hop_trace L β⟩

/-- Integer total winding and the two-sided equilibrium curvature for the same particles. -/
theorem equilibrium_response (L : ℕ) (hL : 3 ≤ L) (r β : ℝ) (hr : 0 ≤ r) (hb : 0 < β)
    (i : Axis) :
    (∀ n (h : History L n), mass r β h ≠ 0 →
      displacement h.2.2 i = L * winding h.2.2 i ∧
      L * (winding h.2.2 i).natAbs ≤ hops h.2.2) ∧
    (∀ φ, (twistedH L r i φ).IsHermitian ∧
      0 < (twistedZ L r β i φ).re ∧
      ((twistedZ L r β i φ).re : ℂ) = twistedZ L r β i φ ∧
      HasSum (fun n => ∑ h : History L n, (mass r β h : ℂ) * phase φ (winding h.2.2 i))
        (twistedZ L r β i φ / (Z L r β : ℂ))) ∧
    Summable (fun n => ∑ h : History L n, mass r β h * (winding h.2.2 i : ℝ) ^ 2) ∧
    HasDerivAt (freeEnergy L r β i) 0 0 ∧
    HasDerivAt (deriv (freeEnergy L r β i)) (W₂ L r β i / β) 0 ∧
    0 ≤ stiffness L r β i ∧
    stiffness L r β i = (L : ℝ) ^ 2 * deriv (deriv (freeEnergy L r β i)) 0 / (L : ℝ) ^ 3 :=
  ⟨fun _ h hh => ⟨winding_eq h hh i, winding_bound h hh i⟩,
    fun φ => ⟨twisted_hermitian L r i φ, twistedZ_pos L r β i φ, twistedZ_real L r β i φ,
      characteristic (by omega) r β i φ⟩, W₂_summable (by omega) hr hb.le i,
    by simpa [sine_zero] using free_deriv (by omega : 0 < L) hr hb.le i 0 (twistedZ_pos L r β i 0).ne',
    free_curvature (by omega) hr hb.le i, stiffness_nonneg L hr hb.le i,
    stiffness_curvature (by omega) hr hb.le i⟩

/-- Fixed-volume convergence of the same finite site records to the canonical
partition function, open correlation, and total-displacement generating function. -/
theorem mesh_observables (L : ℕ) (hL : 3 ≤ L) (K : ℕ) (hk : L^3 ≤ K) (m : ℕ)
    (r h w : ℝ) (hr : 0 ≤ r) (hw : 0 < w) :
    let β := ((m+1:ℕ):ℝ) * w
    let D := fun n => boardSum K n m (L^3) (cubicRates L r) h w glue
    Tendsto D atTop (𝓝 (Z L r β)) ∧
    (∀ x y : Site L, Tendsto (fun n =>
      boardSum K n m (L^3) (cubicRates L r) h w (openJoin y x) / D n)
      atTop (𝓝 (G r β x y))) ∧
    (∀ (i : Axis) (a : ℝ), ∃ R : ℝ,
      Tendsto (fun n => boardSum K n m (L^3) (tiltedRates L r i a) h w glue / D n)
        atTop (𝓝 R) ∧
      HasSum (fun n => ∑ z : History L n, mass r β z * Real.exp (a * displacement z.2.2 i)) R) :=
  ⟨board_partition hL hk m r h w, board_open hL hk m h hr hw.le,
    fun i a => ⟨_, board_tilt hL hk m h hr hw.le i a, displacement_mgf _ _ _ _ _⟩⟩

/-- All occupation sectors at a fixed support. The bound is uniform in the
local capacity, the layer count, the time mesh, and the torus size. -/
theorem spacetime_activity (L : ℕ) (hL : 3 ≤ L) (K n m : ℕ) [NeZero K]
    (w h r : ℝ) (hw : 512 ≤ w) (hh : |h| ≤ 3 / 8) (hr : 0 ≤ r) (hr' : r ≤ rateRadius w)
    (A : Finset (Cell (Site L) m)) :
    0 < rateRadius w ∧
    ∀ (i : Axis) (a : ℝ), |a| ≤ 3 →
      let W := activity K n (tiltedRates L r i a) h w
      let C := Real.exp (-(w / 32) * A.card)
      (0 ≤ W glue A ∧ W glue A ≤ C) ∧
      ∀ x y, 0 ≤ W (openJoin x y) A ∧ W (openJoin x y) A ≤ C :=
  ⟨rateRadius_pos w, fun i _ ha => ⟨activity_bound n hL hr hr' hw hh A i ha glue_mild,
    fun x y => activity_bound n hL hr hr' hw hh A i ha (openJoin_mild x y)⟩⟩

/-- At fixed temperature one can center the auxiliary finite sum without changing
the unit-filling coefficient. The bounds are uniform in both capacities and meshes. -/
theorem canonical_projection (m : ℕ) (w r : ℝ) (hw : 512 ≤ w) (hr : 0 ≤ r)
    (hr' : r ≤ rateRadius w) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℕ in atTop, ∀ K n : ℕ, 2 ≤ K →
      let B := cubicRates L r
      let D := boardSum K n m (L^3) B 0 w glue
      1 ≤ D ∧ ∃ h : ℝ, |h| ≤ 1/8 ∧
        boardSum K n m (L^3) B h w glue = D ∧
        (∀ p : ℕ, boardSum K n m p B h w glue ≤ C * D) ∧
        allBoard K n m B h w ≤ C * Real.sqrt ((L^3:ℕ):ℝ) * D :=
  projection_uniform m w r hw hr hr'

/-- Both charge conclusions at the fixed physical temperature, on all tori.
This estimate by itself works at every positive exchange time. -/
theorem charge_decay (s : ℝ) (hs : 0 < s) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
      let β := beta s r
      0 < β ∧ ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ L : ℕ, 3 ≤ L →
        0 < Z L r β ∧
        (∀ x y : Site L, |G r β x y| ≤ C * Real.exp (-c * (separation x y : ℝ))) ∧
        (∀ i : Axis, 0 ≤ stiffness L r β i ∧
          stiffness L r β i ≤ C * Real.exp (-c * L) ∧
          stiffness L r β i = (L : ℝ) ^ 2 * deriv (deriv (freeEnergy L r β i)) 0 / (L : ℝ) ^ 3) :=
  ⟨weakRadius s 512, weakRadius_pos hs (by norm_num), fun r hr h =>
    ⟨by unfold beta; positivity, low_charge (by norm_num : (512:ℝ) ≤ 512) hr h⟩⟩

/-- At unit filling on cubic tori, with energy measured in units of the repulsion,
a positive fraction of distinct pairs lie in a common cycle in the limit inferior.
At the very same fixed parameters the one-body function and the equilibrium
stiffness have volume-uniform exponential bounds. -/
theorem separation3D :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, s₀ ≤ s → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ r : ℝ, 0 < r → r ≤ r₀ →
        let β := beta s r
        0 < β ∧
        (∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ L : ℕ, 3 ≤ L →
          0 < Z L r β ∧
          (∀ x y : Site L, |G r β x y| ≤ C * Real.exp (-c * (separation x y : ℝ))) ∧
          (∀ i : Axis, 0 ≤ stiffness L r β i ∧
            stiffness L r β i ≤ C * Real.exp (-c * L) ∧
            stiffness L r β i =
              (L : ℝ) ^ 2 * deriv (deriv (freeEnergy L r β i)) 0 / (L : ℝ) ^ 3)) ∧
        0 < liminf (fun L : ℕ => P₂ L r β) atTop :=
  Schedule.complete

/-- The same range exhibits macroscopic cycles but no extensive eigenvalue of
the one-body density matrix. The operator norm is for complex Euclidean space. -/
theorem one_body_bound :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, s₀ ≤ s → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ r : ℝ, 0 < r → r ≤ r₀ →
        let β := beta s r
        AtParameters s r ∧
        (∃ B : ℝ, 0 < B ∧ ∀ L : ℕ, 3 ≤ L → ‖densityOperator L r β‖ ≤ B) ∧
        Tendsto (fun L : ℕ => ‖densityOperator L r β‖ / (L:ℝ)^3) atTop (𝓝 0) :=
  by
    obtain ⟨s₀,h₀,ht⟩ := Schedule.complete
    refine ⟨s₀,h₀,fun s hs => ?_⟩
    obtain ⟨r₀,h₁,hm⟩ := ht s hs
    refine ⟨r₀,h₁,fun r hr he => ?_⟩
    have hp := hm r hr he
    exact ⟨hp,ChargeAt.uniform hp.2.1⟩

end Mott
