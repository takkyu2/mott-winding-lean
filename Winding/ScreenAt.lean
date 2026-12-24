module

public import Winding.Translate

/-! # The canonical test for a translated chart

Adapted from Mott/Screening.lean, with all coordinates translated on the torus.
-/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind
set_option synthInstance.maxSize 512

open BoxGrid Chime Atlas
variable {L H K p d n m N M R b a k₀ j C S : ℕ} {θ ε : ℝ}
variable {τ : Type} [NeZero L] {X Z x : Point} {i : Axis} {g : Garden H L}
  {s t δ : Site L} {ℓ : Layout H} {A : Point → Prop}

open Calendar
variable [NeZero K] [NeZero (3*H)]
  {Q V : ℕ} {s₀ q D r h w : ℝ}

def testedAt [Fintype τ] (ℓ : Layout H) (g : Garden H L) (δ : Site L) (cal : Calendar τ m d)
    (hk : 2 ≤ K) (hL : 3 ≤ L) (G : Programme τ (M+1) R b k₀ j)
    (θ : ℝ) (bag : Finset (Film (Site L) K n m)) (X : Point) :=
  X ∈ ℓ.blocks → cal.pass hk hL (sceneAt g δ X).window
    (G.passes (sceneAt g δ X).lens (tolerance ℓ.K) ℓ.a θ) bag

def outcomeAt (ℓ : Layout H) (g : Garden H L) (δ : Site L)
    (cal : Calendar (Fin Q × Fin b) m d) (hk : 2 ≤ K) (hL : 3 ≤ L)
    (G : Programme (Fin Q × Fin b) (M+1) R b k₀ j) (θ : ℝ) (z : Film (Site L) K n m) :=
  testedAt ℓ g δ cal hk hL G θ (pieces (cubicGraph L) z)

variable (P : MeshLaw p ((n+1)*(m+1)) (cubicRates L r) h (w/((n+1:ℕ):ℝ)))
  (hp : p ≤ K) (hv : P.Projected K D) (hd : 0 ≤ D)
  (T : Timing s₀ r q V Q b d m w) (hk : 2 ≤ K) (hL : 3 ≤ L)
  (hn : 2048 ≤ n+1) (hm : m ≤ n)
  (garden : Garden H L) (δ : Site L) (hz : ℓ.zoned L)
  (hu : Outlook ℓ M R b k₀ j V θ q ε)
  (G : Programme (Fin Q × Fin b) (M+1) R b k₀ j)
include hp hv hd hn hm hz hu

theorem separatedAt {I : Finset Point} (hi : Separated I) :
    (P.histories K).event (misses (outcomeAt ℓ garden δ T.blocks.calendar hk hL G θ) I) ≤
      D*(ε^8192)^I.card := by
  by_cases he : I ⊆ ℓ.blocks
  swap
  · obtain ⟨X,hx,hx'⟩ := not_subset.mp he
    rw [event_none (fun z hh => hh X hx (fun h => (hx' h).elim))]
    exact mul_nonneg hd (pow_nonneg (by positivity) _)
  have hs : spaced H I (fun X => (sceneAt garden δ X).window) :=
    fun X hx Y hy hn => local_far (hz _ (he hx)) (hz _ (he hy)) (hi _ hx _ hy hn)
  have hh := T.clock_bound G hk hL P.offset hn hm hu.many hu.edges hu.regime hu.tests hs
    garden.side hu.nonneg hu.apart (fun X _ => (sceneAt garden δ X).size.trans hu.space)
    (fun X => (sceneAt garden δ X).lens)
  have hx := P.history_bound hp hv _ (Real.exp_pos _).le hh
  refine le_trans ((P.histories K).event_mono ?_) (hx.trans ?_)
  · intro z _ hf X hx ht
    exact hf X hx (fun _ => ht)
  rw [Real.exp_nat_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le hu.rare _) hd

theorem rareAt (hc : Costs ℓ M C S ε) (a : ℕ) :
    Rare ℓ.b ℓ.n a (P.histories K)
      (outcomeAt ℓ garden δ T.blocks.calendar hk hL G θ) D (ε^15) :=
  rare_of_separated ℓ.base_pos hd hc.positive (hc.small.trans (by norm_num)) hc.forks
    fun _ _ hi => separatedAt P hp hv hd T hk hL hn hm garden δ hz hu G hi


end Mott.Wind
