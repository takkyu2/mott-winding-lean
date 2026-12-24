module

public import Winding.Belt
public import Winding.Link

/-! # The probability of the band event in the actual canonical ensemble -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind
set_option synthInstance.maxSize 512

open BoxGrid Chime Atlas
variable {L H K p d n m N M R b a k₀ j C S : ℕ} {θ ε : ℝ}
variable {τ : Type} [NeZero L] {X Z x : Point} {i : Axis} {g : Garden H L}
  {s t δ : Site L} {ℓ : Layout H} {A : Point → Prop}

variable [NeZero K] [NeZero (3*H)] [NeZero p] [DecidableEq τ] [Fintype τ]
variable (B : Book τ L K n m p d) (garden : Garden H L) (off : Site L) (α : Stamp N M ≃ τ)
  {π : Reel p n m} (ha : B.Aligned π) (w : Point → τ → Chime (3*H))

variable {ζ : ℝ} {u₀ g₀ z₀ m₀ t₀ : ℕ} {rates loss : ℕ → ℝ} {copies : ℕ → ℕ}
  {v : ℕ → Point → τ → Chime (3*H)} {A₀ : ℕ → Point → Prop}


def onBand (ℓ : Layout H) (i : Axis) (r : Fin p) (π : Reel p n m) (c : Toss B.Mark) :=
  ∃ ha : B.Aligned π, belt B garden α ha ℓ i r c

def markedBox {S ι : Type} [Fintype S] [Fintype ι] (ξ ζ : ℝ) (A : ι → Weighted S)
    (a : Fin p) (q : Tip S p) :=
  if 2*ξ*p < ((orbit q.2 a).card:ℝ) then oneBox ζ A a q else 0

/-- A size test is applied to the same root label as in the band event. -/
def bandProb (ℓ : Layout H) (i : Axis) (r : Fin p) (ξ : ℝ) :=
  (spool B.slots B.z).eval fun π =>
    (fair B.Mark).law.event (fun c => onBand B garden α ℓ i r (B.straight π) c ∧
      2*ξ*p < ((orbit (Mott.turn (B.contacts.replace c (B.straight π))) r).card:ℝ))

theorem align_band (ξ : ℝ) (h : Climb ℓ g₀ u₀ z₀ L)
    (e : Itinerary ℓ M C S t₀ m₀ u₀ ε ζ rates loss copies)
    (hu : Sheet ℓ N M R b k₀ j C S θ ε) (hz : ℓ.zoned L)
    (ho : StrictMono (fun i => B.cal.layer (α (finProdFinEquiv.symm i))))
    (i : Axis) (r : Fin p) :
    (spool B.slots B.z).eval (fun π => expandTip (markedBox ξ ζ (ℓ.area L (212*u₀)) r)
      (initial B.z) (Mott.turn π)) ≤
      bandProb B garden α ℓ i r ξ + fee ℓ i u₀ z₀ (atFilm B garden α ℓ i hu) := by
  rw [← B.align_law,bandProb,← Weighted.const_eval _ (spool_total B.slots B.z)
    (fee ℓ i u₀ z₀ _),← Weighted.eval_add]
  conv_lhs => rw [← Weighted.positive_eval]
  conv_rhs => rw [← Weighted.positive_eval]
  apply Weighted.eval_mono
  intro π hπ
  have ht := B.aligned (B.chart.follows_of_ne (mem_filter.mp hπ).2)
  simp only [B.observable]
  refine (conditional_belt B garden α ht h e hu hz ho i r (fun c =>
    2*ξ*p < ((orbit (Mott.turn (B.contacts.replace c (B.straight π))) r).card:ℝ))).trans
      (add_le_add ?_ le_rfl)
  exact Weighted.event_mono _ fun _ _ he => ⟨⟨ht,he.1⟩,he.2⟩

variable {r₀ h₀ w₀ : ℝ} (cal : Calendar τ m d) (hk : 2 ≤ K) (hL : 3 ≤ L) (hp : p ≤ K)
  (P : MeshLaw p ((n+1)*(m+1)) (cubicRates L r₀) h₀ (w₀/((n+1:ℕ):ℝ)))

def meshBelt (ℓ : Layout H) (i : Axis) (r : Fin p) (ξ : ℝ) :=
  (P.histories K).eval fun z =>
    if hz : canonW p (cubicRates L r₀) h₀ (w₀/((n+1:ℕ):ℝ)) z ≠ 0 then
      bandProb (registerFilm cal hk hL hp hz) garden α ℓ i r ξ
    else 0

def inspection (ℓ : Layout H) (i : Axis) (hu : Sheet ℓ N M R b k₀ j C S θ ε)
    (z : Film (Site L) K n m) (a : ℕ) :=
  testedAt ℓ garden (sh L ℓ i a) cal hk hL (hu.plan.run α) θ (pieces (cubicGraph L) z)

theorem mesh_band (ξ : ℝ) (h : Climb ℓ g₀ u₀ z₀ L)
    (e : Itinerary ℓ M C S t₀ m₀ u₀ ε ζ rates loss copies)
    (hu : Sheet ℓ N M R b k₀ j C S θ ε) (hz : ℓ.zoned L)
    (ho : StrictMono (fun i => cal.layer (α (finProdFinEquiv.symm i))))
    (i : Axis) (r : Fin p) :
    P.law.eval (markedBox ξ ζ (ℓ.area L (212*u₀)) r) ≤
      meshBelt garden α cal hk hL hp P ℓ i r ξ +
        (P.histories K).eval (fun z => fee ℓ i u₀ z₀ (inspection garden α cal hk hL ℓ i hu z)) := by
  rw [P.law_eval hp,meshBelt,← Weighted.eval_add]
  apply Weighted.eval_mono
  intro z hz'
  have ht : canonW p (cubicRates L r₀) h₀ (w₀/((n+1:ℕ):ℝ)) z ≠ 0 := (mem_filter.mp hz').2
  rw [dite_eq_left ht]
  exact align_band (registerFilm cal hk hL hp ht) garden α ξ h e hu hz ho i r

end Mott.Wind
