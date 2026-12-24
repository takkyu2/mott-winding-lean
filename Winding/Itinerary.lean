module

public import Winding.ZeroChart

/-! # Coordinating translated charts on one film -/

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


structure Itinerary (ℓ : Layout H) (M C S t₀ m₀ u₀ : ℕ) (ε ζ : ℝ)
    (rates loss : ℕ → ℝ) (copies : ℕ → ℕ) : Prop where
  start : Costs ℓ M C S ε
  fine : FineRate ℓ.b ε
  amount : 4*m₀ ≤ 2^(8*u₀)
  order : ∀ a ≤ chartCount ℓ.b, ε ≤ rates a
  costs : ∀ a ≤ chartCount ℓ.b, Costs ℓ M C S (rates a)
  rates_ok : ∀ a ≤ chartCount ℓ.b, FineRate ℓ.b (rates a)
  quotas : ∀ a ≤ chartCount ℓ.b, Quota ℓ M t₀ (copies a) m₀ (rates a) ζ (loss a)
  room : ∀ a ≤ chartCount ℓ.b, 1 ≤ (m₀:ℝ)*loss a
  pay : ∀ a < chartCount ℓ.b, ((ℓ.B:ℝ)+1)*rates a ≤ 2*loss (a+1)*(1/8)

def sh (L : ℕ) [NeZero L] (ℓ : Layout H) (i : Axis) (a : ℕ) :=
  offset L i (a*stepSize ℓ)

def tour (ℓ : Layout H) (i : Axis) (v : ℕ → Point → τ → Chime (3*H)) (a : ℕ) :=
  localAtlas B garden (sh L ℓ i a) α ha (v a)

def verified (ℓ : Layout H) (i : Axis) (R b k₀ j : ℕ) (θ : ℝ)
    (v : ℕ → Point → τ → Chime (3*H)) (A₀ : ℕ → Point → Prop) :=
  ∀ a X, ℓ.useful (A₀ a) X →
    Screen R b k₀ j (tolerance ℓ.K) ℓ.a θ (v a X ∘ α) ∧
      B.Shows (sceneAt garden (sh L ℓ i a) X) (v a X)

theorem make_chain (h : Climb ℓ g₀ u₀ z₀ L)
    (e : Itinerary ℓ M C S t₀ m₀ u₀ ε ζ rates loss copies)
    (hu : Sheet ℓ N M R b k₀ j C S θ ε) (hz : ℓ.zoned L)
    (hw : verified B garden α ℓ i R b k₀ j θ v A₀)
    (hs : ∀ a ≤ chartCount ℓ.b, stocked ℓ i (A₀ a)) :
    Chain (tour B garden α ha ℓ i v) ℓ A₀ (chartCount ℓ.b) C S t₀ m₀ rates loss copies ζ := by
  refine ⟨fun a h' => widen_season (at_season B garden _ α ha _ hu hz e.start.rows (hw a))
    e.fine.pos (e.order a h'),e.costs,e.rates_ok,e.quotas,e.pay,?_⟩
  intro a ha'
  have hd := e.quotas (a+1) ha'
  exact ⟨_,_,_,exchange_connect hd.width (fun _ => rfl)
    (next_name B garden α ha (v a) (v (a+1)) i (stepSize ℓ) a),
    exchange_depot h (hs a ha'.le) (hs _ ha') e.amount hd.width hd.rate (e.room _ ha')⟩

theorem start_chain
    (e : Itinerary ℓ M C S t₀ m₀ u₀ ε ζ rates loss copies)
    (hu : Sheet ℓ N M R b k₀ j C S θ ε) (hz : ℓ.zoned L)
    (ho : StrictMono (fun i => B.cal.layer (α (finProdFinEquiv.symm i))))
    (hw : verified B garden α ℓ i R b k₀ j θ v A₀) :
    (tour B garden α ha ℓ i v 0).Realization ℓ (A₀ 0) (B.chart.profile (0,0))
      (fun c => Mott.turn (B.contacts.replace c π)) C S (rates 0) := by
  have ht : sh L ℓ i 0 = 0 := by rw [sh,zero_mul,offset_zero]
  have hw' := hw 0
  rw [ht] at hw'
  have h' := initial_realization B garden α ha (v 0) hu hz e.start ho hw'
  rw [tour,ht]
  exact { h' with
    season := widen_season h'.season e.fine.pos (e.order 0 (Nat.zero_le _))
    costs := e.costs 0 (Nat.zero_le _) }

end Mott.Wind
