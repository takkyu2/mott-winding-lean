module

public import Winding.GridFair
public import Winding.PlotLaw

/-! # Paths in the full family of charts, with a common precision schedule -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Route
set_option synthInstance.maxSize 512

open BoxGrid Chime Atlas
variable {L H K p d n m N M R b a k₀ j C S : ℕ} {θ ε : ℝ}
variable {τ : Type} [NeZero L] {X Z x : Point} {i : Axis} {g : Garden H L}
  {s t δ : Site L} {ℓ : Layout H} {A : Point → Prop}

variable [NeZero K] [NeZero (3*H)] [NeZero p] [DecidableEq τ] [Fintype τ]
variable (B : Book τ L K n m p d) (garden : Garden H L) (α : Stamp N M ≃ τ)
  {π : Reel p n m} (ha : B.Aligned π)

variable {ζ : ℝ} {u₀ g₀ z₀ m₀ t₀ : ℕ} {rates loss : ℕ → ℝ} {copies : ℕ → ℕ}
variable {t : Bridge.Index ℓ.b} {f : ℕ → Bridge.Index ℓ.b}
  {v : Bridge.Index ℓ.b → Point → τ → Chime (3*H)}
  {As : Bridge.Index ℓ.b → Point → Prop} {m₁ : ℕ} {K₁ v₁ : ℝ}

structure Rules (ℓ : Layout H) (M C S t₀ m₀ u₀ : ℕ) (ε ζ : ℝ)
    (rates loss : ℕ → ℝ) (copies : ℕ → ℕ) : Prop where
  start : Costs ℓ M C S ε
  fine : FineRate ℓ.b ε
  amount : 4*m₀ ≤ 2^(8*u₀)
  order : ∀ a ≤ Bridge.depth ℓ.b, ε ≤ rates a
  costs : ∀ a ≤ Bridge.depth ℓ.b, Costs ℓ M C S (rates a)
  rates_ok : ∀ a ≤ Bridge.depth ℓ.b, FineRate ℓ.b (rates a)
  quotas : ∀ a ≤ Bridge.depth ℓ.b, Quota ℓ M t₀ (copies a) m₀ (rates a) ζ (loss a)
  room : ∀ a ≤ Bridge.depth ℓ.b, 1 ≤ (m₀:ℝ)*loss a
  pay : ∀ a < Bridge.depth ℓ.b, ((ℓ.B:ℝ)+1)*rates a ≤ 2*loss (a+1)*(1/8)


def maps (ℓ : Layout H) (v : Bridge.Index ℓ.b → Point → τ → Chime (3*H))
    (t : Bridge.Index ℓ.b) :=
  localAtlas B garden (Bridge.origin L ℓ t) α ha (v t)

def checked (ℓ : Layout H) (R b k₀ j : ℕ) (θ : ℝ)
    (v : Bridge.Index ℓ.b → Point → τ → Chime (3*H)) (As : Bridge.Index ℓ.b → Point → Prop) :=
  ∀ t X, ℓ.useful (As t) X →
    Screen R b k₀ j (tolerance ℓ.K) ℓ.a θ (v t X ∘ α) ∧
      B.Shows (sceneAt garden (Bridge.origin L ℓ t) X) (v t X)

def supported (ℓ : Layout H) (As : Bridge.Index ℓ.b → Point → Prop) :=
  (∀ t i, stocked ℓ i (As t)) ∧ ∀ t, Plots.Tame ℓ (As t)

theorem chain (h : Climb ℓ g₀ u₀ z₀ L)
    (e : Rules ℓ M C S t₀ m₀ u₀ ε ζ rates loss copies)
    (hu : Sheet ℓ N M R b k₀ j C S θ ε) (hz : ℓ.zoned L)
    (hw : checked B garden α ℓ R b k₀ j θ v As)
    (hs : supported ℓ As) (hf : Bridge.Walk L ℓ t f) :
    Chain (maps B garden α ha ℓ v ∘ f) ℓ (As ∘ f) (Bridge.length t) C S t₀ m₀ rates loss copies ζ := by
  have hl := Bridge.length_bound t
  refine ⟨fun a h' => widen_season (at_season B garden _ α ha _ hu hz e.start.rows (hw (f a)))
    e.fine.pos (e.order a (h'.trans hl)),fun a h' => e.costs _ (h'.trans hl),
    fun a h' => e.rates_ok _ (h'.trans hl),fun a h' => e.quotas _ (h'.trans hl),
    fun a h' => e.pay _ (h'.trans_le hl),?_⟩
  intro a ha'
  obtain ⟨i,hi⟩ := hf.step a ha'
  have hn : a+1 ≤ Bridge.depth ℓ.b := ha'.trans_le hl
  have hd := e.quotas _ hn
  refine ⟨_,_,_,exchange_connect hd.width (fun _ => rfl) ?_,exchange_depot h
    (hs.1 (f a) i) (hs.1 (f (a+1)) i) e.amount hd.width hd.rate (e.room _ hn)⟩
  intro y
  apply congrArg B.name
  rw [hi,wrap_shift,add_assoc,add_comm (offset L i _)]

end Mott.Wind.Route
