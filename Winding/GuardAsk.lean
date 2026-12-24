module

public import Winding.GuardVote

/-! # The tests at all scales in a single chart -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Guard
set_option synthInstance.maxSize 512

open BoxGrid Atlas Plots Shell Probe
variable {H L b k m : ℕ} {ℓ : Layout H} {X Y x y : Point} {A E : Point → Prop}
  {U : Finset Point} {C : ℝ} {anchor : Prop}
variable {α : Type} [Fintype α] {K : Point → Finset α} {F : Finset α → Point → Prop}
  {T V : Finset α}

def pass (ℓ : Layout H) (m : ℕ) (x : Point) (anchor : Prop) (E : Point → Prop) :=
  calm ℓ E ∧ (anchor → closeReady ℓ E x) ∧
    (x ∈ ℓ.blocks → beyond ℓ.b 500 1 ℓ.blocks E ℓ.n m x)

def full (ℓ : Layout H) (m : ℕ) (x : Point) (anchor : Prop) (E : Point → Prop) :=
  Tame ℓ E ∧ (anchor → closeReady ℓ E x) ∧ Bridge.clearOf ℓ E m x

inductive Test (ℓ : Layout H) (m : ℕ) (x : Point) (anchor : Prop) : ((Point → Prop) → ℝ) → Prop
  | top {Y : Point} {U : Finset Point} (hy : Y ∈ ℓ.blocks) (hu : U ∈ arena ℓ.b ℓ.n Y) :
      Test ℓ m x anchor (vote U)
  | high {k : ℕ} {Y : Point} {U : Finset Point} (hx : x ∈ ℓ.blocks) (hm : m < k) (hn : k ≤ ℓ.n)
      (hy : Y ∈ ℓ.blocks ∩ ball (Shell.radius ℓ.b 500 k) x) (hu : U ∈ arena ℓ.b k Y)
      (hv : U ⊆ ball (Shell.radius ℓ.b 500 k) x) : Test ℓ m x anchor (vote U)
  | low {k : ℕ} {Y : Point} (ha : anchor) (hy : Near 1 x Y) (hk : k ≤ m) (hd : k ≤ ℓ.d) :
      Test ℓ m x anchor (fun E => flag (Y ∈ ℓ.blocks ∧ ready ℓ.b E k (parent (ℓ.b^k) Y)))

variable {f : (Point → Prop) → ℝ}

theorem Test.nonneg (ht : Test ℓ m x anchor f) (E : Point → Prop) : 0 ≤ f E := by
  cases ht with
  | top => exact vote_nonneg _ _
  | high => exact vote_nonneg _ _
  | low => exact flag_nonneg _

theorem full.score (he : full ℓ m x anchor E) (ht : Test ℓ m x anchor f) : 1 ≤ f E := by
  cases ht with
  | top hy hu => exact vote_full (fun h => he.1.1 ⟨_,hy,_,hu,scar_two.mp h⟩)
  | high hx hm hn hy hu hv =>
    exact vote_full (fun h => he.2.2 hx _ hm hn ⟨_,hy,_,hu,hv,h⟩)
  | low ha hy hk hd =>
    have h := he.2.1 ha _ hy
    exact (flag_one (And.intro h.1 (h.2 _ hd))).symm.le

def change (b m : ℕ) (C : ℝ) := 2*C + ((b:ℝ)^m)^3*C

theorem weaken {r : Finset α → ℝ} {D : ℝ} (he : Increasing r C) (h : C ≤ D) :
    Increasing r D :=
  ⟨he.mono,fun _ _ ha => (he.steps _ _ ha).trans h⟩

theorem Test.cost (ht : Test ℓ m x anchor f) (hF : localTest K F)
    (hk : ∀ X, ((K X).card:ℝ) ≤ C) (hc : 0 ≤ C) :
    Increasing (fun T => f (F T)) (change ℓ.b m C) := by
  cases ht with
  | top _ hu => exact weaken (cost_vote hF hk hu) (le_add_of_nonneg_right (by positivity))
  | high _ _ _ _ hu _ => exact weaken (cost_vote hF hk hu) (le_add_of_nonneg_right (by positivity))
  | low _ _ h _ => exact weaken (cost_low hF hk hc h _) (le_add_of_nonneg_left (by positivity))

end Mott.Wind.Guard
