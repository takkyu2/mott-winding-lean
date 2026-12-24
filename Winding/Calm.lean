module

public import Winding.Fork

/-! # A top-scale event for each of the two sources of bad blocks -/

@[expose] public section
noncomputable section
open Classical Equiv Finset Filter
namespace Mott.Wind
open BoxGrid Atlas
set_option synthInstance.maxSize 512
set_option exponentiation.threshold 4096

variable {H L N M C S K g u z b k n r d t : ℕ}
  {ε D τ θ : ℝ} {ℓ : Layout H} {X Y Z x y : Point} {U V : Finset Point}
  {Ω : Type} {P : Weighted Ω} {test : Ω → Point → Prop} {A : Point → Prop}


def lots (U : Finset Point) := U.powerset.filter fun V => U.card ≤ 2*V.card

theorem lots_cover (A B : Point → Prop) (h : ∀ x ∈ U, ¬(A x ∧ B x)) :
    (∃ V ∈ lots U, ∀ x ∈ V, ¬A x) ∨ ∃ V ∈ lots U, ∀ x ∈ V, ¬B x := by
  have hc := card_filter_add_card_filter_not (s := U) A
  by_cases hu : U.card ≤ 2*(U.filter A).card
  · right
    refine ⟨_,mem_filter.mpr ⟨mem_powerset.mpr (filter_subset A U),hu⟩,?_⟩
    intro x hx he
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    exact h x hx ⟨hx',he⟩
  left
  exact ⟨_,mem_filter.mpr ⟨mem_powerset.mpr (filter_subset (fun x => ¬A x) U),by omega⟩,
    fun _ hx => (mem_filter.mp hx).2⟩

def unsafeHere (b n : ℕ) (X : Point) (A : Point → Prop) :=
  ∃ U ∈ arena b n X, ∃ V ∈ lots U, ∀ x ∈ V, ¬A x

def unsafePlot (ℓ : Layout H) (A : Point → Prop) :=
  ∃ X ∈ ℓ.blocks, unsafeHere ℓ.b ℓ.n X A

def calm (ℓ : Layout H) (A : Point → Prop) :=
  ∀ X ∈ ℓ.blocks, ¬trouble ℓ.b A ℓ.n X

def intact (ℓ : Layout H) (A : Point → Prop) (X : Point) :=
  X ∈ ℓ.blocks ∧ ∀ k ≤ ℓ.n, ¬trouble ℓ.b A k X

theorem calm_of_two {B : Point → Prop} (ha : ¬unsafePlot ℓ A) (hb : ¬unsafePlot ℓ B) :
    calm ℓ (fun x => A x ∧ B x) := by
  rintro X hx ⟨U,hu,h⟩
  rcases lots_cover A B h with h|h
  · exact ha ⟨X,hx,U,hu,h⟩
  exact hb ⟨X,hx,U,hu,h⟩

theorem calm.top (h : calm ℓ A) : topClear ℓ.b ℓ.d ℓ.n ℓ.o A := by
  intro X hx
  have hp := ℓ.base_pos
  let v : Site (ℓ.b^ℓ.n) := fun _ => ⟨0,pow_pos hp _⟩
  have hc := tiles_subset (pow_pos hp ℓ.n) (pow_pos hp (ℓ.d-ℓ.n)) hx (child_tiles _ v)
  rw [← pow_add,Nat.add_sub_of_le ℓ.height] at hc
  simpa only [parent_child] using clear_ready hp (h _ hc)

theorem calm.use (h : calm ℓ A) (hx : intact ℓ A X) : ℓ.useful A X := by
  refine ⟨hx.1,?_⟩
  intro k hk
  by_cases hl : k ≤ ℓ.n
  · exact clear_ready ℓ.base_pos (hx.2 k hl)
  have hp := ℓ.base_pos
  apply h.top.above hp (by omega) hk
  rw [mem_tiles (pow_pos hp _),parent_extend hk]
  exact (mem_tiles (pow_pos hp _)).mp hx.1

theorem trouble_mono {B : Point → Prop} (h : ∀ x, B x → A x) (hx : trouble b A k X) :
    trouble b B k X := by
  obtain ⟨U,hu,hx⟩ := hx
  exact ⟨U,hu,fun x hx' hb => hx x hx' (h x hb)⟩

theorem calm.left {B : Point → Prop} (h : calm ℓ (fun x => A x ∧ B x))
    (hx : intact ℓ (fun x => A x ∧ B x) X) : ℓ.useful A X := by
  have ha {k : ℕ} {X : Point} := trouble_mono (k := k) (X := X) (b := ℓ.b) (A := A) (B := fun x => A x ∧ B x) (fun _ hx => hx.1)
  have hc : calm ℓ A := fun _ hy hh => h _ hy (ha hh)
  exact hc.use ⟨hx.1,fun _ hk hh => hx.2 _ hk (ha hh)⟩

end Mott.Wind
