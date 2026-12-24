module

public import Winding.Recorder
public import Winding.SelectEnergy

/-! # Recording the number of particles in the same cycle -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix
namespace Mott.Wind
set_option synthInstance.maxSize 512

namespace Recorder


variable (P : Recorder)
variable {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] {K p n m : ℕ}
variable {A' : Type} [Fintype A']

variable (g : ℕ → ℝ)

def count (d : A → ℝ) (f : Perm A) :=
  ∑ C ∈ loops f, g C.card * P.read (∑ x ∈ C, d x) 0 2

def through {α : Type} [Fintype α] (u : Fin p ↪ α) (d : α → ℝ) (f : Perm α) :=
  ∑ C ∈ loops f, g (sectionLabels u C).card * P.read (∑ x ∈ C, d x) 0 2

theorem sum_image_loops {f : Perm A} {g : Perm S}
    {s : A → S} (hs : Function.Surjective s)
    (hh : ∀ x y, f.SameCycle x y ↔ g.SameCycle (s x) (s y))
    {d : A → ℝ} {e : S → ℝ}
    (he : ∀ B ∈ loops f, (∑ x ∈ B, d x) = ∑ y ∈ B.image s, e y)
    (F : Finset A → ℝ → ℝ) (G : Finset S → ℝ → ℝ)
    (hd : ∀ B ∈ loops f, ∀ x, F B x = G (B.image s) x) :
    ∑ B ∈ loops f, F B (∑ x ∈ B, d x) = ∑ C ∈ loops g, G C (∑ y ∈ C, e y) := by
  have hi (x) : (loop f x).image s = loop g (s x) := by
    ext z
    obtain ⟨y,rfl⟩ := hs z
    rw [mem_image,mem_loop,← hh]
    refine ⟨?_,fun h => ⟨y,mem_loop.mpr h,rfl⟩⟩
    rintro ⟨u,hu,he'⟩
    rw [hh,← he',← hh]
    exact mem_loop.mp hu
  have hp (B) (hb : B ∈ loops f) (x) : s x ∈ B.image s ↔ x ∈ B := by
    obtain ⟨u,_,rfl⟩ := mem_image.mp hb
    rw [hi,mem_loop,mem_loop,hh]
  refine sum_bij (fun B _ => B.image s) ?_ ?_ ?_ ?_
  · intro B hb
    obtain ⟨x,_,rfl⟩ := mem_image.mp hb
    rw [hi]; exact listed _ _
  · intro B hb D hd he
    ext x
    rw [← hp _ hb,← hp _ hd,he]
  · intro B hb
    obtain ⟨x,rfl⟩ := representative hb
    obtain ⟨a,rfl⟩ := hs x
    exact ⟨loop f a,listed _ _,hi _⟩
  intro B hb
  rw [hd _ hb,he _ hb]


theorem count_conj (f h : Perm A) (d : A → ℝ) :
    count P g (d ∘ h) (h⁻¹ * f * h) = count P g d f := by
  unfold count
  refine sum_image_loops (e := d) (d := d ∘ h) (f := h⁻¹ * f * h) (g := f) h.surjective ?_ (fun B _ => (sum_image h.injective.injOn).symm)
    (fun C x => g C.card * P.read x 0 2) (fun C x => g C.card * P.read x 0 2) ?_
  · intro x y
    simpa only [inv_inv] using (Perm.sameCycle_conj (g := h⁻¹) (f := f) (x := x) (y := y))
  intro B _ x
  rw [card_image_of_injective _ h.injective]

theorem mem_section {α : Type} (u : Fin p ↪ α) (B : Finset α) (a : Fin p) :
    a ∈ sectionLabels u B ↔ u a ∈ B := by simp [sectionLabels]

theorem at_section (π : Reel p n m) {B : Finset (Port p n m)} (hb : B ∈ loops (dial π)) :
    sectionLabels (sectionAt (0,0)) B = B.image (past π) := by
  ext j
  rw [mem_section,← past_inside π B hb (0,0)]
  simp [markPort]
  rfl

omit [DecidableEq S] in
theorem dial_count (hp : p ≤ K) (δ : S → S → ℝ) (z : Film S K n m) (π : Reel p n m) :
    through P g (sectionAt (0,0)) (filmD hp δ z) (dial π) =
      count P g (routeD hp δ z π) (Mott.turn π) := by
  unfold through count
  refine sum_image_loops (fun a => ⟨_,past_zero π a⟩) (same_past π)
    (fun B hb => sum_past π B hb (filmD hp δ z))
    (fun C x => g (sectionLabels (sectionAt (0,0)) C).card * P.read x 0 2)
    (fun C x => g C.card * P.read x 0 2) ?_
  intro B hb x
  rw [at_section π hb]

end Recorder
end Mott.Wind
