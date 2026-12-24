module

public import Winding.PathGrid
public import Winding.PlotWatch

/-! # Localizing missed road tests and separating the two kinds of witnesses -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Plots
set_option synthInstance.maxSize 512

open BoxGrid Atlas
set_option exponentiation.threshold 4096

variable {H L g u z b k n r m a l : ℕ} {ℓ : Layout H} {X Y Z x y : Point}
  {U V W : Finset Point} {I I' : Finset ℕ} {f : ℕ → Point} {A E : Point → Prop}
  {i j : ℕ} {θ : ℝ}

open Chime Passage Road
variable [NeZero L] {v : ℕ → Site L} {q : Site L → ℕ} {d₀ : Axis} {δ s t₀ : Site L}

omit [NeZero L] in
theorem missed (ha : Tame ℓ A) (hx : X ∈ ℓ.blocks) (hw : ¬ℓ.useful A X) :
    ∃ k ≤ ℓ.n, ¬ready ℓ.b A k (parent (ℓ.b^k) X) := by
  by_contra! hn
  refine hw ⟨hx,fun k hk => ?_⟩
  by_cases hl : k ≤ ℓ.n
  · exact hn k hl
  have hp := ℓ.base_pos
  apply (solo_calm ha.1).top.above hp (by omega) hk
  rw [mem_tiles (pow_pos hp _),parent_extend hk]
  exact (mem_tiles (pow_pos hp _)).mp hx

theorem bad_seed (h : Climb ℓ g u z L) (ho : ℓ.o = fun _ => 2) (hs : middle ℓ s δ)
    (ha : Tame ℓ A) (ht : separation s t₀ ≤ stepSize ℓ/4)
    (hw : ¬Safe H (12*ℓ.B) (openSite ℓ A E) (coords (t₀-δ))) :
    Seed ℓ.b ℓ.n (fun X => X ∈ ℓ.blocks) (fun y => ¬(A y ∧ E y)) (home H δ t₀) := by
  unfold Safe at hw
  push Not at hw
  obtain ⟨y,hy,hn⟩ := hw
  let X := parent H y
  have hx : X ∈ ℓ.blocks :=
    hs.inside h ho (((separated_local ((hs.pad h).mono (by omega : stepSize ℓ/4 ≤ stepSize ℓ))
      ht).trans hy).mono (by have := width_min h; have := ℓ.gap; omega))
  have he : Near 1 (home H δ t₀) X := close_box ℓ.width hy (by have := ℓ.gap; omega)
  by_cases hm : E X
  · obtain ⟨k,hk,hk'⟩ := missed ha hx (fun h' => hn ⟨hx,h',hm⟩)
    obtain ⟨U,hu,h₁,h₂⟩ := trouble_fixed ℓ.base_pos hk'
    exact ⟨k,hk,X,hx,he,U,hu,h₁,fun x h h' => h₂ _ h h'.1⟩
  exact ⟨0,Nat.zero_le _,X,hx,he,{X},by simp [arena],by simp,by simp [hm]⟩

omit [NeZero L] in
theorem locate (ha : Tame ℓ A) (he : Tame ℓ E) (hj : j ≤ ℓ.n)
    (hf : Found ℓ.b j (fun X => X ∈ ℓ.blocks) (fun y => ¬(A y ∧ E y)) f I) :
    j < ℓ.n ∧ ∃ i ∈ I, ∃ X ∈ failures ℓ j A ∪ failures ℓ j E, Near 1 (f i) X := by
  obtain ⟨i,hi,X,hx,hn,U,hu,hU⟩ := hf
  rcases lots_cover A E hU with h₁|h₂
  · have hw : unsafeHere ℓ.b j X A := ⟨U,hu,h₁⟩
    refine ⟨lt_of_le_of_ne hj (fun h' => ha.1 ⟨X,hx,h' ▸ hw⟩),i,hi,X,
      mem_union_left _ (mem_filter.mpr ⟨hx,hw⟩),hn⟩
  have hw : unsafeHere ℓ.b j X E := ⟨U,hu,h₂⟩
  exact ⟨lt_of_le_of_ne hj (fun h' => he.1 ⟨X,hx,h' ▸ hw⟩),i,hi,X,
    mem_union_right _ (mem_filter.mpr ⟨hx,hw⟩),hn⟩

end Mott.Wind.Plots
