module

public import Winding.LocalAtlas

/-! # The initial chart uses the original labelling of the canonical mesh -/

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


omit [NeZero (3*H)] [Fintype τ] in
theorem zero_chart : localAtlas B garden 0 α ha w = B.landscape garden α ha w := by
  have hs (X) : sceneAt garden 0 X = garden.scene X := by
    rw [sceneAt,add_zero]
  simp only [localAtlas,Book.landscape,sub_zero,add_zero,hs]

theorem initial_realization (hu : Sheet ℓ N M R b k₀ j C S θ ε)
    (hz : ℓ.zoned L) (hc : Costs ℓ M C S ε)
    (ho : StrictMono (fun i => B.cal.layer (α (finProdFinEquiv.symm i))))
    (hw : ∀ X, ℓ.useful A X →
      Screen R b k₀ j (tolerance ℓ.K) ℓ.a θ (w X ∘ α) ∧ B.Shows (sceneAt garden 0 X) (w X)) :
    (localAtlas B garden 0 α ha w).Realization ℓ A (B.chart.profile (0,0))
      (fun c => Mott.turn (B.contacts.replace c π)) C S ε := by
  have hs := at_season B garden 0 α ha w hu hz hc.rows hw
  have h₀ (x) (hx : ℓ.useful A (parent H x)) : B.Regular (wrap L x) := by
    have hr := (hw _ hx).2.1 _ (local_window (hz _ hx.1))
    rwa [add_zero] at hr
  rw [zero_chart] at hs ⊢
  refine ⟨hs,B.fence garden α ha w h₀,hc,hz,fun _ => rfl,fun _ => rfl,?_,
    fun c => B.board_section α ha.follows c ho,fun c => B.board_turn α ha.follows c ho⟩
  intro s h
  have hr := h₀ _ h
  rw [wrap_coords] at hr
  have ht := B.regular_count hr
  rw [atTime,B.chart.source] at ht
  exact ht

omit [NeZero (3*H)] [Fintype τ] in
theorem next_name (w' : Point → τ → Chime (3*H)) (i : Axis) (a j : ℕ) (x : Point) :
    (localAtlas B garden (offset L i ((j+1)*a)) α ha w').name x =
      (localAtlas B garden (offset L i (j*a)) α ha w).name (shift i a x) :=
  congrArg B.name (offset_step i j a x)

omit [NeZero (3*H)] [NeZero p] in
theorem widen_season {ι : Type} [DecidableEq ι] [Fintype ι] {F : Atlas ι p N M H}
    {e : ℝ} (h : F.Season ℓ A C S ε) (hp : 0 < ε) (he : ε ≤ e) :
    F.Season ℓ A C S e :=
  ⟨h.sound,h.disjoint,fun X hx => (h.forward X hx).trans (pow_le_pow_left₀ hp.le he _),
    fun z hz hu => (h.backward z hz hu).trans (pow_le_pow_left₀ hp.le he _)⟩

end Mott.Wind
