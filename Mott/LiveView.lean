module

public import Mott.Scanner

/-! # A faithful interior view of the actual circuit -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

set_option synthInstance.maxSize 512
variable {τ : Type} {p d K : ℕ} [NeZero K]

variable {T J R b k₀ j a N M : ℕ} {θ : ℝ} [NeZero L] [NeZero T]
namespace Book
variable (B : Book τ L K n m p d) {F : Frame T L} {x : τ → Chime T}

open Chime
variable (α : Stamp N M ≃ τ) {i : B.Mark} {t : Stamp N M} {u : Site T}

variable [NeZero p] [DecidableEq τ] {π : Reel p n m}


def label (F : Frame T L) (u : Site T) := B.name (F.loc u)

omit [DecidableEq τ] in
theorem left_iff (ha : B.Aligned π) (H : B.Shows F x) (hu : Interior u 1) :
    (B.boardStage α ha.follows).left i = (t,B.label F u) ↔
      B.trial i = α t ∧ (B.path i).x = F.loc u := by
  change (α.symm (B.trial i),B.source π i) = (t,B.name (F.loc u)) ↔ _
  rw [Prod.mk.injEq,α.symm_apply_eq,B.source_iff ha (H.1 _ (F.at_window hu))]

omit [DecidableEq τ] in
theorem right_iff (ha : B.Aligned π) (H : B.Shows F x) (hu : Interior u 1) :
    (B.boardStage α ha.follows).right i = (t,B.label F u) ↔
      B.trial i = α t ∧ (B.path i).y = F.loc u := by
  change (α.symm (B.trial i),B.sink π i) = (t,B.name (F.loc u)) ↔ _
  rw [Prod.mk.injEq,α.symm_apply_eq,B.sink_iff ha (H.1 _ (F.at_window hu))]

theorem gate_iff (ha : B.Aligned π) (H : B.Shows F x) (hu : Interior u 1) :
    InputOf (B.switchboard α ha.follows) i (t,B.label F u) ↔
      meets (x (α t)) u ∧ (B.scanner α F).get t = some i := by
  let A := B.boardStage α ha.follows
  change A.left i = (t,B.label F u) ∨ A.right i = (t,B.label F u) ↔ _
  rw [B.left_iff α ha H hu,B.right_iff α ha H hu,← and_or_left]
  constructor
  · rintro ⟨ht,hh⟩
    have hw : B.watches F i := mem_touches.mpr
      (by rcases hh with h|h
          · exact .inl (show (B.path i).x ∈ F.window by rw [h]; exact F.at_window hu)
          exact .inr (show (B.path i).y ∈ F.window by rw [h]; exact F.at_window hu))
    have hr := (B.reads_iff α H).mpr ⟨hw,ht⟩
    exact ⟨(B.read_meets α H hr).mpr hh,hr⟩
  rintro ⟨hm,hr⟩
  exact ⟨((B.reads_iff α H).mp hr).2,(B.read_meets α H hr).mp hm⟩

theorem flip_rule (ha : B.Aligned π) (H : B.Shows F x) (hu : Interior u 2)
    (c : Toss B.Mark) {v : Bool} (hv : (B.scanner α F).Reads t c v) :
    (B.boardStage α ha.follows).flip c (t,B.label F u) =
      (t,B.label F (act (x (α t)) v u)) := by
  have hu' := hu.mono (show 1 ≤ 2 by decide)
  by_cases hm : meets (x (α t)) u
  · obtain ⟨i,hi⟩ := B.read_hit α H hu' hm
    have ht := ((B.reads_iff α H).mp hi).2
    obtain ⟨e,he,h₁,h₂⟩ := B.read_edge α H hi
    rw [he,meets] at hm
    have hn : Interior (act (some e) true u) 1 := hu.shift (by
      have hh := moved (some e) true u
      simp only [toll] at hh
      split at hh <;> omega)
    rw [he]
    rcases hm with h|h
    · subst u
      simp only [act,ite_true,exchange,swap_apply_left] at hn
      have hl := (B.left_iff α ha H hu').mpr ⟨ht,h₁.symm⟩
      have hr := (B.right_iff α ha H hn).mpr ⟨ht,h₂.symm⟩
      rw [← hl,Pairs.flip_left,hl,hr,hv i hi]
      cases v <;> simp [act,exchange]
    subst u
    simp only [act,ite_true,exchange,swap_apply_right] at hn
    have hl := (B.left_iff α ha H hn).mpr ⟨ht,h₁.symm⟩
    have hr := (B.right_iff α ha H hu').mpr ⟨ht,h₂.symm⟩
    rw [← hr,Pairs.flip_right,hl,hr,hv i hi]
    cases v <;> simp [act,exchange]
  rw [Chime.stay hm]
  have hn (i : B.Mark) : ¬InputOf (B.switchboard α ha.follows) i (t,B.label F u) :=
    fun h => hm ((B.gate_iff α ha H hu').mp h).1
  exact Pairs.flip_other _ _ _ (fun i hi => hn i (.inl hi.symm))
    (fun i hi => hn i (.inr hi.symm))

theorem view (ha : B.Aligned π) (H : B.Shows F x) :
    View (B.switchboard α ha.follows) (B.label F) (x ∘ α) (B.scanner α F) := by
  refine ⟨?_,fun _ _ hu _ => B.gate_iff α ha H (hu.mono (by decide)),
    fun _ _ hu => B.read_hit α H (hu.mono (by decide)),?_⟩
  · intro u v hu hv he
    exact F.injective (B.name_inj (H.1 _ (F.at_window hu)) (H.1 _ (F.at_window hv)) he)
  intro t u hu c v hv
  change dial (seamOnly N M (turn π)) ((B.boardStage α ha.follows).flip c _) = _
  rw [B.flip_rule α ha H hu c hv]
  let z := act (x (α t)) v u
  have hz : Interior z 1 := hu.shift (by
    have hh := moved (x (α t)) v u
    simp only [toll] at hh
    unfold z; split at hh <;> omega)
  change (tick N M t,seamOnly N M (turn π) t.1 t.2 (B.name (F.loc z))) =
    (tick N M t,B.name (F.loc z))
  rw [seamOnly]; split
  · rw [B.fixed_name ha (H.1 _ (F.at_window hz))]
  rfl

end Book
end Mott
