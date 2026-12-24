module

public import Mott.Picker

/-! # A trial in a window reads the unique actual switch there -/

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


def scanner (F : Frame T L) : Picker B.Mark (Stamp N M) where
  get t := if h : ∃ i, B.watches F i ∧ B.trial i = α t then some h.choose else none
  single := by
    have he (t : Stamp N M) (i : B.Mark)
        (h : (if h : ∃ i, B.watches F i ∧ B.trial i = α t then some h.choose else none) =
          some i) : B.trial i = α t := by
      split at h
      next f => rw [← Option.some.inj h]; exact f.choose_spec.2
      contradiction
    intro s t i hs ht
    exact α.injective ((he s i hs).symm.trans (he t i ht))

theorem reads_iff (H : B.Shows F x) :
    (B.scanner α F).get t = some i ↔ B.watches F i ∧ B.trial i = α t := by
  simp only [scanner]
  split
  next h =>
    rw [Option.some.injEq]
    refine ⟨fun he => he ▸ h.choose_spec,fun hi => ?_⟩
    exact B.watches_unique H h.choose_spec.1 hi.1 (h.choose_spec.2.trans hi.2.symm)
  next h => exact iff_of_false (by simp) fun hi => h ⟨i,hi⟩

theorem sees_iff (H : B.Shows F x) :
    (B.scanner α F).sees i ↔ B.watches F i := by
  exact ⟨fun ⟨_,ht⟩ => ((B.reads_iff α H).mp ht).1,
    fun hi => ⟨α.symm (B.trial i),(B.reads_iff α H).mpr ⟨hi,(α.apply_symm_apply _).symm⟩⟩⟩

theorem read_edge (H : B.Shows F x) (he : (B.scanner α F).get t = some i) :
    ∃ e, x (α t) = some e ∧ F.loc (src e) = (B.path i).x ∧
      F.loc (dst e) = (B.path i).y := by
  obtain ⟨hw,ht⟩ := (B.reads_iff α H).mp he
  let f : ↥(touches F.window) := ⟨_,hw⟩
  exact ⟨F.lens f,(H.2 _ f).mpr ⟨i,ht,rfl⟩,F.lens_src f,F.lens_dst f⟩

theorem read_hit (H : B.Shows F x) (hu : Interior u 1) (hm : meets (x (α t)) u) :
    ∃ i, (B.scanner α F).get t = some i := by
  cases he : x (α t) with
  | none => rw [he] at hm; contradiction
  | some e =>
    rw [he,meets] at hm
    obtain ⟨f,hf⟩ := F.lens_surj (e := e) (by rcases hm with h|h; exact .inl (h.symm ▸ hu); exact .inr (h.symm ▸ hu))
    obtain ⟨i,ht,hi⟩ := (H.2 _ f).mp (by rw [hf,he])
    exact ⟨i,(B.reads_iff α H).mpr ⟨by rw [watches,hi]; exact f.property,ht⟩⟩

theorem read_meets (H : B.Shows F x) (he : (B.scanner α F).get t = some i) :
    meets (x (α t)) u ↔ (B.path i).x = F.loc u ∨ (B.path i).y = F.loc u := by
  obtain ⟨e,hh,h₁,h₂⟩ := B.read_edge α H he
  rw [hh,meets,← h₁,← h₂,F.injective.eq_iff,F.injective.eq_iff]

end Book
end Mott
