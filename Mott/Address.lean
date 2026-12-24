module

public import Mott.Recognize

/-! # Only a regular logical name can move between two regular sites when aligned -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

set_option synthInstance.maxSize 512
variable {τ : Type} {p d K : ℕ} [NeZero K]

namespace Book
variable (B : Book τ L K n m p d) {x y : Site L} {t u : Stamp n m}
  {l : Fin (m+1)} {π : Reel p n m}

variable [NeZero p] {i j : B.Mark} {s : Port p n m}

variable {v : Port p n m}

variable {a : Fin p} {Q : Site L → Prop}


def address (a : Fin p) := B.chart.site ((0,0),a)

omit [NeZero p] in
theorem follows_edge (s : Port p n m) :
    B.chart.dest s ∈ (cubicGraph L).hood (B.chart.site s) := by
  obtain ⟨h,he⟩ := B.located (s := s) rfl
  rw [he]
  exact B.routed _ _ _ _

theorem name_address (hx : B.Regular (B.address a)) : a = B.name (B.address a) :=
  congrArg Prod.snd (B.seat_unique (s := ((0,0),a)) rfl rfl (B.regular_count hx))

omit [NeZero p] in
theorem free_end (hi : B.Ends i x) : B.Free (tick n m (B.path i).b) x := by
  intro j hj hb
  obtain ⟨hu,hv⟩ := ((B.path j).inside_tick _).mp hb
  have he := B.exclusive (B.covers_of_serial i (B.valid i).order le_rfl hi)
    (B.covers_of_serial j hu hv.le hj)
  subst j
  exact lt_irrefl _ hv

theorem regular_departure (ha : B.Aligned π) (hx : B.Regular x)
    (hf : B.Free t x) (hs : B.chart.site (markPort π t a) = x) :
    B.Regular (B.address a) := by
  have h := B.single (s := markPort π t a) (v := markPort π t (B.name x))
    rfl (hs.trans ((B.stable ha hx t).1 hf).symm)
    (by rw [hs]; exact B.free_count hx hf)
  have he : a = B.name x := (offsetPerm π t).injective (congrArg Prod.snd h)
  rwa [he,address,B.name_site hx]

theorem regular_arrival (ha : B.Aligned π) (hx : B.Regular x)
    (hf : B.Free (tick n m t) x) (hs : B.chart.dest (markPort π t a) = x) :
    B.Regular (B.address a) := by
  have h₁ := (ha.follows (markPort π t a)).trans hs
  have h₂ := (ha.follows (markPort π t (B.name x))).trans
    (B.stable_dest ha hx (B.stable ha hx _) hf)
  have he := B.single (s := dial π (markPort π t a)) (v := dial π (markPort π t (B.name x)))
    rfl (h₁.trans h₂.symm) (by rw [h₁]; exact B.free_count hx hf)
  have he' : a = B.name x := (offsetPerm π t).injective
    (congrArg Prod.snd ((dial π).injective he))
  rwa [he',address,B.name_site hx]

theorem regular_motion (ha : B.Aligned π) (hx : B.Regular (B.chart.site (markPort π t a)))
    (hy : B.Regular (B.chart.dest (markPort π t a)))
    (hn : B.chart.dest (markPort π t a) ≠ B.chart.site (markPort π t a)) :
    B.Regular (B.address a) := by
  let s := markPort π t a
  by_cases hu : ∃ i, B.Covers i t.1 (B.chart.site s)
  swap
  · exact (hn (B.idle_dest (B.quiet hx (not_exists.mp hu)))).elim
  obtain ⟨i,hi⟩ := hu
  have hm := (B.column (s := s) rfl hi).2
  rw [Trip.sendTo] at hm
  split at hm
  next h =>
    refine B.regular_departure ha hx ?_ rfl
    nth_rw 1 [show t = (B.path i).a from h.1]
    exact B.free_start (i := i) (.inl h.2.1)
  split at hm
  next h =>
    refine B.regular_arrival ha hy ?_ rfl
    nth_rw 1 [show t = (B.path i).b from h.1]
    exact B.free_end (i := i) (.inl hm)
  exact (hn hm).elim

end Book
end Mott
