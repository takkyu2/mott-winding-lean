module

public import Mott.Align

/-! # One fixed logical name at a regular site, even across suspended excursions -/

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


def Ends (i : B.Mark) (x : Site L) := x = (B.path i).x ∨ x = (B.path i).y

def Free (t : Stamp n m) (x : Site L) :=
  ∀ i, B.Ends i x → ¬(B.path i).inside t

omit [NeZero p] in
theorem free_start (hi : B.Ends i x) : B.Free (B.path i).a x := by
  intro j hj hb
  have h := B.exclusive (B.covers_at i hi) (B.covers_of_serial j hb.1.le hb.2 hj)
  subst j
  exact lt_irrefl _ hb.1

omit [NeZero p] in
theorem free_zero (x : Site L) : B.Free (0,0) x := by
  intro i _ he
  have hh := he.1
  rw [serial_zero] at hh
  exact Nat.not_lt_zero _ hh

omit [NeZero p] in
theorem free_count (hx : B.Regular x) (hf : B.Free t x) : input (atTime B.z t) x = 1 := by
  by_cases h : ∃ i, B.Covers i t.1 x
  · obtain ⟨i,hi⟩ := h
    rw [B.count_at (t := t) hi,Trip.count,ite_eq_right (hf i hi.2.2)]
  rw [input,B.quiet (t := t) hx (not_exists.mp h)]; rfl

def Stable (π : Reel p n m) (x : Site L) (t : Stamp n m) :=
  (B.Free t x → B.chart.site (markPort π t (B.name x)) = x) ∧
  ∀ i, B.Ends i x → (B.path i).inside t →
    B.chart.site (markPort π (B.path i).a (B.name x)) = x

theorem stable_dest (ha : B.Aligned π) (hx : B.Regular x)
    (ht : B.Stable π x t) (hf : B.Free (tick n m t) x) :
    B.chart.dest (markPort π t (B.name x)) = x := by
  by_cases h : B.Free t x
  · have hs := ht.1 h
    by_cases he : ∃ i, B.Covers i t.1 x
    · obtain ⟨i,hi⟩ := he
      have hn : t ≠ (B.path i).a := by
        intro he; subst t
        exact hf i hi.2.2 (((B.path i).inside_tick _).mpr ⟨le_rfl,B.later i⟩)
      have hn' : t ≠ (B.path i).b := by
        intro he; subst t
        exact h i hi.2.2 (B.last_inside i)
      rw [(B.column hs hi).2]
      simp [markPort,Trip.sendTo,hn,hn']
    exact B.idle_dest (s := markPort π t (B.name x))
      (by rw [hs]; exact B.quiet hx (not_exists.mp he)) |>.trans hs
  unfold Free at h
  push Not at h
  obtain ⟨i,hi,hb⟩ := h
  have he : t = (B.path i).b := by
    apply serial_injective
    refine le_antisymm hb.2 (not_lt.mp ?_)
    exact fun hh => hf i hi (((B.path i).inside_tick t).mpr ⟨hb.1.le,hh⟩)
  have hs := ht.2 i hi hb
  have hu : B.Input i (markPort π (B.path i).a (B.name x)) :=
    B.input_iff.mpr ⟨rfl,by rw [hs]; exact hi⟩
  have hh := ha.straight _ _ hu
  rw [exitAt,carry_mark,hs] at hh
  rwa [he]

theorem stable (ha : B.Aligned π) (hx : B.Regular x) (t : Stamp n m) :
    B.Stable π x t := by
  refine tick_induction (A := B.Stable π x) ?_ ?_ t
  · exact ⟨fun _ => by rw [mark_zero]; exact B.name_site hx,
      fun i hi hb => (B.free_zero x i hi hb).elim⟩
  intro u hu ih
  constructor
  · intro hf
    have he := ha.follows (markPort π u (B.name x))
    rw [mark_step,ite_eq_right hu,Perm.one_apply] at he
    exact he.trans (B.stable_dest ha hx ih hf)
  intro i hi hb
  obtain ⟨h₁,h₂⟩ := ((B.path i).inside_tick u).mp hb
  rcases eq_or_lt_of_le h₁ with h|h
  · have he := serial_injective h
    subst u; exact ih.1 (B.free_start hi)
  exact ih.2 i hi ⟨h,h₂.le⟩

theorem fixed_name (ha : B.Aligned π) (hx : B.Regular x) : turn π (B.name x) = B.name x := by
  have ht : tick n m (terminal n m) = (0,0) := by simp [terminal]
  have hv := ha.follows (markPort π (terminal n m) (B.name x))
  rw [mark_step,ite_eq_left rfl,ht,mark_zero,
    B.stable_dest ha hx (B.stable ha hx _) (by rw [ht]; exact B.free_zero _)] at hv
  exact congrArg Prod.snd (B.seat_unique rfl hv (B.regular_count hx))

theorem start_name (ha : B.Aligned π) (hx : B.Regular x) (hi : B.Ends i x) :
    markPort π (B.path i).a (B.name x) = B.atSeat (B.path i).a x :=
  B.seat_unique rfl ((B.stable ha hx _).1 (B.free_start hi)) (B.launch_one i hi)

end Book
end Mott
