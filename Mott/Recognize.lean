module

public import Mott.System

/-! # Recognizing precisely the switches touching a named particle -/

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


theorem identify (ha : B.Aligned π) (hx : B.Regular x) (hi : B.Input i s)
    (he : past π s = B.name x) : B.chart.site s = x := by
  have hport : markPort π s.1 (B.name x) = s := by
    rw [← he]; simp [past,markPort]
  by_cases h : B.Free s.1 x
  · exact (congrArg B.chart.site hport.symm).trans ((B.stable ha hx _).1 h)
  unfold Free at h; push Not at h
  obtain ⟨j,hj,hb⟩ := h
  have hu := (B.stable ha hx _).2 j hj hb
  have hv : B.Input j (markPort π (B.path j).a (B.name x)) :=
    B.input_iff.mpr ⟨rfl,by rw [hu]; exact hj⟩
  have hw := B.between ha.follows hv hb
  rw [carry_mark,hport] at hw
  have hh := B.exclusive (B.input_cell hi) (B.covers_of_serial j hb.1.le hb.2 (.inr hw))
  subst j
  have ht := (B.input_iff.mp hi).1
  rw [ht] at hb
  exact (lt_irrefl _ hb.1).elim

theorem source_iff (ha : B.Aligned π) (hx : B.Regular x) :
    B.source π i = B.name x ↔ (B.path i).x = x := by
  refine ⟨fun he => (B.left_site _).symm.trans
    (B.identify ha hx (i := i) (.inl rfl) he),?_⟩
  intro h; subst x; exact B.source_at ha _ hx

theorem sink_iff (ha : B.Aligned π) (hx : B.Regular x) :
    B.sink π i = B.name x ↔ (B.path i).y = x := by
  refine ⟨fun he => (B.right_site _).symm.trans
    (B.identify ha hx (i := i) (.inr rfl) he),?_⟩
  intro h; subst x; exact B.sink_at ha _ hx

end Book
end Mott
