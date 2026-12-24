module

public import Winding.Strip

/-! # Charging departures when all incident primal bonds have controlled voltage -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind
set_option synthInstance.maxSize 512
open BoxGrid Chime Atlas

namespace Passage

variable {L H R k a b m u v j l r : ℕ}
  {f : ℕ → Site L} {q : Site L → ℕ} {A E η : ℝ}
  {X Y x y : Point} {i : Axis} {s t δ : Site L} {ℓ : Layout H}
variable {d n : ℕ} {G : Point → Prop}
variable {g c z : ℕ} [NeZero L]
variable {U P : Site L → ℝ}

def tariff (i : Axis) (U P : Site L → ℝ) (s : Site L) : ℕ :=
  if ∀ t, separation s t ≤ 2 → controlsEdges i U P t then 1 else 0

def screened (ℓ : Layout H) (i : Axis) (U P : Site L → ℝ) :=
  ∀ a ≤ chartCount ℓ.b, ∃ G, calm ℓ G ∧
    ∀ s : Site L, Safe H (10*ℓ.B) (intact ℓ G) (coords (s-sh L ℓ i a)) →
      controlsEdges i U P s

omit [NeZero L] in
theorem tariff_le (i : Axis) (U P : Site L → ℝ) (s : Site L) : tariff i U P s ≤ 1 := by
  unfold tariff; split <;> omega

omit [NeZero L] in
theorem tariff_paid (hq : tariff i U P s ≠ 0) (ht : separation s t ≤ 2) :
    controlsEdges i U P t := by
  unfold tariff at hq
  split at hq
  · rename_i h; exact h t ht
  exact False.elim (hq rfl)

theorem unpaid (hg : 32*ℓ.B < H) (hs : cushioned 2 δ s)
    (hin : ∀ y, Near H (coords (s-δ)) y → parent H y ∈ ℓ.blocks)
    (hc : calm ℓ G)
    (he : ∀ s : Site L, Safe H (10*ℓ.B) (intact ℓ G) (coords (s-δ)) → controlsEdges i U P s)
    (hn : tariff i U P s = 0) :
    ∃ r < ℓ.n, exposed H ℓ.b G δ r s := by
  have := ℓ.speed
  by_contra! h
  suffices hp : ∀ t, separation s t ≤ 2 → controlsEdges i U P t by
    rw [tariff,ite_eq_left hp] at hn
    omega
  intro t ht
  apply he
  intro y hy
  have hid := ((separated_local hs ht).trans hy).mono (by omega : 2+10*ℓ.B ≤ H)
  have hm := hin _ hid
  refine ⟨hm,?_⟩
  intro r hr
  rcases eq_or_lt_of_le hr with rfl|hr
  · exact hc _ hm
  exact fun h' => h r hr ⟨_,hid,h'⟩

theorem short_chart (h : Climb ℓ g c z L) (ho : ℓ.o = fun _ => 2)
    (he : screened ℓ i U P) (hs : strip ℓ i (f a)) (hw : within f (stepSize ℓ/4) a b) :
    ∃ G δ, trimmed H ℓ.b G δ ℓ.n f (tariff i U P) a b := by
  obtain ⟨l,hl,hm⟩ := choose_chart h hs
  obtain ⟨G,hg,hg'⟩ := he l hl
  let δ := sh L ℓ i l
  have hp := width_margin h
  have hH := width_min h
  have h₀ := ℓ.width
  have h₁ (j) (hj : a ≤ j) (hj' : j < b) :
      cushioned (extent H ℓ.b ℓ.n) δ (f j) :=
    ((hm.pad h).mono (by omega : extent H ℓ.b ℓ.n + stepSize ℓ/4 ≤ stepSize ℓ)).move
      (hw j hj hj'.le)
  have h₂ (j) (hj : a ≤ j) (hj' : j < b) (y : Point)
      (hy : Near H (coords (f j-δ)) y) : parent H y ∈ ℓ.blocks :=
    hm.inside h ho
      (((separated_local ((hm.pad h).mono (Nat.div_le_self _ _)) (hw j hj hj'.le)).trans hy).mono
        (by omega))
  refine ⟨G,δ,h₁,?_,?_⟩
  · rintro j hj hj' ⟨y,hy,hz⟩
    exact hg _ (h₂ j hj hj' y hy) hz
  intro j hj hj'
  have hh := extent_base (by have := h.radix.wide; omega : 2 ≤ ℓ.b) H ℓ.n
  have := ℓ.gap
  have := ℓ.speed
  exact unpaid ℓ.gap ((h₁ j hj hj').mono (by omega)) (h₂ j hj hj') hg hg'

theorem crossing_estimate (h : Climb ℓ g c z L) (ho : ℓ.o = fun _ => 2)
    (he : screened ℓ i U P) (hab : a ≤ b) (hh : steps f a b)
    (hs : ∀ j, a ≤ j → j < b → strip ℓ i (f j)) :
    spanD f a b ≤ 3*fare f (tariff i U P) a b + (extent H ℓ.b ℓ.n:ℝ) := by
  have hd := h.radix.wide
  rw [show (3:ℝ) = 2+1 by norm_num]
  refine extend_estimate (R := stepSize ℓ/4) (A := 2) (η := 1) hab hh (by norm_num) (by norm_num) (by have := width_pos h; omega) ?_ ?_
  · have hn : 3 * extent H ℓ.b ℓ.n ≤ stepSize ℓ/4 := by have := width_margin h; omega
    rw [one_mul,show (2:ℝ)+1=3 by norm_num]
    exact_mod_cast hn
  intro u v hu hv hb hw
  rcases eq_or_lt_of_le hv with rfl|hv
  · simp [spanD,fare]
  obtain ⟨G,δ,ht⟩ := short_chart h ho he (hs _ hu (hv.trans_le hb)) hw
  exact (passage hd ℓ.width hv.le (hh.part hu hb) ht).trans (add_le_add
    (mul_le_mul_of_nonneg_right (slope_le _) (fare_pos _ _ hv.le)) (slack_bound hd _ _))

end Passage
end Mott.Wind
