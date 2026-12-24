module

public import Winding.Tariff

/-! # The truncated minimum dual cost

The transverse coordinate is e. No endpoints on the opposite transverse
sides are identified. There is always a feasible cost, even at an
unreachable vertex, by the explicit truncation alternative.
-/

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
variable {e : Axis}

def feasible (ℓ : Layout H) (i e : Axis) (q : Site L → ℕ) (s : Site L) (r : ℕ) :=
  r = stepSize ℓ/4 ∨ ∃ (f : ℕ → Site L) (b : ℕ), (f 0 e).val = bottom ℓ ∧ f b = s ∧
    steps f 0 b ∧ (∀ j, j < b → strip ℓ i (f j)) ∧ price f q b = r

omit [NeZero L] in
theorem cap (ℓ : Layout H) (i e : Axis) (q : Site L → ℕ) (s : Site L) :
    ∃ r, feasible ℓ i e q s r := ⟨_,.inl rfl⟩

def height (ℓ : Layout H) (i e : Axis) (q : Site L → ℕ) (s : Site L) : ℕ :=
  Nat.find (cap ℓ i e q s)

omit [NeZero L] in
theorem attain : feasible ℓ i e q s (height ℓ i e q s) := Nat.find_spec (cap ℓ i e q s)

omit [NeZero L] in
theorem height_le (hh : feasible ℓ i e q s r) : height ℓ i e q s ≤ r :=
  Nat.find_min' (cap ℓ i e q s) hh

omit [NeZero L] in
theorem height_cap : height ℓ i e q s ≤ stepSize ℓ/4 := height_le (.inl rfl)

omit [NeZero L] in
theorem height_bottom (hs : (s e).val = bottom ℓ) : height ℓ i e q s = 0 := by
  refine Nat.eq_zero_of_le_zero (height_le (.inr ⟨fun _ => s,0,hs,rfl,?_,?_,?_⟩))
  · exact fun _ _ h => by omega
  · exact fun _ h => by omega
  · simp [price]

omit [NeZero L] in
theorem height_step (hs : strip ℓ i s) (ht : separation s t ≤ 1) :
    height ℓ i e q t ≤ height ℓ i e q s + q s := by
  rcases attain (ℓ := ℓ) (i := i) (e := e) (q := q) (s := s) with h|⟨f,b,h₀,hb,hf,hg,hp⟩
  · rw [h]; exact height_cap.trans (Nat.le_add_right _ _)
  let w := fun j => if j ≤ b then f j else t
  have hw (j) (hj : j ≤ b) : w j = f j := ite_eq_left hj
  have hw' : w (b+1) = t := ite_eq_right (by omega)
  refine height_le (.inr ⟨w,b+1,by rw [hw _ (by omega),h₀],hw',?_,?_,?_⟩)
  · intro j hj hj'
    rcases eq_or_lt_of_le (show j ≤ b by omega) with rfl|hl
    · rw [hw' ,hw _ le_rfl,hb]; exact ht
    rw [hw _ hl.le,hw _ hl]
    exact hf _ hj hl
  · intro j hj
    rcases eq_or_lt_of_le (show j ≤ b by omega) with rfl|hl
    · rw [hw _ le_rfl,hb]; exact hs
    rw [hw _ hl.le]; exact hg _ hl
  have he : price w q b = price f q b :=
    sum_congr rfl fun j hj => congrArg q (hw _ (mem_range.mp hj).le)
  rw [price_step,he,hp,hw _ le_rfl,hb]

theorem height_top (h : Climb ℓ g c z L) (ho : ℓ.o = fun _ => 2)
    (he : screened ℓ i U P) (hs : (s e).val = bottom ℓ + stepSize ℓ) :
    height ℓ i e (tariff i U P) s = stepSize ℓ/4 := by
  refine le_antisymm height_cap ?_
  rcases attain (ℓ := ℓ) (i := i) (e := e) (q := tariff i U P) (s := s)
    with h'|⟨f,b,h₀,hb,hf,hg,hp⟩
  · exact h'.ge
  have hn : stepSize ℓ ≤ separation (f 0) (f b) := by
    rw [hb]
    apply le_trans _ (ring_le _ _ e)
    have := bottom_room h
    unfold ringSep Nat.dist
    omega
  rw [← hp]
  have hc := crossing_estimate h ho he (Nat.zero_le b) hf (fun j _ hj => hg j hj)
  have hr : (stepSize ℓ:ℝ) ≤ spanD f 0 b := Nat.cast_le.mpr hn
  have ht : (16384:ℝ)*extent H ℓ.b ℓ.n ≤ stepSize ℓ := by exact_mod_cast width_margin h
  have hx : price f (tariff i U P) 0 = 0 := by simp [price]
  rw [fare,hx,Nat.cast_zero,sub_zero] at hc
  have h₁ : (stepSize ℓ:ℝ) ≤ 4 * price f (tariff i U P) b := by
    linarith only [hc,hr,ht,show 0 ≤ (stepSize ℓ:ℝ) by positivity]
  have h₂ : stepSize ℓ ≤ 4 * price f (tariff i U P) b := by exact_mod_cast h₁
  omega

end Passage
end Mott.Wind
