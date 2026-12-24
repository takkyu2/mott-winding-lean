module

public import Winding.BackRows

/-! # Every regular microscopic particle has a nearby name, including double occupation -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Back
set_option synthInstance.maxSize 512

open BoxGrid Chime Atlas

variable {L H R n m p d N M : ℕ} [NeZero L]
  {X Y x y : Point} {i : Axis} {s t δ : Site L} {ℓ : Layout H}

variable {τ : Type} {K : ℕ} [NeZero K] [NeZero p] [Fintype τ] [DecidableEq τ]
  {B : Book τ L K n m p d} {a b : Fin p} {j : B.Mark}
  {v w : Port p n m} {l l' : Stamp n m}

variable {α : Stamp N M ≃ τ} {h k : Stamp N M} {t₀ : Fin (N+1)}
open Signal Lines
variable {D D' : Signal B}
variable {T V k₀ a₀ q₀ r₀ : ℕ} {f : Site T → Fin p} {u q : Site T}
  {word word' : List (Ringing T)}
  {histo : Stamp N M → Chime T} {P : Picker B.Mark (Stamp N M)}
  {U : Finset (Port p n m)} {W : Port p n m → ℝ} {J : Finset B.Mark}
  {ρ : ℝ} {π : Reel p n m} {ω : Test B}
variable {F : Atlas B.Mark p N M H} {A : Point → Prop}

omit [NeZero L] [Fintype τ] [DecidableEq τ]

theorem double {v : Port p n m} (ha : B.Aligned π)
    (hi : (B.path j).inside v.1) (hs : B.chart.site v = (B.path j).y) :
    ∃ w, B.Input j w ∧ carry π w v.1 = v := by
  let l := carry π (B.left j) v.1
  let r := carry π (B.right j) v.1
  have hl : B.chart.site l = B.chart.site v := (B.between ha.follows
    (show B.Input j (B.left j) from Or.inl rfl) hi).trans hs.symm
  have hr : B.chart.site r = B.chart.site v := (B.between ha.follows
    (show B.Input j (B.right j) from Or.inr rfl) hi).trans hs.symm
  have hn : B.rank l ≠ B.rank r := fun h => B.input_ne j
    (carry_inj rfl (B.rank_unique (s := l) (v := r) rfl (hl.trans hr.symm) h))
  have hc : input (atTime B.z v.1) (B.chart.site v) ≤ 2 := by
    rw [hs,B.count_at (B.covers_of_serial j hi.1.le hi.2 (.inr rfl))]
    exact Trip.count_le _ _ _
  have hv := B.rank_capacity v
  have h₁ := B.rank_capacity l
  have h₂ := B.rank_capacity r
  rw [hl,show l.1 = v.1 from rfl] at h₁
  rw [hr,show r.1 = v.1 from rfl] at h₂
  by_cases he : B.rank l = B.rank v
  · exact ⟨_,.inl rfl,B.rank_unique rfl hl he⟩
  exact ⟨_,.inr rfl,B.rank_unique (s := r) rfl hr (by omega)⟩

theorem active_name (ha : B.Aligned π) (hv : B.chart.site v = s)
    (hr : ∀ t, separation s t ≤ 1 → B.Regular t) :
    ∃ t, separation s t ≤ 1 ∧ markPort π v.1 (B.name t) = v := by
  have hs := hr s (by simp)
  by_cases hf : B.Free v.1 s
  · refine ⟨s,by simp,B.single rfl (((B.stable ha hs _).1 hf).trans hv.symm) ?_⟩
    rw [(B.stable ha hs _).1 hf]
    exact B.free_count hs hf
  unfold Book.Free at hf
  push Not at hf
  obtain ⟨j,he,hi⟩ := hf
  have hy : s = (B.path j).y := by
    rcases he with hx|hy
    · have hc := B.rank_capacity v
      rw [hv,B.count_at (B.covers_of_serial j hi.1.le hi.2 (.inl hx)),Trip.count,
        ite_eq_left hi,ite_eq_left hx.symm] at hc
      omega
    exact hy
  obtain ⟨w,hw,hw'⟩ := double ha hi (hv.trans hy)
  obtain ⟨ht,hs'⟩ := B.input_iff.mp hw
  have hd : separation s (B.chart.site w) ≤ 1 := by
    rw [hy,← B.launch_dest j ht hs',sep_symm]
    simpa using (cubic_sep (B.chart.site w) (B.follows_edge w)).2
  have hh : markPort π (B.path j).a (B.name (B.chart.site w)) = w :=
    B.single ht.symm ((B.stable ha (hr _ hd) _).1 (B.free_start hs'))
      (by rw [(B.stable ha (hr _ hd) _).1 (B.free_start hs')]; exact B.launch_one j hs')
  refine ⟨B.chart.site w,hd,?_⟩
  have hk := congrArg (fun a => carry π a v.1) hh
  rw [carry_mark,hw'] at hk
  exact hk

theorem earlier (D : Signal B) (ho : Ordered B α) {j' : B.Mark}
    (hi : B.Input j (markPort D.π (B.path j).a a))
    (hi' : B.Input j' (markPort D.π (B.path j').a a))
    (ht : serial (B.path j').a < serial (B.path j).a) :
    serial (moment B α j') < serial (moment B α j) := by
  apply ho.later
  apply serial_lt
  rw [← gate_stamp]
  exact lt_of_le_of_ne (layer_le_of_serial ht.le) fun he =>
    D.only hi he.symm ht.ne' _ hi'

end Mott.Wind.Back
