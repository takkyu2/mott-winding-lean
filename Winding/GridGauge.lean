module

public import Winding.GridLive

/-! # Removing the local gauge on a restricted physical circuit -/

@[expose] public section
noncomputable section
open Finset Equiv Filter
namespace Mott.Wind.Grid
set_option synthInstance.maxSize 2048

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
open Probe
variable {J₀ : Finset B.Mark} {j₀ : ↥J} {f₀ : ↥J → ℝ} {x₀ y₀ : Port p n m}

def seamLoad (D : Signal B) := filmD B.slots (seam D.axis) B.z
def gaugeAt (D : Signal B) (δ : Site L) (v : Port p n m) :=
  -gauge D.axis δ (B.chart.site v)
def readAt (D : Signal B) (J : Finset B.Mark) :=
  entering (live D J) D.wire D.focus D.charge
def adjusted (D : Signal B) (J : Finset B.Mark) (δ : Site L) (v : Port p n m) :=
  readAt D J v - gauge D.axis δ (B.chart.dest v)
def currentAt (D : Signal B) (J : Finset B.Mark) :=
  rooted (live D J) (seamLoad D) D.focus D.wire

omit [NeZero L] [Fintype τ] in
theorem physical (D : Signal B) (J : Finset B.Mark) (c : Toss J) (v : Port p n m) :
    B.chart.site ((live D J).run c v) = B.chart.dest v :=
  (D.repin (Freeze.pad J D.c c, D.root)).moves v

omit [Fintype τ] in
theorem adjusted_at (D : Signal B) (J : Finset B.Mark) (hn : D.focus ≠ v)
    (hs : cushioned 1 δ (B.chart.site v)) :
    adjusted D J δ v = Mobile.lifted (live D J) (seamLoad D) D.wire D.focus (gaugeAt D δ) v := by
  have he : D.charge v = gauge D.axis δ (B.chart.dest v) - gauge D.axis δ (B.chart.site v) := by
    rw [Signal.charge,centered,ite_eq_right hn,sub_zero,filmD_site,seam_at B.large hs (B.follows_edge v)]
  change field _ _ _ D.charge v + D.charge v - _ = field (live D J) D.wire D.focus D.charge v + _
  rw [he,gaugeAt]; ring

omit [Fintype τ] in
theorem gauge_rule (D : Signal B) (J : Finset B.Mark) (δ : Site L) :
    Rule D J δ (adjusted D J δ) (currentAt D J) where
  edge v hv c hw hn hs := by
    rw [adjusted_at D J hn (by rw [physical]; exact hs),currentAt,rooted]
    have he := edge_current _ (built D J) (realizes D J) D.neutral hv hw
    unfold Signal.charge at he
    rw [seamLoad,he]
    change |(readAt D J v - _) - (field (live D J) D.wire D.focus D.charge _ + gaugeAt D δ _)| ≤
      |readAt D J v - field (live D J) D.wire D.focus D.charge _|
    rw [gaugeAt,physical]
    apply le_of_eq
    congr 1
    ring
  sides j _ := by
    have he : B.chart.dest ((live D J).left j) = B.chart.dest ((live D J).right j) :=
      B.contacts.meeting j.val
    rw [adjusted,adjusted,he,sub_sub_sub_cancel_right,currentAt,rooted,Probe.gap,abs_div,
      abs_of_pos (show (0:ℝ)<2 by norm_num)]
    change |readAt D J _ - readAt D J _| ≤ 2*(|readAt D J _ - readAt D J _|/2)
    linarith

end Mott.Wind.Grid
