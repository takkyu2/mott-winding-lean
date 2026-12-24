module

public import Winding.BackArea

/-! # Access to the comparison landscape for every wire of the tour -/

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
variable {E : Point → Prop} {z : Point} {β : Type} {I : Finset β} {a₀ : β → Point} {w₀ : β → ℝ}

def patch (D : Signal B) (F : Atlas B.Mark p N M H) (ℓ : Layout H) (W : Port p n m → ℝ) :=
  patched H ℓ.B (member D F) (Lines.voltage D.π F W)
def chargeAt (ℓ : Layout H) (M : ℕ) :=
  Lines.priceAt (β := β) ℓ (span ℓ M : ℝ)

def watched (D : Signal B) (δ : Site L) (ℓ : Layout H) (A : Point → Prop)
    (W : Port p n m → ℝ) (I : Finset β) (a₀ : β → Point) (w₀ : β → ℝ) :=
  ∀ X, ℓ.useful A X →
    Drift D δ (Lines.origin H δ X) H W (Real.sqrt (Lines.fuel I a₀ w₀ 63 X))

theorem shift_energy (h : Near 1 X x) (I : Finset β) (a₀ : β → Point) (w₀ : β → ℝ) :
    Lines.fuel I a₀ w₀ 63 X ≤ Lines.fuel I a₀ w₀ 64 x := by
  refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  by_cases hh : Near 63 X (a₀ j)
  · rw [flag_one hh,flag_one (h.symm.trans hh)]
  rw [flag_zero hh]
  exact flag_nonneg _

namespace Area
variable (h₀ : Area D F α ℓ δ A)
include h₀

theorem route (hW : watched D δ ℓ A W I a₀ w₀)
    (hc : Shell.closeReady ℓ A (loc B H δ v)) (hv : v ∈ D.wire) :
    ∃ z, Near (1+span ℓ M) (coords (B.chart.site v-δ)) z ∧ member D F z ∧
      |W v - Lines.voltage D.π F W z| ≤ (span ℓ M:ℝ)*Real.sqrt (Lines.pile I a₀ w₀ H z) := by
  let x := coords (B.chart.site v-δ)
  let X := parent H x
  have hh : ℓ.useful A X := hc _ (.refl _ _)
  obtain ⟨u,hu,hn,he⟩ := h₀.seat (v := v) rfl hc
  have hm : D.active v.1 (F.seats X u) := by unfold Signal.active; rw [he]; exact hv
  obtain ⟨q,hq,hq',hd⟩ := (h₀.watch hh).back (hW _ hh) hu hm
  have hh' := hn.trans (in_box (X := X) (hu.mono (by omega : span ℓ M ≤ span ℓ M+3)) hq)
  refine ⟨venue H X q,hh',hq',?_⟩
  rw [abs_sub_comm,Lines.voltage,← show F.seats X q = F.name (venue H X q) from rfl]
  have hg : read D.π W v.1 (F.seats X u) = W v := congrArg W he
  rw [hg] at hd
  have hr := h₀.space
  unfold fits at hr
  exact hd.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (shift_energy (close_box ℓ.width hh' (by omega)) I a₀ w₀)) (Nat.cast_nonneg _))

variable [NeZero (3*H)]

theorem access (hp : provides D F α ℓ δ A E)
    (hW : watched D δ ℓ A W I a₀ w₀)
    (hm : localMeter D α ℓ δ W (Lines.pile I a₀ w₀ H))
    (hc : Shell.clean ℓ A E (loc B H δ v)) (hv : v ∈ D.wire) :
    Shell.accessPoint ℓ A E ℓ.h (patch D F ℓ W) (chargeAt ℓ M I a₀ w₀) (loc B H δ v) (W v) := by
  obtain ⟨z,hz,hz',hd⟩ := h₀.route hW hc.1 hv
  have hr := h₀.space
  unfold fits at hr
  exact grant (h₀.toDistrict.terrain hp hm (fun _ => Lines.fuel_pos _ _ _ _ _)) hc hz rfl (by omega) hz' hd

end Area

end Mott.Wind.Back
