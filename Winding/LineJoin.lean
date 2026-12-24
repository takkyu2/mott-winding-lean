module

public import Winding.LineWalk

/-! # Local comparison for all time-zero points of the enlarged tour -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Lines
set_option synthInstance.maxSize 512

open BoxGrid Chime Atlas

variable {L H R n m p d N M : ℕ} [NeZero L]
  {X Y x y : Point} {i : Axis} {s t δ : Site L} {ℓ : Layout H}

variable {τ : Type} {K : ℕ} [NeZero K] [NeZero p] [Fintype τ] [DecidableEq τ]
  {B : Book τ L K n m p d} {a b : Fin p} {j : B.Mark}
  {v w : Port p n m} {l l' : Stamp n m}

variable {α : Stamp N M ≃ τ} {h k : Stamp N M} {t₀ : Fin (N+1)}
open Signal
variable {D D' : Signal B}
variable {T V k₀ a₀ : ℕ} {f : Site T → Fin p} {u q : Site T}
  {word word' : List (Ringing T)}
  {histo : Stamp N M → Chime T} {P : Picker B.Mark (Stamp N M)}
  {U : Finset (Port p n m)} {W : Port p n m → ℝ} {J : Finset B.Mark}
  {ρ : ℝ} {π : Reel p n m} {ω : Test B}
variable [NeZero (3*H)] {F : Atlas B.Mark p N M H} {y' z : Point} {A : Point → Prop}

namespace Plan
variable (h₀ : Plan D F α ℓ δ s x)
include h₀

theorem add (ha : 0 < ℓ.a)
    (E : Meter B D.π (D.repin ω).wire W δ (D.links α H ℓ.B s) ρ)
    (G : recorded D α H ℓ.B s (D.repin ω).wire)
    (hz : Near (ℓ.B/3) x z) (hm : member (D.repin ω) F z) :
    ∃ y, Near (radius ℓ.B) x y ∧ member D F y ∧
      |voltage D.π F W z - voltage D.π F W y| ≤ toll ℓ.B*ρ := by
  have hv := ℓ.speed
  have hg := ℓ.gap
  have hn := hz.mono (by omega : ℓ.B/3 ≤ 4*ℓ.B)
  obtain ⟨p,hp,hz'⟩ := h₀.locate hn
  obtain ⟨A,hA,he⟩ := h₀.omissions hn hp hz'
  have h₁ : (D.repin ω).active (0,0) (F.seats (parent H x) p) := by
    simpa only [member,Atlas.seats,Function.comp_apply,hz'] using hm
  obtain ⟨q,hq,h₂,h₃⟩ := E.attach (ω := ω) G h₀.order h₀.view h₀.clock h₀.names
    (h₀.fit.sound.speed 0) h₀.fit.test (by omega) ha (hp.mono (by omega)) h₁
    (A := A) (by omega) (fun u hu => (he u (by omega)).mpr)
  have hh : Near (2*ℓ.B+1) z (venue H (parent H x) q) := hz' ▸ in_box (hp.mono (by omega)) hq
  refine ⟨_,(hz.trans hh).mono (by unfold radius; omega),h₂,?_⟩
  simpa only [member,Atlas.seats,Function.comp_apply,hz',voltage] using h₃

end Plan

def lineCost (V a : ℕ) := 2*toll V + Plan.stepCost V a

theorem lineCost_pos (V a : ℕ) : 0 ≤ lineCost V a :=
  add_nonneg (mul_nonneg zero_le_two (toll_pos _)) (Plan.stepCost_pos _ _)

theorem Plan.compare (h₀ : Plan D F α ℓ δ s x) (ha : 0 < ℓ.a)
    (E : Meter B D.π (D.repin ω).wire W δ (D.links α H ℓ.B s) ρ)
    (G : recorded D α H ℓ.B s (D.repin ω).wire)
    (hy : Near (ℓ.B/3) x y) (hm : member (D.repin ω) F x) (hm' : member (D.repin ω) F y) :
    |voltage D.π F W x - voltage D.π F W y| ≤ lineCost ℓ.B ℓ.a*ρ := by
  obtain ⟨z,hz,hz',h₁⟩ := h₀.add ha E G (.refl _ _) hm
  obtain ⟨z',ht,ht',h₂⟩ := h₀.add ha E G hy hm'
  have h₃ := h₀.walk E G hz ht hz' ht'
  rw [abs_sub_comm] at h₂
  exact (abs_sub_le _ _ _).trans ((add_le_add h₁ ((abs_sub_le _ _ _).trans
    (add_le_add h₃ h₂))).trans_eq (by unfold lineCost; ring))

omit [NeZero L] [NeZero (3*H)] in
theorem Plan.new_seat (h₀ : Plan D F α ℓ δ s x) (G : recorded D α H ℓ.B s U) :
    ∃ y, Near (ℓ.B/16) x y ∧ markPort D.π (0,0) (F.name y) ∈ U := by
  obtain ⟨y,hy,hm⟩ := h₀.find (.refl _ _)
  obtain ⟨p,hp,he⟩ := h₀.locate (hy.mono (by omega))
  have hi := hp.mono (by omega : 2 ≤ 9*ℓ.B+2)
  have hr : D.reliable α H ℓ.B δ s (F.seats (parent H x) p) :=
    ⟨h₀.names p hi,D.rail_short h₀.view (h₀.fit.sound.speed 0) hi⟩
  rw [Atlas.seats,Function.comp_apply,he] at hr
  exact ⟨y,hy,G.start hr hm⟩

end Mott.Wind.Lines
