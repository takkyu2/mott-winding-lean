module

public import Winding.LinePlan

/-! # Short comparisons through the retained reference trajectories -/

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

omit [NeZero L] [Fintype τ] [NeZero (3*H)] in
theorem omissions (hz : Near (4*ℓ.B) x z)
    {v : Site (3*H)} (hv : Interior v (9*ℓ.B+2)) (he : venue H (parent H x) v = z) :
    ∃ A : Finset (Site (3*H)), A.card+2 ≤ tolerance ℓ.K ∧
    ∀ u, separation v u ≤ 8*ℓ.B → (u ∈ A ↔ ¬D.active (0,0) (F.seats (parent H x) u)) := by
  let P := (ball (8*ℓ.B) z).filter (fun y => ¬member D F y)
  let A := univ.filter fun w => venue H (parent H x) w ∈ P
  have hc : A.card ≤ P.card :=
    card_le_card_of_injOn (venue H (parent H x)) (fun _ h' => (mem_filter.mp h').2)
      (venue_inj H (parent H x)).injOn
  refine ⟨A,?_,?_⟩
  · have hh := hc.trans (h₀.sparse _ hz)
    unfold tolerance
    omega
  intro u hu
  have hn : Near (8*ℓ.B) z (venue H (parent H x) u) := he ▸ in_box (hv.mono (by omega)) hu
  simp only [A,P,mem_filter,mem_univ,true_and,mem_ball,hn]
  rfl

theorem side (E : Meter B D.π U W δ (D.links α H ℓ.B s) ρ)
    (G : recorded D α H ℓ.B s U)
    (hz : Near (4*ℓ.B) x z) (hy : Near (4*ℓ.B) x y) (h : Near (ℓ.B/3) z y)
    (hm : member D F z) (hm' : member D F y) :
    |voltage D.π F W z - voltage D.π F W y| ≤ detourCost ℓ.B ℓ.a * ρ := by
  obtain ⟨p,hp,hz'⟩ := h₀.locate hz
  obtain ⟨q,hq,hy'⟩ := h₀.locate hy
  obtain ⟨A,ha,he⟩ := h₀.omissions hz hp hz'
  have h₁ : D.active (0,0) (F.seats (parent H x) p) := by
    simpa only [member,Atlas.seats,Function.comp_apply,hz'] using hm
  have h₂ : D.active (0,0) (F.seats (parent H x) q) := by
    simpa only [member,Atlas.seats,Function.comp_apply,hy'] using hm'
  have hs : separation p q ≤ ℓ.B := by
    refine (Near.separation_le (X := parent H x) (R := ℓ.B/3) ?_).trans (by omega)
    rwa [hz',hy']
  have ha' := E.detour G h₀.order h₀.view h₀.clock h₀.names (h₀.fit.sound.speed 0)
    h₀.fit.test hp hs h₁ h₂ ha he
  simpa only [member,Atlas.seats,Function.comp_apply,hz',hy',voltage] using ha'

def radius (V : ℕ) := 3*V+1
def stepCost (V a : ℕ) := ((radius V + radius V : ℕ) : ℝ)*detourCost V a

omit h₀ in
theorem stepCost_pos (V a : ℕ) : 0 ≤ stepCost V a :=
  mul_nonneg (Nat.cast_nonneg _) (detourCost_pos _ _)

theorem walk (E : Meter B D.π U W δ (D.links α H ℓ.B s) ρ)
    (G : recorded D α H ℓ.B s U)
    (hz : Near (radius ℓ.B) x z) (hy : Near (radius ℓ.B) x y)
    (hm : member D F z) (hm' : member D F y) :
    |voltage D.π F W z - voltage D.π F W y| ≤ stepCost ℓ.B ℓ.a * ρ := by
  rw [stepCost,mul_assoc]
  have hv := ℓ.speed
  apply over_occupied hv hz hy hm hm'
  · exact fun _ ht => h₀.find (ht.mono (by unfold radius; omega))
  exact fun _ _ ht hu => h₀.side E G (ht.mono (by unfold radius; omega))
    (hu.mono (by unfold radius; omega))

end Plan

end Mott.Wind.Lines
