module

public import Mott.Address

/-! # The fixed wiring cannot cross a surface with regular boundary edges -/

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


def Watched (Q : Site L → Prop) := ∀ x y, y ∈ (cubicGraph L).hood x →
  Q x → ¬ Q y → B.Regular x ∧ B.Regular y

theorem watch_step (ha : B.Aligned π) (hq : B.Watched Q)
    (hn : ¬ B.Regular (B.address a)) (t : Stamp n m) :
    Q (B.chart.dest (markPort π t a)) ↔ Q (B.chart.site (markPort π t a)) := by
  have h := B.follows_edge (markPort π t a)
  constructor
  · intro hy
    by_contra hx
    obtain ⟨h₂,h₁⟩ := hq _ _ ((cubicGraph L).flip h) hy hx
    exact hn (B.regular_motion ha h₁ h₂ (fun he => hx (he ▸ hy)))
  intro hx
  by_contra hy
  obtain ⟨h₁,h₂⟩ := hq _ _ h hx hy
  exact hn (B.regular_motion ha h₁ h₂ (fun he => hy (he.symm ▸ hx)))

theorem watch_port (ha : B.Aligned π) (hq : B.Watched Q)
    (hn : ¬ B.Regular (B.address a)) (t : Stamp n m) :
    Q (B.chart.site (markPort π t a)) ↔ Q (B.address a) := by
  refine tick_induction
    (A := fun u => Q (B.chart.site (markPort π u a)) ↔ Q (B.address a))
    (by rw [mark_zero]; rfl) ?_ t
  intro u hu ih
  have ht := (B.watch_step ha hq hn u).trans ih
  rwa [← ha.follows,mark_step,ite_eq_right hu,Perm.one_apply] at ht

theorem watch_seam (ha : B.Aligned π) (hq : B.Watched Q) (a : Fin p) :
    Q (B.address (turn π a)) ↔ Q (B.address a) := by
  by_cases hx : B.Regular (B.address a)
  · have he : turn π a = a := by
      exact (congrArg (turn π) (B.name_address hx)).trans
        ((B.fixed_name ha hx).trans (B.name_address hx).symm)
    rw [he]
  have ht := (B.watch_step ha hq hx (terminal n m)).trans (B.watch_port ha hq hx _)
  have hh : tick n m (terminal n m) = (0,0) := by simp [terminal]
  rw [← ha.follows,mark_step,ite_eq_left rfl,hh,mark_zero] at ht
  exact ht

theorem watch_input (ha : B.Aligned π) (hq : B.Watched Q) (hi : B.Input i s) :
    Q (B.address (past π s)) ↔ Q (B.chart.site s) := by
  by_cases hx : B.Regular (B.address (past π s))
  · rw [B.identify ha hx hi (B.name_address hx)]
  have h := B.watch_port ha hq hx s.1
  have he : markPort π s.1 (past π s) = s := by simp [markPort,past]
  rwa [he,iff_comm] at h

theorem watch_source (ha : B.Aligned π) (hq : B.Watched Q) (i : B.Mark) :
    Q (B.address (B.source π i)) ↔ Q (B.path i).x := by
  rw [source,B.watch_input ha hq (i := i) (.inl rfl),B.left_site]

theorem watch_sink (ha : B.Aligned π) (hq : B.Watched Q) (i : B.Mark) :
    Q (B.address (B.sink π i)) ↔ Q (B.path i).y := by
  rw [sink,B.watch_input ha hq (i := i) (.inr rfl),B.right_site]

end Book
end Mott
