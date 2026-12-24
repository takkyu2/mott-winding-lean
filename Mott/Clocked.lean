module

public import Mott.PriorPath
public import Mott.Freed

/-! # A clock for current and actual paths with pins only on the cuts -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

variable {ι τ γ : Type} {p : ℕ}

variable {N M R b a j k₀ : ℕ}

open Chime
variable {T : ℕ} [DecidableEq ι] {D : Switches ι (Port p N M)}
  {f : Site T → Fin p} {x : Stamp N M → Chime T} {P : Picker ι (Stamp N M)}
  {c : Toss ι} {t : Stamp N M} {u : Site T}

variable {W : ℕ} {i : Fin (M+1)}

open scoped Fin.NatCast
variable {P₀ : Finset (Port p N M)} {Y : Survey (Port p N M)} {z v : Port p N M}


structure Clocked (D : Switches ι (Port p N M)) : Prop extends D.Built where
  phase : ∀ y z, (D.run y z).1 = tick N M z.1

theorem Stage.clocked (A : Stage ι (Stamp N M) p) (σ : Wiring p) :
    Clocked (A.machine σ) := by
  refine ⟨A.built_machine σ,?_⟩
  intro y z; rw [as_dial]; rfl

def OnCuts (P : Finset (Port p N M)) := ∀ z ∈ P, z.1.2 = 0

theorem OnCuts.mono {A : Finset (Port p N M)} (h : OnCuts P₀) (ha : A ⊆ P₀) :
    OnCuts A := fun _ hz => h _ (ha hz)

namespace Clocked
variable (h : Clocked D)
include h

theorem back_time (c : Toss ι) (z : Port p N M) (l : ℕ) :
    (back (D.run c) z l).1 = rewind z.1 l := by
  induction l with
  | zero => simp
  | succ l ih =>
    apply (tick N M).injective
    rw [← h.phase c,apply_back,tick_rewind,ih]

theorem unique_time (hz : z.1 = v.1) {a b : ℕ}
    (ha : a < (M+1)*(N+1)) (hb : b < (M+1)*(N+1))
    (he : (back (D.run c) z a).1 = (back (D.run c) v b).1) : a = b := by
  rw [h.back_time,h.back_time,hz] at he
  exact rewind_injective _ ha hb he

theorem upstream [Fintype ι] (I : Current Y D P₀ c) (z : Port p N M) (l : ℕ) :
    (I.path z l).1 = rewind z.1 l := by
  induction l with
  | zero => simp
  | succ l ih =>
    obtain ⟨y,hy⟩ := (I.edge z l).1
    apply (tick N M).injective
    rw [← h.phase y,hy,tick_rewind,ih]

theorem stops_on_cut (hY : Y.row = N) (hy : OnCuts Y.starts)
    (hz : z ∈ Y.starts) :
    (back (D.run c) z (Y.length (D.run c) z)).1.2 = 0 := by
  rw [h.back_time,Survey.length,hY,show z.1 = (z.1.1,0) from Prod.ext rfl (hy z hz),rewind_cut]

theorem locked_prev (hY : Y.row = N) (hy : OnCuts Y.starts) (hv : v.1.2 ≠ 0)
    (hl : Y.locked (D.run c) (D.run c z)) (he : D.run c z = v) :
    Y.locked (D.run c) z := by
  subst v
  obtain ⟨w,hw,l,_,hb,hh⟩ := hl
  have hh' : l < Y.length (D.run c) w := by
    apply lt_of_le_of_ne hb
    intro h'; rw [h'] at hh
    exact hv (hh ▸ h.stops_on_cut (c := c) hY hy hw)
  exact ⟨w,hw,l+1,Nat.succ_pos _,hh',(D.run c).injective (by rw [apply_back,hh])⟩

end Clocked

def Kept {α : Type} (Y : Survey α) (g : Perm α) (P : Finset α) (z : α) :=
  Live g P z ∧ ¬Y.locked g z

end Mott
