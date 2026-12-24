module

public import Mott.Venue

/-! # Local frames of a single finite clocked switch circuit -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

open BoxGrid Chime
open scoped Fin.NatCast
variable {ι : Type} [DecidableEq ι] {p N M H B R W a d b K S : ℕ}
  {x y X Z : Point} {z v : Port p N M} {i : Fin (M+1)}
  {T E₀ P : Finset (Port p N M)} {c : Toss ι} {Y : Survey (Port p N M)}


structure Atlas (ι : Type) [DecidableEq ι] (p N M H : ℕ) where
  machine : Switches ι (Port p N M)
  clock : Clocked machine
  name : Point → Fin p
  home : Fin p → Point
  time : Point → Stamp N M → Chime (3*H)
  pick : Point → Picker ι (Stamp N M)

namespace Atlas
variable {F : Atlas ι p N M H} {A : Point → Prop}


def mark (F : Atlas ι p N M H) (i : Fin (M+1)) (x : Point) : Port p N M :=
  (cut N i,F.name x)

def loc (F : Atlas ι p N M H) (z : Port p N M) : Point := F.home z.2

def box (F : Atlas ι p N M H) (z : Port p N M) := parent H (F.loc z)

def Listed (F : Atlas ι p N M H) (z : Port p N M) := z = F.mark z.1.1 (F.loc z)

def seats (F : Atlas ι p N M H) (X : Point) := F.name ∘ venue H X

structure Sound (F : Atlas ι p N M H) (B : ℕ) (X : Point) : Prop where
  pad : Padded H X
  speed : ∀ i, Slow (forwardList (F.time X) i) B
  view : View F.machine (F.seats X) (F.time X) (F.pick X)
  read : ∀ u, Interior u 1 → F.home (F.seats X u) = venue H X u

theorem Listed.cut (h : F.Listed z) : z.1.2 = 0 :=
  congrArg (fun v : Port p N M => v.1.2) h

theorem Listed.eq (h : F.Listed z) : z.2 = F.name (F.loc z) := congrArg Prod.snd h

theorem Listed.ext (hz : F.Listed z) (hv : F.Listed v)
    (ht : z.1.1 = v.1.1) (he : F.loc z = F.loc v) : z = v :=
  hz.trans ((congrArg₂ F.mark ht he).trans hv.symm)

namespace Sound
variable (h : F.Sound B X)
include h

theorem read_at (hx : x ∈ tiles H X) : F.home (F.name x) = x := by
  obtain ⟨u,hu,rfl⟩ := venue_at hx h.pad
  exact h.read u (hu.mono (side_positive_of_mem hx))
where
  side_positive_of_mem {x : Point} (hx : x ∈ tiles H X) : 1 ≤ H := by
    have := cube_mem.mp hx 0; omega

theorem label (hx : x ∈ tiles H X) (i : Fin (M+1)) :
    F.loc (F.mark i x) = x ∧ F.Listed (F.mark i x) ∧ F.box (F.mark i x) = X := by
  have hl : F.loc (F.mark i x) = x := h.read_at hx
  exact ⟨hl,by rw [Listed,hl]; rfl,by rw [box,hl]; exact (deep_zero.mpr hx).owner⟩

theorem center (hz : F.Listed z) (hb : F.box z = X) (hh : 0 < H) :
    ∃ u, Interior u H ∧ venue H X u = F.loc z ∧ z = (cut N z.1.1,F.seats X u) := by
  obtain ⟨u,hu,he⟩ := venue_at ((mem_tiles hh).mpr hb) h.pad
  exact ⟨u,hu,he,by rw [seats,Function.comp_apply,he]; exact hz⟩

end Sound
end Atlas
end Mott
