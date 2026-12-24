module

public import Mott.Stop

/-! # Simultaneously inspecting one backward line from each arrival pin -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

variable {ι τ γ : Type} {p : ℕ}

variable {N M R b a j k₀ : ℕ}

variable {α : Type} {g f : Perm α} {z u : α} {C S : ℕ}

variable [DecidableEq ι] {D : Switches ι α} {c y : Toss ι}


theorem Switches.Built.determined (h : D.Built) {w : α}
    (he : ∀ i, InputOf D i w → y i = c i) : D.run y w = D.run c w := by
  by_cases hl : ∃ i, D.left i = w
  · obtain ⟨i,rfl⟩ := hl; obtain ⟨a,b,hh⟩ := h.pair i
    rw [hh.left,hh.left,he i (.inl rfl)]
  by_cases hr : ∃ i, D.right i = w
  · obtain ⟨i,rfl⟩ := hr; obtain ⟨a,b,hh⟩ := h.pair i
    rw [hh.right,hh.right,he i (.inr rfl)]
  exact h.other w (fun i hi => hl ⟨i,hi.symm⟩) (fun i hi => hr ⟨i,hi.symm⟩) y c

structure Survey (α : Type) where
  starts : Finset α
  row : ℕ
  limit : ℕ
  want : α → α → Prop

namespace Survey
variable (R : Survey α)

def stops (g : Perm α) (z : α) := stopAt g R.row R.limit (R.want z) z
def length (g : Perm α) (z : α) := R.stops g z * (R.row+1)
def locked (g : Perm α) (u : α) := ∃ z ∈ R.starts, asks g z (R.length g z) u

theorem bound (g : Perm α) (z : α) : R.stops g z ≤ R.limit := stop_limit

theorem locks {a : ℕ} (hz : z ∈ R.starts) (ha : 0 < a) (hb : a ≤ R.length g z) :
    R.locked g (back g z a) := ⟨z,hz,a,ha,hb,rfl⟩

variable [Fintype ι]

def asked (D : Switches ι α) (c : Toss ι) :=
  univ.filter fun i => R.locked (D.run c) (D.left i) ∨ R.locked (D.run c) (D.right i)

theorem pinned (hb : D.Built) (he : ∀ i ∈ R.asked D c, y i = c i)
    (hu : R.locked (D.run c) u) : D.run y u = D.run c u := by
  refine hb.determined fun i hi => he i (mem_filter.mpr ⟨mem_univ _,?_⟩)
  rcases hi with rfl|rfl
  · exact .inl hu
  exact .inr hu

theorem stable (hb : D.Built) (c y : Toss ι) (he : ∀ i ∈ R.asked D c, y i = c i) :
    R.asked D y = R.asked D c := by
  have hh : R.locked (D.run y) = R.locked (D.run c) := by
    funext u; apply propext
    refine exists_congr fun z => and_congr_right fun hz => ?_
    exact same_fixed (g := D.run c) (f := D.run y) (C := R.limit)
      (N := R.row) (A := R.want z) (z := z) (u := u)
      (fun v hv => R.pinned hb he ⟨z,hz,hv⟩)
  rw [asked,asked,hh]

theorem exposure (hb : D.Built) (P : Finset α) (c : Toss ι) :
    D.Snapshot (D.expose P (R.asked D)) P c (D.seen P (R.asked D) c) :=
  D.snapshot _ _ (R.stable hb) _

theorem reading (hb : D.Built) {P : Finset α}
    (he : D.expose P (R.asked D) y = D.expose P (R.asked D) c)
    (hu : R.locked (D.run c) u) : D.run y u = D.run c u :=
  R.pinned hb (fun i hi => (((R.exposure hb P c).exact y).mp he).2 i (mem_union_left _ hi)) hu

theorem unbound {P : Finset α} {i : ι}
    (hh : ∀ v, InputOf D i v → Live (D.run c) P v ∧ ¬R.locked (D.run c) v) :
    i ∉ D.seen P (R.asked D) c := by
  have hl := hh _ (.inl rfl)
  have hr := hh _ (.inr rfl)
  simp [Switches.seen,asked,hl.1,hl.2,hr.1,hr.2]

end Survey
end Mott
