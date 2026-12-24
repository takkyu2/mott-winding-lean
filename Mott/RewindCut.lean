module

public import Mott.SoloFeed

/-! # Moving a high point within a row back to its cut -/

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

namespace Atlas
variable {F : Atlas ι p N M H} {A : Point → Prop}

variable {ℓ : Layout H} {G : ℕ → Point → Prop} {U : Finset Point}

variable {C : ℕ}

variable {ε q δ : ℝ}

variable {V : Finset Point}

variable {z₀ : Port p N M}


theorem before_row (i : Fin (M+1)) (l : Fin (N+1)) :
    rewind (cut N (finRotate _ i)) (l.rev.val+1) = (i,l) := by
  rw [cut,rewind_rev,Fin.rev_rev]

theorem prefix_rewind (i : Fin (M+1)) (l : Fin (N+1)) :
    rewind (i,l) l.val = cut N i := by
  exact (congrArg (fun t => rewind t l.val) (before_row i l).symm).trans
    (by rw [← rewind_add,
      show l.rev.val+1+l.val = N+1 by rw [Fin.val_rev]; omega,cut,rewind_edge]; rfl)

theorem before_cut (i : Fin (M+1)) {l : Fin (N+1)} (hn : n < l.val) :
    (rewind (i,l) n).2 ≠ 0 := by
  let j : Fin (N+1) := ⟨l.rev.val+n,by rw [Fin.val_rev]; omega⟩
  have he : rewind (i,l) n = (i,j.rev) := by
    rw [← before_row i l,← rewind_add,← rewind_rev]
    dsimp only [j]; congr 1; omega
  rw [he]
  intro hz
  have hv := congrArg Fin.val hz
  simp only [Fin.val_rev,j,Fin.val_zero] at hv; omega

theorem short_before {t : Stamp N M → Chime L}
    (h : Slow (forwardList t i) B) (l : Fin (N+1)) :
    Slow (priorList t (i,l) l.val) B := by
  have ht := h.reverse
  rw [← prior_row,← show l.rev.val+1+l.val = N+1 by rw [Fin.val_rev]; omega,
    prior_append,before_row] at ht
  exact ht.short (List.suffix_append _ _).isInfix

variable [Fintype ι] (I : Current Y F.machine P c)

theorem current_before (hp : OnCuts P) (hy : OnCuts Y.starts) (z : Port p N M) :
    I.outflow z ≤ I.outflow (I.path z z.1.2.val) := by
  by_cases ht : z.1.2 = 0
  · simp [ht]
  have hz : z ∉ P := fun h => ht (hp z h)
  rw [← I.relay hz]
  apply I.high_out
  · intro n _ hn hw
    have hv := hy _ hw
    rw [F.clock.upstream] at hv
    exact before_cut z.1.1 hn hv
  exact Nat.pos_of_ne_zero fun h => ht (Fin.ext h)

theorem high_before (hp : OnCuts P) (hy : OnCuts Y.starts)
    (hs : F.Sound B X) (hh : B+3 ≤ H)
    (hx : x ∈ tiles H X) (hz : z.2 = F.name x) :
    ∃ y, Near B x y ∧ I.outflow z ≤ I.outflow (F.mark z.1.1 y) := by
  obtain ⟨u,hu,he⟩ := venue_at hx hs.pad
  have ha : I.path z 0 = (z.1,F.seats X u) := by
    rw [Current.path_zero,seats,Function.comp_apply,he]; exact Prod.ext rfl hz
  obtain ⟨v,hv,hd⟩ := hs.view.location (short_before (hs.speed z.1.1) z.1.2)
    (hu.mono hh) (I.path z) ha (fun l _ => (I.edge z l).1)
  have hh' := current_before I hp hy z
  rw [hv,prefix_rewind] at hh'
  exact ⟨venue H X v,by rw [← he]; exact Interior_near hu hd (by omega),hh'⟩

end Atlas
end Mott
