module

public import Mott.Inspect

/-! # Counting both kinds of deleted particle on one cut -/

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


def dark (F : Atlas ι p N M H) (P : Finset (Port p N M)) (c : Toss ι)
    (i : Fin (M+1)) (x : Point) :=
  ¬Live (F.machine.run c) P (F.mark i x)

def quiet (F : Atlas ι p N M H) (P : Finset (Port p N M)) (c : Toss ι)
    (i : Fin (M+1)) (B K : ℕ) (X : Point) :=
  ∀ x, ((ball (8*B) x).filter fun y => F.dark P c i y ∧ parent H y = X).card ≤ K

def stays (F : Atlas ι p N M H) (Y : Survey (Port p N M)) (P : Finset (Port p N M))
    (c : Toss ι) (i : Fin (M+1)) (x : Point) :=
  Kept Y (F.machine.run c) P (F.mark i x)

def lost (F : Atlas ι p N M H) (Y : Survey (Port p N M)) (P : Finset (Port p N M))
    (c : Toss ι) (i : Fin (M+1)) (B : ℕ) (x : Point) :=
  (ball (8*B) x).filter fun y => ¬F.stays Y P c i y

theorem quiet_bound (hh : 8*B ≤ H) (hh' : 0 < H)
    (h : ∀ X, A X → F.quiet P c i B K X) (hx : Safe H (8*B) A x) :
    ((ball (8*B) x).filter (F.dark P c i)).card ≤ 27*K := by
  let V := (ball (8*B) x).filter (F.dark P c i)
  have ht (X) : (V.filter fun z => parent H z = X).card ≤ K := by
    by_cases ha : A X
    · simpa only [V,filter_filter] using h X ha x
    have he : (V.filter fun z => parent H z = X) = ∅ := by
      ext z; simp only [mem_filter,notMem_empty,iff_false]
      exact fun hz => ha (hz.2 ▸ hx z (mem_ball.mp (mem_filter.mp hz.1).1))
    simp [he]
  have hf : V.filter (fun z => Near 1 (parent H x) (parent H z)) = V :=
    filter_true_of_mem fun _ hz => close_box hh' (mem_ball.mp (mem_filter.mp hz).1) hh
  exact le_trans (congrArg card hf.symm).le (count_blocks (parent H) ht (parent H x))

theorem Inspects.deleted (h : F.Inspects B K Y) (hr : Y.limit*B+8*B ≤ H)
    (hs : ∀ X, A X → F.Sound B X) (hq : ∀ X, A X → F.quiet P c i B K X)
    (hx : Safe H (8*B) A x) :
    (F.lost Y P c i B x).card ≤ 54*K := by
  have hh : 0 < H := by have := h.range; omega
  have hv := h.locked hr x i c
  have hd := quiet_bound (by omega) hh hq hx
  rw [show 54*K = 27*K + 27*K by omega]
  refine le_trans (card_le_card ?_) (card_union_le _ _ |>.trans (Nat.add_le_add hd hv))
  intro y hy
  obtain ⟨hy,hk⟩ := mem_filter.mp hy
  by_cases hl : Live (F.machine.run c) P (F.mark i y)
  · refine mem_union_right _ (mem_filter.mpr ⟨hy,?_,by_contra fun hn => hk ⟨hl,hn⟩⟩)
    exact (hs _ (hx y (mem_ball.mp hy))).read_at ((mem_tiles hh).mpr rfl)
  exact mem_union_left _ (mem_filter.mpr ⟨hy,hl⟩)

theorem survivor (h : (F.lost Y P c i B x).card ≤ 54*K) (hk : 54*K ≤ B/16) :
    ∃ y, Near (B/16) x y ∧ F.stays Y P c i y := by
  let f : Fin (54*K+1) → Point := fun u j => x j + u.val
  have hf : Function.Injective f := fun u v he =>
    Fin.ext (Nat.add_left_cancel (congrFun he 0))
  have hn (u : Fin (54*K+1)) : Near (B/16) x (f u) := by
    intro j; unfold f; omega
  by_contra! he
  have hs : univ.image f ⊆ F.lost Y P c i B x := by
    intro y hy
    obtain ⟨u,_,rfl⟩ := mem_image.mp hy
    exact mem_filter.mpr ⟨mem_ball.mpr ((hn u).mono (by omega)),he _ (hn u)⟩
  have hl := (card_le_card hs).trans h
  rw [card_image_of_injective _ hf,card_univ,Fintype.card_fin] at hl
  omega

end Atlas
end Mott
