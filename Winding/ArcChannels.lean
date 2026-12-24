module

public import Winding.ArcBlock
public import Mathlib.Algebra.Order.Chebyshev

/-! # The marked and unmarked parts of the square, summed over individual pins -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Pinned
set_option synthInstance.maxSize 512

open Probe
variable {α : Type} [Fintype α] {f : Perm α} {p x y : α} {P T B : Finset α}
variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : Switches ι α) (h : ι → ℝ)


def inward (f : Perm α) (P : Finset α) :=
  flag (solo f P) * (flag (covered f P) * ∑ p ∈ P, halfNorm D h (loop f p))

def channels (f : Perm α) (P : Finset α) :=
  flag (solo f P) * (flag (missed f P ∈ loops f) *
    ∑ p ∈ P, bridge D h (missed f P) (loop f p) ^ 2)

theorem channels_eq (hb : D.Built) (P : Finset α) :
    (fair ι).law.eval (fun a => channels D h (D.run a) P) =
    (fair ι).law.eval (fun a => inward D h (D.run a) P) := by
  simp only [channels,inward,mul_sum]
  rw [Weighted.eval_sum _ P (fun p a => flag (solo (D.run a) P) *
    (flag (missed (D.run a) P ∈ loops (D.run a)) *
    bridge D h (missed (D.run a) P) (loop (D.run a) p) ^ 2)),
    Weighted.eval_sum _ P (fun p a => flag (solo (D.run a) P) *
    (flag (covered (D.run a) P) * halfNorm D h (loop (D.run a) p)))]
  exact sum_congr rfl fun _ hp => (solo_balance D h hb hp).symm

theorem charge_sum (hs : solo f P) (hm : missed f P ∈ loops f) :
    ∑ p ∈ P, bridge D h (missed f P) (loop f p) = netCharge (signed D univ h) (missed f P) := by
  have hi : Set.InjOn (loop f) (P : Set α) :=
    fun p hp q hq he => hs p hp q hq (he.symm ▸ own f q)
  rw [← sum_image hi,← bridge_row D h f]
  refine sum_subset (fun _ hx => ?_) (fun C hc hn => ?_)
  · obtain ⟨_,_,rfl⟩ := mem_image.mp hx
    exact listed _ _
  obtain ⟨x,_,rfl⟩ := mem_image.mp hc
  have hx : x ∈ missed f P := by
    rw [mem_missed]
    rintro ⟨y,hy,he⟩
    exact hn (mem_image.mpr ⟨_,hy,loop_eq he⟩)
  rw [identify hm hx,bridge_self]

theorem hidden_channels (P : Finset α) (f : Perm α) :
    flag (solo f P) * hidden (signed D univ h) f P ≤ P.card * channels D h f P := by
  by_cases hs : solo f P
  · by_cases hm : missed f P ∈ loops f
    · rw [channels,hidden,flag_one hs,flag_one hm,one_mul,one_mul,ite_eq_left hm,one_mul]
      change netCharge _ _ ^ 2 ≤ _
      rw [← charge_sum D h hs hm]
      exact sq_sum_le_card_mul_sum_sq
    simp [hidden,hm,channels,flag]
  simp [channels,flag_zero hs]

end Mott.Wind.Pinned
