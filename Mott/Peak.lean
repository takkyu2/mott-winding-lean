module

public import Mott.Clocked

/-! # Taking earlier cuts along a high path after its backward search -/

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

variable [Fintype ι] {I : Current Y D P₀ c}


theorem View.fresh (H : View D f x P)
    (hs : ∀ i, Slow (forwardList x i) k) (hu : Interior u (W*k+3))
    (hw : W < M+1) (hz : z = (cut _ i,f u))
    (ha : ∀ v, separation u v ≤ W*k → ∀ t, (t,f v) ∈ Y.starts → t = cut _ i)
    (I : Current Y D P₀ c) : I.Fresh z (W*(N+1)) := by
  intro l hl hn hh
  obtain ⟨v,hv,he⟩ := H.locate hs hu (I.path z) hz (fun l => (I.edge z l).1) hn
  have ht := ha v he _ (hv ▸ hh)
  have hh' : l < (M+1)*(N+1) :=
    hn.trans_lt (Nat.mul_lt_mul_of_pos_right hw (by omega))
  exact hl.ne' (rewind_injective (cut N i) hh' (by positivity)
    (ht.trans (rewind_zero _).symm))

theorem Current.high_kept (I : Current Y D P₀ c) (hz : z ∈ Y.starts)
    (hi : 0 < I.inflow z) (hf : I.Fresh z n)
    (hg : ∀ w ∈ Y.starts, I.Fresh w (Y.length (D.run c) w))
    (hl : Y.length (D.run c) z < n) :
    Kept Y (D.run c) P₀ (I.path z n) ∧ I.inflow z ≤ I.outflow (I.path z n) := by
  have hh := I.high_out z (fun l he ht => hf l he ht.le) ((Nat.zero_le _).trans_lt hl)
  exact ⟨⟨I.occupied (hi.trans_le hh),I.free_after hz hf hg hl⟩,hh⟩

theorem Current.peak (I : Current Y D P₀ c) (hz : z ∈ Y.starts)
    (hi : 0 < I.inflow z) (hY : Y.row = N)
    (hf : I.Fresh z (W*(N+1)))
    (hg : ∀ w ∈ Y.starts, I.Fresh w (Y.length (D.run c) w))
    (H : View D f x P) (hs : ∀ i, Slow (forwardList x i) k)
    (hu : Interior u (m*k+3)) (ht : back (D.run c) z (Y.length (D.run c) z) = (cut N i,f u))
    (hn : 0 < n) (hm : n ≤ m) (hw : Y.limit+m ≤ W) :
    ∃ v, separation u v ≤ m*k ∧
      Kept Y (D.run c) P₀ (cut N (i-(n:Fin (M+1))),f v) ∧
      I.inflow z ≤ I.outflow (cut N (i-(n:Fin (M+1))),f v) := by
  let a := Y.length (D.run c) z
  have he : a + n*(N+1) ≤ W*(N+1) := by
    unfold a; rw [Survey.length,hY,← Nat.add_mul]
    exact Nat.mul_le_mul_right _ ((Nat.add_le_add (Y.bound _ _) hm).trans hw)
  obtain ⟨hk,hv⟩ := I.high_kept hz hi (n := a+n*(N+1))
    (fun _ h₁ h₂ => hf _ h₁ (h₂.trans he)) hg (Nat.lt_add_of_pos_right (by positivity))
  let q := fun l => I.path z (a+l)
  have hq : q 0 = (cut N i,f u) := (I.through_line hz le_rfl).trans ht
  obtain ⟨v,hl,hd⟩ := H.locate hs hu q hq
    (fun l => (I.edge z (a+l)).1) (Nat.mul_le_mul_right _ hm)
  change I.path z (a+n*(N+1)) = _ at hl
  rw [cut,rewind_cut] at hl
  rw [hl] at hk hv
  exact ⟨v,hd,hk,hv⟩

end Mott
