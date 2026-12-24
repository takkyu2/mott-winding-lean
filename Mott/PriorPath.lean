module

public import Mott.Uphill

/-! # Speed of all possible upstream paths, including changes of edge choice -/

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


theorem View.retrace (H : View D f x P)
    (hs : Slow (priorList x t n) k) (hu : Interior u (k+3))
    (q : ℕ → Port p N M)
    (hz : q 0 = (t,f u)) (hq : ∀ l < n, D.Leads (q (l+1)) (q l)) :
    ∃ v l, q n = (rewind t n,f v) ∧ Travels (priorList x t n) u v l := by
  induction n with
  | zero => exact ⟨u,0,by simpa,by simp [priorList]; exact .nil _⟩
  | succ n ih =>
    have hs' := hs.short (prior_prefix x t (Nat.le_succ _)).isInfix
    obtain ⟨v,l,hv,hl⟩ := ih hs' (fun _ h => hq _ (by omega))
    obtain ⟨y,hy⟩ := hq n (Nat.lt_succ_self _)
    obtain ⟨a,ha⟩ := P.exists_bit (rewind t (n+1)) y
    let z := x (rewind t (n+1))
    let w := act z a v
    have hn := hl.distance.trans (hs' _ _ _ hl)
    have hw : Interior w 2 := hu.shift (by
      have ht := sep_triangle u v w
      have hh : separation v w ≤ 1 := (moved _ _ _).trans (by unfold toll; split <;> omega)
      omega)
    refine ⟨w,l+(toll z v+0),?_,?_⟩
    · apply (D.run y).injective
      rw [hy,hv,H.rule _ _ hw y _ ha,tick_rewind]
      simp only [w,z,act_self]
    rw [prior_append]
    exact hl.join (show Travels (priorList x (rewind t n) 1) v w (toll z v+0) by
      simp only [priorList,List.ofFn_succ,List.ofFn_zero,Fin.val_zero,← rewind_add]
      exact .step a (.nil _))

theorem View.location (H : View D f x P)
    (hs : Slow (priorList x t n) k) (hu : Interior u (k+3))
    (q : ℕ → Port p N M)
    (hz : q 0 = (t,f u)) (hq : ∀ l < n, D.Leads (q (l+1)) (q l)) :
    ∃ v, q n = (rewind t n,f v) ∧ separation u v ≤ k := by
  obtain ⟨v,l,hv,hl⟩ := H.retrace hs hu q hz hq
  exact ⟨v,hv,hl.distance.trans (hs _ _ _ hl)⟩

theorem View.locate (H : View D f x P)
    (hs : ∀ i, Slow (forwardList x i) k) (hu : Interior u (W*k+3))
    (q : ℕ → Port p N M)
    (hz : q 0 = (cut _ i,f u)) (hq : ∀ l, D.Leads (q (l+1)) (q l))
    (hn : n ≤ W*(N+1)) :
    ∃ v, q n = (rewind (cut _ i) n,f v) ∧ separation u v ≤ W*k :=
  H.location (prior_slow hs i hn) hu q hz (fun l _ => hq l)

end Mott
