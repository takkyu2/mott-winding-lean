module

public import Mott.NoHit
public import Mott.ReverseSpeed

/-! # Following a fixed physical trajectory backwards -/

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


def back (g : Perm E) (z : E) (n : ℕ) := (g.symm ^ n : Perm E) z

@[simp] theorem back_zero (g : Perm E) (z : E) : back g z 0 = z := by simp [back]

theorem back_add (g : Perm E) (z : E) (m n : ℕ) : back g z (m+n) = back g (back g z m) n := by
  rw [back,back,back,Nat.add_comm,pow_add,Perm.mul_apply]

@[simp] theorem apply_back (g : Perm E) (z : E) (n : ℕ) : g (back g z (n+1)) = back g z n := by
  rw [back_add]; simp [back]

theorem Chime.Slow.take {w : List (Chime T)} (h : Slow w k) (l : ℕ) :
    Slow (w.take l) k := h.short (List.take_prefix _ _).isInfix

theorem Chime.Slow.prefix {w : List (Ringing T)} (h : Slow (w.map Prod.fst) k)
    (l : ℕ) (u : Site T) : separation u (ride (w.take l) u) ≤ k := by
  exact slow_ride (by rw [List.map_take]; exact h.take l) u

def backwards (x : Stamp N M → Chime T) (t : Stamp N M) (n : ℕ) :=
  fun j : Fin n => x (rewind t (j.val+1))

theorem View.back_at (H : View D f x P) {y : Toss (Fin n)}
    (hr : ∀ j : Fin n, P.Reads (rewind t (j.val+1)) c (y j))
    (hs : Slow (priorList x t n) k) (hu : Interior u (k+2))
    {l : ℕ} (hl : l ≤ n) :
    back (D.run c) (t,f u) l = (rewind t l,
      f (ride ((realized (backwards x t n) y).take l) u)) := by
  let w := realized (backwards x t n) y
  have hw : Slow (w.map Prod.fst) k := by rw [realized_marks]; exact hs
  change _ = (rewind t l,f (ride (w.take l) u))
  induction l with
  | zero => simp [ride]
  | succ l ih =>
    have hlen : l < w.length := by simpa [w,realized] using hl
    have hy : Interior (ride (w.take (l+1)) u) 2 :=
      hu.shift (Nat.add_le_add_right (hw.prefix _ _) _)
    have hstep := H.rule (rewind t (l+1)) _ hy c _ (hr ⟨l,hl⟩)
    have he : w[l] = (x (rewind t (l+1)),y ⟨l,hl⟩) := by
      exact List.getElem_ofFn (f := fun j => (backwards x t n j,y j)) hlen
    rw [List.take_succ_eq_append_getElem hlen,he,ride_append,Perm.mul_apply] at hstep ⊢
    apply (D.run c).injective
    rw [apply_back,ih (by omega),hstep,tick_rewind]
    simp [ride,ringAct,act_self]

def Arrives (g : Perm (Port p N M)) (z : Port p N M) (A : Fin p → Prop) (C : ℕ) :=
  ∃ l ≤ C, A (back g z (l*(N+1))).2

variable [Fintype ι]

theorem View.first_pass (H : View D f x P) (A : Fin p → Prop)
    (ht : n ≤ (M+1)*(N+1)) {C : ℕ} (hc : n ≤ C*(N+1))
    (hs : Slow (priorList x t n) k) (hu : Interior u (k+2))
    {W : Site T → Prop} (hw : ∀ v, W v → A (f v)) :
    (fair ι).law.event (fun c => ¬Arrives (D.run c) (t,f u) A C) ≤
      (fair _).law.event (fun y => NoHit N W (realized (backwards x t n) y) u) := by
  let good := fun y => ¬NoHit N W (realized (backwards x t n) y) u
  refine (Weighted.event_mono _ ?_).trans ((P.risk (previous t ht) good).trans ?_)
  · intro c _ hn he
    obtain ⟨y,hy,hg⟩ := he
    apply hg
    intro l hl he
    have hl' : l ≤ n := by simpa [realized] using hl
    obtain ⟨m,rfl⟩ := he
    rw [Nat.mul_comm] at hl' ⊢
    intro h
    refine hn ⟨m,Nat.le_of_mul_le_mul_right (hl'.trans hc) (Nat.succ_pos _),?_⟩
    rw [H.back_at (y := y) hy hs hu hl']
    exact hw _ h
  exact Weighted.event_mono _ fun _ _ h => Classical.byContradiction h

theorem View.enters [NeZero T] (H : View D f x P) (A : Fin p → Prop)
    {θ : ℝ} {C d d' : ℕ} {i : Fin (M+1)} (U : Plan N M R b k₀ j)
    (hs : Screen R b k₀ j k a θ x)
    (hc : horizon k₀ j*b ≤ C*(N+1))
    (hu : Interior u (C * (256*R)+2)) (o : Sign)
    (hw : ∀ v, Inward u o d d' v → A (f v))
    (hk : 0 < k₀) (hd : 2*d ≤ k₀) (hd' : 2^25*budget k₀ j ≤ d')
    (hl : d' < T) (ht : N+1 ∣ k₀*b) :
    (fair ι).law.event (fun c => ¬Arrives (D.run c) (cut N i,f u) A C) ≤ (63/64:ℝ)^j := by
  refine (H.first_pass A U.fits hc (prior_slow hs.pace i hc) hu hw).trans ?_
  exact (noHit_realized _ _ _ ht).trans ((hs.compass i).enter hk hd hd' hl u o)

end Mott
