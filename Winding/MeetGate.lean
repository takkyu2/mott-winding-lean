module

public import Winding.MeetCross

/-! # Coincidence of the physical switch under a change of setting -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Meeting
set_option synthInstance.maxSize 512

open Chime
variable {L n a k N M p : ℕ} {x y z : Site L} {e : Edge L}
  {u v w s t u' v' w' : List (Ringing L)} {r r' : Ringing L}
  {A : Finset (Site L)} {X : Fin k → Site L}

theorem cross.near (h : cross w w' x y) (hs : Slow (w.map Prod.fst) n)
    (ht : Slow (w'.map Prod.fst) n) : separation x y ≤ 2*n+1 := by
  obtain ⟨s,r,t,s',r',t',rfl,rfl,_,he,hx,hy⟩ := h
  rw [← he] at hy
  have hh := meeting_near hx hy
  have hv := slow_ride (slow_left hs (rfl : _ = s++r::t)) x
  have hv' := slow_ride (slow_left ht (rfl : _ = s'++r'::t')) y
  rw [sep_symm] at hv'
  have := sep_triangle x (ride s x) (ride s' y)
  have := sep_triangle x (ride s' y) y
  omega

variable {ι : Type} [DecidableEq ι] {D : Switches ι (Port p N M)}
  {f : Site L → Fin p} {X₀ : Stamp N M → Chime L} {P : Picker ι (Stamp N M)}
  {c c' : Toss ι} {b b' : Toss (Fin (N+1))} {i : Fin (M+1)}

theorem same (X₀ : Stamp N M → Chime L) (i : Fin (M+1)) (b b' : Toss (Fin (N+1))) :
    agrees (filmWord X₀ i b) (filmWord X₀ i b') := by
  rw [agrees,filmWord,filmWord,realized_marks,realized_marks]

theorem at_switch (h : Observed D c f i w n) (hu : Interior x (n+2))
    (he : w = u++r::t) (hm : meets r.1 (ride u x))
    {l : Fin (N+1)} (hl : l.val = u.length) :
    ∃ j, InputOf D j (person f i w x l) := by
  have hn : l.val < w.length := by rw [hl,he]; simp
  have h₁ : w.take l.val = u := by rw [he,hl]; simp
  have h₂ : w[l.val] = r := by simp [he,hl]
  apply (h.gate l hn x hu).mp
  rwa [h₁,h₂]

theorem cross.gate (h : cross w w' x y)
    (hv : View D f X₀ P) (hs : Observed D c f i w n) (ht : Observed D c' f i w' n)
    (hx : Interior x (n+2)) (hy : Interior y (n+2)) :
    ∃ l : Fin (N+1), ∃ j, InputOf D j (person f i w x l) ∧
      InputOf D j (person f i w' y l) := by
  obtain ⟨s,r,t,s',r',t',h₁,h₂,hl,_,ha,hb⟩ := h
  have hn : s.length < w.length := by rw [h₁]; simp
  let l : Fin (N+1) := ⟨s.length,hn.trans_eq hs.len⟩
  obtain ⟨j,hj⟩ := at_switch hs hx h₁ ha (l := l) rfl
  obtain ⟨j',hj'⟩ := at_switch ht hy h₂ hb (l := l) hl.length
  have hu := hx.shift (Nat.add_le_add_right (hs.pace.prefix l.val x) 2)
  have hu' := hy.shift (Nat.add_le_add_right (ht.pace.prefix l.val y) 2)
  have he := Option.some.inj (((hv.gate (i,l) _ hu _).mp hj).2.symm.trans
    ((hv.gate (i,l) _ hu' _).mp hj').2)
  exact ⟨l,j,hj,he.symm ▸ hj'⟩

end Mott.Wind.Meeting
