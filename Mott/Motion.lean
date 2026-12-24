module

public import Mott.Debit

/-! # Recording every meeting along one actual physical trajectory -/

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

variable {w : List (Ringing T)} {y : Toss (Fin (N+1))} {l : Fin (N+1)}


noncomputable def Chime.encounters : List (Ringing T) → Site T → ℕ
  | [], _ => 0
  | a::w, u => toll a.1 u + encounters w (ringAct a u)

theorem Chime.charge (w : List (Ringing T)) (u : Site T) :
    Travels (w.map Prod.fst) u (ride w u) (encounters w u) := by
  induction w generalizing u with
  | nil => exact .nil _
  | cons a w ih => exact .step a.2 (ih (ringAct a u))

theorem Chime.encounters_append (w s : List (Ringing T)) (u : Site T) :
    encounters (w++s) u = encounters w u + encounters s (ride w u) := by
  induction w generalizing u with
  | nil => simp [ride,encounters]
  | cons a w ih => simp only [List.cons_append,encounters,ih,ride,Perm.mul_apply,add_assoc]

theorem Chime.encounters_take (w : List (Ringing T)) (u : Site T) {n : ℕ}
    (hn : n < w.length) :
    encounters (w.take (n+1)) u = encounters (w.take n) u + toll w[n].1 (ride (w.take n) u) := by
  rw [List.take_succ_eq_append_getElem hn,encounters_append,encounters,encounters,add_zero]

def filmWord (x : Stamp N M → Chime T) (i : Fin (M+1)) (y : Toss (Fin (N+1))) :=
  realized (x ∘ scanRow i) y

theorem filmWord_at (hl : l.val < (filmWord x i y).length) :
    (filmWord x i y)[l.val] = (x (i,l),y l) :=
  List.getElem_ofFn (f := fun j => (x (i,j),y j)) hl

def person (f : Site T → Fin p) (i : Fin (M+1)) (w : List (Ringing T))
    (u : Site T) (l : Fin (N+1)) : Port p N M :=
  ((i,l),f (ride (w.take l.val) u))

@[simp] theorem person_zero (f : Site T → Fin p) (i : Fin (M+1)) (w : List (Ringing T))
    (u : Site T) : person (N := N) f i w u 0 = (cut _ i,f u) := by simp [person,cut,ride]

structure Motion (D : Switches ι (Port p N M)) (c : Toss ι) (f : Site T → Fin p)
    (i : Fin (M+1)) (w : List (Ringing T)) (u : Site T) : Prop where
  step : ∀ l : Fin N, D.run c (person f i w u l.castSucc) = person f i w u l.succ

omit [Fintype ι] in
theorem View.along (H : View D f x P) (h : P.Fits (scanRow i) c y)
    (hs : Slow (forwardList x i) k) (hu : Interior u (k+2)) :
    Motion D c f i (filmWord x i y) u := by
  constructor
  intro l
  have hl : l.castSucc.val < (filmWord x i y).length := by
    simp [filmWord,realized]
  have hw : Slow ((filmWord x i y).map Prod.fst) k := by
    rw [filmWord,realized_marks]; exact hs
  have he := H.rule _ _ (hu.shift (Nat.add_le_add_right (hw.prefix l.val u) 2)) c _
    (h l.castSucc)
  change D.run c ((i,l.castSucc),f (ride ((filmWord x i y).take l.val) u)) =
    (tick N M (i,l.castSucc),f (act (x (i,l.castSucc)) (y l.castSucc)
      (ride ((filmWord x i y).take l.val) u))) at he
  rw [tick_middle] at he
  rw [person,person,Fin.val_succ,← Fin.val_castSucc l,List.take_succ_eq_append_getElem hl,filmWord_at hl,ride_append]
  exact he

omit [Fintype ι] in
theorem Motion.start (h : Motion D c f i w u) (l : Fin (N+1)) :
    origin (D.run c) (person f i w u l) = (cut _ i,f u) := by
  change back (D.run c) (person f i w u l) l.val = _
  induction l using Fin.induction with
  | zero => simp
  | succ l ih =>
    rw [Fin.val_succ,Nat.add_comm,back_add]
    have he : back (D.run c) (person f i w u l.succ) 1 = person f i w u l.castSucc := by
      apply (D.run c).injective
      rw [h.step,show 1 = 0+1 from rfl,apply_back,back_zero]
    rw [he]; exact ih

omit [Fintype ι] in
theorem Motion.kept (h : Motion D c f i w u) (hc : Clocked D)
    (hY : Y.row = N) (hy : OnCuts Y.starts)
    (hk : Kept Y (D.run c) P₀ (cut _ i,f u)) (l : Fin (N+1)) :
    Kept Y (D.run c) P₀ (person f i w u l) := by
  induction l using Fin.induction with
  | zero => rwa [person_zero]
  | succ l ih =>
    refine ⟨?_,fun hh => ih.2 ?_⟩
    · obtain ⟨a,ha,he⟩ := ih.1
      exact ⟨a,ha,by rw [← h.step]; exact Perm.sameCycle_apply_right.mpr he⟩
    apply hc.locked_prev hY hy (v := person f i w u l.succ) l.succ_ne_zero _ (h.step l)
    rwa [h.step]

end Mott
