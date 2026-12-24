module

public import Mott.Display

/-! # Partial injections select the real bits, with independent completion off the window -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

variable {ι τ γ : Type} {p : ℕ}

variable {N M T a : ℕ} [DecidableEq ι]


structure Picker (ι τ : Type) where
  get : τ → Option ι
  single : ∀ {s t i}, get s = some i → get t = some i → s = t

namespace Picker
variable (P : Picker ι τ)

def index : τ ↪ ι ⊕ τ where
  toFun t := match P.get t with
    | some i => .inl i
    | none => .inr t
  inj' := by
    intro s t
    cases hs : P.get s <;> cases ht : P.get t <;> simp [hs,ht]
    intro he
    exact P.single (hs.trans (congrArg _ he)) ht

def Reads (t : τ) (c : Toss ι) (b : Bool) :=
  ∀ i, P.get t = some i → c i = b

def Fits (e : γ → τ) (c : Toss ι) (y : Toss γ) := ∀ i, P.Reads (e i) c (y i)

def Extends (e : γ → τ) (good : Toss γ → Prop) (c : Toss ι) :=
  ∃ y, P.Fits e c y ∧ good y

def sees (i : ι) := ∃ t, P.get t = some i

omit [DecidableEq ι] in
theorem exists_bit (t : τ) (c : Toss ι) : ∃ b, P.Reads t c b := by
  cases h : P.get t with
  | none => exact ⟨false,fun i hi => by simp [h] at hi⟩
  | some i =>
    refine ⟨c i,fun j hj => ?_⟩
    rw [Option.some.inj (hj.symm.trans h)]

omit [DecidableEq ι] in
theorem extends_of {e : γ → τ} {good : Toss γ → Prop} {c z : Toss ι}
    (h : P.Extends e good c) (hz : ∀ i, P.sees i → z i = c i) : P.Extends e good z := by
  obtain ⟨y,h₁,h₂⟩ := h
  exact ⟨y,fun t i hi => (hz i ⟨_,hi⟩).trans (h₁ t _ hi),h₂⟩

omit [DecidableEq ι] in
theorem complete (e : γ ↪ τ) (z : Toss (ι ⊕ τ)) :
    P.Fits e (z ∘ Sum.inl) (z ∘ e.trans P.index) := by
  intro t i hi
  simp [Function.comp_def,index,hi]

theorem risk [Fintype ι] [DecidableEq τ] [Fintype τ] [DecidableEq γ] [Fintype γ]
    (e : γ ↪ τ) (good : Toss γ → Prop) :
    (fair ι).law.event (fun c => ¬P.Extends e good c) ≤
      (fair γ).law.event (fun y => ¬good y) := by
  rw [← bit_rows,← bit_rows,Weighted.event_flag,Weighted.event_flag,
    ← bit.inl_eval (κ := τ),← bit.pull (e.trans P.index)]
  refine Weighted.eval_mono _ fun z _ => flag_mono ?_
  exact fun hh hy => hh ⟨_,P.complete e z,hy⟩

end Picker

variable {D : Switches ι (Port p N M)}

def InputOf {α : Type} (D : Switches ι α) (i : ι) (z : α) := D.left i = z ∨ D.right i = z

structure View (D : Switches ι (Port p N M)) (f : Site T → Fin p)
    (x : Stamp N M → Chime T) (P : Picker ι (Stamp N M)) : Prop where
  inject : ∀ {u v}, Interior u 1 → Interior v 1 → f u = f v → u = v
  gate : ∀ t u, Interior u 2 → ∀ i, InputOf D i (t,f u) ↔
    Chime.meets (x t) u ∧ P.get t = some i
  hit : ∀ t u, Interior u 2 → Chime.meets (x t) u → ∃ i, P.get t = some i
  rule : ∀ t u, Interior u 2 → ∀ c b, P.Reads t c b →
    D.run c (t,f u) = (tick N M t,f (Chime.act (x t) b u))

end Mott
