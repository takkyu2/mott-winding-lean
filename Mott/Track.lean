module

public import Mott.Motion

/-! # Bounding changes of the conditional current along a given real trajectory -/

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

variable {B : ℕ} {d : ℝ} {q : Site T}


structure Observed (D : Switches ι (Port p N M)) (c : Toss ι)
    (f : Site T → Fin p) (i : Fin (M+1)) (w : List (Ringing T)) (B : ℕ) : Prop where
  clocked : Clocked D
  pace : Slow (w.map Prod.fst) B
  len : w.length = N+1
  move : ∀ u, Interior u (B+2) → Motion D c f i w u
  gate : ∀ (l : Fin (N+1)) (h : l.val < w.length) u, Interior u (B+2) →
    (meets w[l.val].1 (ride (w.take l.val) u) ↔ ∃ r, InputOf D r (person f i w u l))
  one : ∀ (l : Fin (N+1)) u q, Interior u (B+2) → Interior q (B+2) →
    ∀ a b, InputOf D a (person f i w u l) → InputOf D b (person f i w q l) → a = b

omit [Fintype ι] in
theorem View.observe (H : View D f x P) (hc : Clocked D) (h : P.Fits (scanRow i) c y)
    (hs : Slow (forwardList x i) B) :
    Observed D c f i (filmWord x i y) B := by
  let w := filmWord x i y
  have hw : Slow (w.map Prod.fst) B := by unfold w; rw [filmWord,realized_marks]; exact hs
  have he (l : Fin (N+1)) (u : Site T) (hu : Interior u (B+2)) :
      Interior (ride (w.take l.val) u) 2 := hu.shift (Nat.add_le_add_right (hw.prefix l.val u) 2)
  refine ⟨hc,hw,by simp [filmWord,realized],fun _ hu => H.along h hs hu,?_,?_⟩
  · intro l hl u hu
    rw [filmWord_at hl]
    constructor
    · intro hm
      obtain ⟨r,hr⟩ := H.hit (i,l) _ (he l u hu) hm
      exact ⟨r,(H.gate _ _ (he l u hu) _).mpr ⟨hm,hr⟩⟩
    rintro ⟨r,hr⟩; exact ((H.gate (i,l) _ (he l u hu) _).mp hr).1
  intro l u q hu hq a b ha hb
  exact Option.some.inj (((H.gate (i,l) _ (he l u hu) _).mp ha).2.symm.trans
    ((H.gate (i,l) _ (he l q hq) _).mp hb).2)

theorem Current.delta (I : Current Y D P₀ c)
    (hd : 0 ≤ d) (ht : 2*I.debit (origin (D.run c) z) ≤ d^2) :
    |I.outflow z - I.inflow (D.run c z)| ≤ d := by
  by_cases h : ∃ r, InputOf D r z
  · obtain ⟨r,hr⟩ := h
    rw [← Real.sqrt_sq_eq_abs,← Real.sqrt_sq hd]
    exact Real.sqrt_le_sqrt ((I.change r z hr).trans
      ((mul_le_mul_of_nonneg_left (I.debit_ge hr) zero_le_two).trans ht))
  rw [I.idle _ (not_exists.mp h),sub_self,abs_zero]; exact hd

namespace Observed
variable (H : Observed D c f i w B)
include H

theorem shift (I : Current Y D P₀ c) (hp : OnCuts P₀) (hu : Interior u (B+2))
    (hd : 0 ≤ d) (ht : 2*I.debit (cut _ i,f u) ≤ d^2) (l : Fin (N+1)) :
    |I.outflow (cut _ i,f u) - I.outflow (person f i w u l)| ≤
      (encounters (w.take l.val) u : ℝ)*d := by
  induction l using Fin.induction with
  | zero => simp [encounters]
  | succ l ih =>
    have hn : l.castSucc.val < w.length := by rw [H.len]; exact l.castSucc.isLt
    have hh := H.move u hu
    have h₀ : person f i w u l.succ ∉ P₀ := fun h => l.succ_ne_zero (hp _ h)
    have h₁ : l.succ.val = l.castSucc.val+1 := rfl
    rw [h₁,encounters_take _ _ hn,Nat.cast_add,add_mul]
    refine (abs_sub_le _ (I.outflow (person f i w u l.castSucc)) _).trans (add_le_add ih ?_)
    rw [← I.relay h₀,← hh.step,toll]
    split
    · rw [Nat.cast_one,one_mul]; exact I.delta hd (by rw [hh.start]; exact ht)
    next hm =>
      rw [I.idle _ (not_exists.mp (mt (H.gate _ hn _ hu).mpr hm))]
      simp

theorem drift (I : Current Y D P₀ c) (hp : OnCuts P₀) (hu : Interior u (B+2))
    (hd : 0 ≤ d) (ht : 2*I.debit (cut _ i,f u) ≤ d^2) (l : Fin (N+1)) :
    |I.outflow (cut _ i,f u) - I.outflow (person f i w u l)| ≤ B*d :=
  (H.shift I hp hu hd ht l).trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr ((H.pace.take l.val) _ _ _ (by rw [← List.map_take]; exact charge _ _))) hd)

omit [Fintype ι] in
theorem find_contact (hu : Interior u (B+2)) (hq : Interior q (B+2)) (hm : Contact w u q) :
    ∃ l : Fin (N+1), ∃ r, InputOf D r (person f i w u l) ∧ InputOf D r (person f i w q l) := by
  obtain ⟨s,a,t,hw,ha,hb⟩ := hm
  have h : s.length < w.length := by rw [hw]; simp
  let l : Fin (N+1) := ⟨s.length,h.trans_eq H.len⟩
  have h₁ : w.take l.val = s := by rw [hw]; simp [l]
  have h₂ : w[l.val] = a := by simp [hw,l]
  have ha' := H.gate l h u hu
  have hb' := H.gate l h q hq
  rw [h₁,h₂] at ha' hb'
  obtain ⟨r,hr⟩ := ha'.mp ha
  obtain ⟨r',hr'⟩ := hb'.mp hb
  exact ⟨l,r,hr,(H.one _ _ _ hu hq _ _ hr hr').symm ▸ hr'⟩

theorem pair_change (I : Current Y D P₀ c)
    (hp : OnCuts P₀) (hY : Y.row = N) (hy : OnCuts Y.starts)
    (hu : Interior u (B+2)) (hq : Interior q (B+2))
    (h₁ : Kept Y (D.run c) P₀ (cut _ i,f u)) (h₂ : Kept Y (D.run c) P₀ (cut _ i,f q))
    (hd : 0 ≤ d) (ht : 2*I.debit (cut _ i,f u) ≤ d^2) (ht' : 2*I.debit (cut _ i,f q) ≤ d^2)
    (hm : Contact w u q) :
    |I.outflow (cut _ i,f u) - I.outflow (cut _ i,f q)| ≤ (2*B+1:ℝ)*d := by
  obtain ⟨l,r,ha,hb⟩ := H.find_contact hu hq hm
  have he := I.contact ((H.move _ hu).kept H.clocked hY hy h₁ l)
    ((H.move _ hq).kept H.clocked hY hy h₂ l) ha hb
  rw [(H.move _ hu).start] at he
  have he' := Real.sqrt_le_sqrt (he.trans ht)
  rw [Real.sqrt_sq_eq_abs,Real.sqrt_sq hd] at he'
  have ht'' := H.drift I hp hq hd ht' l
  rw [abs_sub_comm] at ht''
  refine (abs_sub_le _ (I.outflow (person f i w u l)) _).trans ?_
  refine le_trans (add_le_add (H.drift I hp hu hd ht l)
    ((abs_sub_le _ (I.outflow (person f i w q l)) _).trans
      (add_le_add he' ht''))) ?_
  exact le_of_eq (by ring)

end Observed
end Mott
