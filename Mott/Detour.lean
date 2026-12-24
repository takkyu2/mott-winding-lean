module

public import Mott.Corridor

/-! # Deletions chosen after examining the actual trajectories -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

variable {ρ : ℝ}

namespace Chime
variable {P : PM (Chime L)} {a b d j r : ℕ} {u v w : List (Ringing L)}
  {X : Fin k → Site L}

variable {I : Site L → Prop} {f : Site L → ℝ} {δ : ℝ} {x y z : Site L}
  {s t : List (Ringing L)}


theorem list_people {A : Finset (Site L)} (x : Site L) (hA : A.card ≤ k) :
    ∃ X : Fin k → Site L, ∀ y ∈ A, ∃ i, X i = y := by
  let e := Fintype.equivFin ↥A
  let X := fun i : Fin k => if hi : i.val < Fintype.card ↥A then
    (e.symm ⟨i.val,hi⟩).val else x
  refine ⟨X,fun y hy => ?_⟩
  let j := e ⟨y,hy⟩
  have hj : Fintype.card ↥A ≤ k := by simpa using hA
  refine ⟨⟨j.val,j.isLt.trans_le hj⟩,?_⟩
  dsimp only [X]
  rw [dite_eq_left j.isLt]
  exact congrArg Subtype.val (e.symm_apply_apply _)

def amplification (n a : ℕ) : ℝ := 6*n*(2*(256*a:ℕ)+1:ℝ)

theorem amp_pos (n a : ℕ) : 0 ≤ amplification n a := by unfold amplification; positivity

theorem Every.detour [NeZero L] {A : Finset (Site L)}
    (hall : Every L k a (1024*a) w) (hs : Slow (w.map Prod.fst) n)
    (hδ : 0 ≤ δ) (hb : Bound w I f δ)
    (hA : A.card + 2 ≤ k) (hi : ∀ z, separation x z ≤ 8*n → z ∉ A → I z)
    (hx : x ∉ A) (hy : y ∉ A) (hd : separation x y ≤ n) :
    |f x - f y| ≤ amplification n a * δ := by
  have hh : (insert x (insert y A)).card ≤ k := by
    have := card_insert_le x (insert y A)
    have := card_insert_le y A
    omega
  obtain ⟨Y,hY⟩ := list_people x hh
  obtain ⟨l,hl⟩ := hY x (mem_insert_self _ _)
  obtain ⟨p,hp⟩ := hY y (by simp)
  obtain ⟨u,v,z,rfl,h₁,h₂⟩ := hall Y
  rw [amplification,mul_assoc]
  refine corridor (r := 1024*a) hδ (by omega) hs h₂ hi hb hd ?_ ?_
  · intro q hq i
    obtain ⟨m,hm⟩ := hY q (mem_insert_of_mem (mem_insert_of_mem hq))
    rw [← hl,← hm]
    exact h₁ l m (by rw [hl,hm]; rintro rfl; contradiction) i
  intro q hq i
  obtain ⟨m,hm⟩ := hY q (mem_insert_of_mem (mem_insert_of_mem hq))
  rw [← hp,← hm]
  exact h₁ p m (by rw [hp,hm]; rintro rfl; contradiction) i

theorem Every.cost [NeZero L] {A : Finset (Site L)} {E : ℝ}
    (hall : Every L k a (1024*a) w) (hs : Slow (w.map Prod.fst) n)
    (he : 0 ≤ E)
    (hb : ∀ x y, I x → I y → Contact w x y → (f x - f y)^2 ≤ E)
    (hA : A.card + 2 ≤ k) (hi : ∀ z, separation x z ≤ 8*n → z ∉ A → I z)
    (hx : x ∉ A) (hy : y ∉ A) (hd : separation x y ≤ n) :
    (f x - f y)^2 ≤ amplification n a ^ 2 * E := by
  have h : Bound w I f (Real.sqrt E) := fun _ _ h₁ h₂ h₃ => by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (hb _ _ h₁ h₂ h₃)
  have hh := hall.detour hs (Real.sqrt_nonneg _) h hA hi hx hy hd
  simpa only [sq_abs,mul_pow,Real.sq_sqrt he] using pow_le_pow_left₀ (abs_nonneg _) hh 2

end Chime
end Mott
