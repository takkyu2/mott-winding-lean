module

public import Mott.Walker

/-! # Conditional means given a deterministic clock -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

variable {ρ : ℝ}
namespace Chime
variable {P : PM (Chime L)} {c : Chime L} {x y z : Site L}
  {u v w : List (Chime L)} {i j : ℕ}

variable {f g : Site L → ℝ}


def soft (c : Chime L) (f : Site L → ℝ) (x : Site L) := (f x + f (exchange c x))/2

noncomputable def through : List (Chime L) → (Site L → ℝ) → Site L → ℝ
  | [], f => f
  | c::w, f => soft c (through w f)

theorem through_append (u v : List (Chime L)) (f : Site L → ℝ) :
    through (u++v) f = through u (through v f) := by
  induction u with
  | nil => rfl
  | cons c u ih => rw [List.cons_append,through,through,ih]

theorem through_neg (w : List (Chime L)) (f : Site L → ℝ) :
    through w (-f) = -through w f := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    rw [through,through,ih]; funext x; simp only [soft,Pi.neg_apply]; ring

def blend (P : PM (Chime L)) (f : Site L → ℝ) (x : Site L) :=
  P.law.eval fun c => soft c f x

noncomputable def walk (P : PM (Chime L)) : ℕ → (Site L → ℝ) → Site L → ℝ
  | 0, f => f
  | n+1, f => blend P (walk P n f)

theorem blend_ring (P : PM (Chime L)) (f : Site L → ℝ) (x : Site L) :
    blend P f x = (ringing P).law.eval fun a => f (ringAct a x) := by
  rw [ringing_eval]
  exact P.law.eval_congr fun c _ => by simp [soft,ringAct,act,add_comm]

theorem blend_delta (hp : Full P ρ) (f : Site L → ℝ) (x : Site L) :
    blend P f x = f x + ρ * laplace f x := by rw [blend_ring,tag_step hp]

theorem walk_step (P : PM (Chime L)) (n : ℕ) (f : Site L → ℝ) :
    walk P n (blend P f) = walk P (n+1) f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [walk,ih]; rfl

theorem walk_neg (P : PM (Chime L)) (n : ℕ) (f : Site L → ℝ) :
    walk P n (-f) = -walk P n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [walk,walk,ih]
    funext x
    rw [blend_ring,Pi.neg_apply,blend_ring]
    exact Weighted.eval_neg _ _

theorem walk_mono (P : PM (Chime L)) (n : ℕ) (h : ∀ x, f x ≤ g x) :
    ∀ x, walk P n f x ≤ walk P n g x := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro x
    rw [walk,walk,blend_ring,blend_ring]
    exact Weighted.eval_mono _ fun _ _ => ih _

theorem blend_shift (hp : Full P ρ) (f : Site L → ℝ) (i : Axis) (x : Site L) :
    blend P f (ahead x i) = blend P (fun y => f (ahead y i)) x := by
  rw [blend_delta hp,blend_delta hp]
  congr 2
  refine sum_congr rfl fun j _ => ?_
  by_cases he : j = i
  · subst j; simp only [behind_ahead,ahead_behind]
  have h₁ : ahead (ahead x i) j = ahead (ahead x j) i := by
    funext h
    by_cases hh : h = i
    · subst h; simp [ahead,he,Ne.symm he]
    by_cases hg : h = j
    · subst h; simp [ahead,he]
    simp [ahead,hh,hg]
  have h₂ : behind (ahead x i) j = ahead (behind x j) i := by
    funext h
    by_cases hh : h = i
    · subst h; simp [ahead,behind,he,Ne.symm he]
    by_cases hg : h = j
    · subst h; simp [ahead,behind,he]
    simp [ahead,behind,hh,hg]
  rw [h₁,h₂]

def Gentle (f : Site L → ℝ) := ∀ x i, |f (ahead x i) - f x| ≤ 1

theorem Gentle.neg (hf : Gentle f) : Gentle (-f) := by
  intro x i; rw [Pi.neg_apply,Pi.neg_apply,neg_sub_neg,abs_sub_comm]; exact hf x i

theorem Gentle.walk (hf : Gentle f) (hp : Full P ρ) (n : ℕ) : Gentle (walk P n f) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    intro x i
    rw [Chime.walk,blend_shift hp,blend_ring,blend_ring,← Weighted.eval_sub]
    rw [abs_le]
    exact ⟨Weighted.eval_lower _ (PM.total _)
      (fun _ _ => (abs_le.mp (ih _ i)).1),
      Weighted.eval_upper _ (PM.total _) (fun _ _ => (abs_le.mp (ih _ i)).2)⟩

theorem Gentle.edge (hf : Gentle f) (e : Edge L) : |f (dst e) - f (src e)| ≤ 1 := by
  obtain ⟨x,i,_|_⟩ := e
  · rw [abs_sub_comm]; exact hf x i
  exact hf x i

end Chime
end Mott
