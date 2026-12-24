module

public import Mott.Drive

/-! # A deterministic killed kernel estimate for a successful schedule -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

variable {ρ : ℝ}
namespace Chime
variable {P : PM (Chime L)} {c : Chime L} {x y z : Site L}
  {u v w : List (Chime L)} {i j : ℕ}

variable [NeZero L]
open Circle
variable {f g : Site L → ℝ}


omit [NeZero L] in
theorem through_mono (h : ∀ y, f y ≤ g y) (w : List (Chime L)) (x : Site L) :
    through w f x ≤ through w g x := by
  induction w generalizing x with
  | nil => exact h x
  | cons c w ih =>
    rw [through,through,soft,soft]
    exact div_le_div_of_nonneg_right (add_le_add (ih _) (ih _)) zero_le_two

omit [NeZero L] in
theorem through_const (w : List (Chime L)) (t : ℝ) (x : Site L) :
    through w (fun _ => t) x = t := by
  induction w generalizing x with
  | nil => rfl
  | cons c w ih => rw [through,soft,ih,ih,add_self_div_two]

omit [NeZero L] in
theorem through_mul (w : List (Chime L)) (t : ℝ) (f : Site L → ℝ) (x : Site L) :
    through w (fun y => t * f y) x = t * through w f x := by
  induction w generalizing x with
  | nil => rfl
  | cons c w ih => rw [through,soft,ih,ih,through,soft]; ring

omit [NeZero L] in
theorem through_add (w : List (Chime L)) (f g : Site L → ℝ) (x : Site L) :
    through w (fun y => f y + g y) x = through w f x + through w g x := by
  induction w generalizing x with
  | nil => rfl
  | cons c w ih => rw [through,soft,ih,ih,through,through,soft,soft]; ring

omit [NeZero L] in
theorem length_triangle (x y z : Site L) :
    lengthFrom x z ≤ lengthFrom x y + lengthFrom y z := by
  unfold lengthFrom; exact_mod_cast sep_triangle x y z

omit [NeZero L] in
@[simp] theorem length_same (x : Site L) : lengthFrom x x = 0 := by simp [lengthFrom]

def growth (k : ℕ) := 2^32*k

def barrier (a : Site L) (k : ℕ) (x : Site L) : ℝ := 1 + 64*lengthFrom a x/k

def Toward (a : Site L) (k : ℕ) (T : Site L → Prop) :=
  ∃ o : Sign, ∀ x y, 2*separation a x ≤ k → 0 < score k (front o x y) → T y

variable {a : Site L} {T : Site L → Prop}

omit [NeZero L] in
theorem length_pos (a x : Site L) : 0 ≤ lengthFrom a x := Nat.cast_nonneg _

omit [NeZero L] in
theorem barrier_one (a : Site L) (k : ℕ) (x : Site L) : 1 ≤ barrier a k x := by
  unfold barrier; have := length_pos a x; exact le_add_of_nonneg_right (by positivity)

omit [NeZero L] in
theorem barrier_scale (hk : 0 < k) (a x : Site L) :
    k * barrier a k x = k + 64 * lengthFrom a x := by
  rw [barrier]; field_simp

omit [NeZero L] in
theorem barrier_next (hk : 0 < k) (a x : Site L) :
    k * barrier a (growth k) x = k + (1/2^26)*lengthFrom a x := by
  rw [barrier,growth]; push_cast; field_simp; ring

omit [NeZero L] in
theorem Drive.contract (hw : Drive k w) (hk : 0 < k) (ht : Toward a k T) (x : Site L) :
    through w (fun y => flag (¬T y) * barrier a (growth k) y) x ≤
      (63/64) * barrier a k x := by
  obtain ⟨o,ho⟩ := ht
  let B := fun y => score k (front o x y)
  have hi (y : Site L) : B y ≤ k * flag (T y) + 2 * lengthFrom a x := by
    have hl := length_pos a x
    by_cases h : T y
    · rw [flag_one h,mul_one]; exact (score_bounds k _).2.trans (by linarith)
    rw [flag_zero h,mul_zero,zero_add]
    by_cases h' : 2*separation a x ≤ k
    · exact le_trans (le_of_not_gt (fun u => h (ho x y h' u))) (by linarith)
    exact (score_bounds k _).2.trans (by unfold lengthFrom; exact_mod_cast (not_le.mp h').le)
  have he (y : Site L) :
      k * (flag (¬T y) * barrier a (growth k) y) ≤
        (k + 3*lengthFrom a x) + ((1/2^26)*lengthFrom x y + (-1)*B y) := by
    have ha := length_pos a x
    have hb := length_pos x y
    have hh := hi y
    by_cases h : T y
    · rw [flag_zero (not_not.mpr h)]
      rw [flag_one h] at hh
      linarith
    rw [flag_one h,one_mul,barrier_next hk]
    rw [flag_zero h] at hh
    linarith only [hh,ha,length_triangle a x y]
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α := ℝ) |>.mpr hk)
  rw [← through_mul,mul_left_comm,barrier_scale hk]
  refine (through_mono he w x).trans ?_
  rw [through_add,through_const,through_add,through_mul,through_mul]
  have hB : k/32 ≤ through w B x := (hw x).2 o
  linarith only [hB,(hw x).1,length_pos a x,Nat.cast_nonneg (α := ℝ) k]

end Chime
end Mott
