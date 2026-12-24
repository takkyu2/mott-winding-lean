module

public import Mott.CubeMean
public import Mott.Division

/-! # Recursive block means for a nested collection of surviving cubes -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

namespace BoxGrid



variable {b c : ℕ} {i j : Axis} {x y z : Point} {u v : Site b}

variable {d : ℕ}

variable {G : ℕ → Point → Prop} {f e : Point → ℝ} {s : ℝ}


def standing (b : ℕ) (G : ℕ → Point → Prop) (k : ℕ) (x : Point) :=
  univ.filter fun u => G k (child b x u)

@[simp] theorem mem_standing : u ∈ standing b G k x ↔ G k (child b x u) := by
  simp [standing]

def Layered (b d : ℕ) (G : ℕ → Point → Prop) :=
  ∀ k < d, ∀ x, G (k+1) x → (standing b G k x)ᶜ.card ≤ 2

theorem filled_nonempty {A : Finset (Site b)} (hb : 3 ≤ b) (h : Aᶜ.card ≤ 2) :
    A.Nonempty := by
  obtain ⟨v,hv⟩ := center hb h
  exact ⟨v,hv v 0 rfl⟩

def copyValue (A : Finset (Site b)) (f : Site b → ℝ) (u : Site b) :=
  if u ∈ A then f u else if h : A.Nonempty then f h.choose else 0

theorem copy_kept {A : Finset (Site b)} {g : Site b → ℝ} (h : u ∈ A) :
    copyValue A g u = g u := ite_eq_left h

theorem copy_source {A : Finset (Site b)} (h : A.Nonempty) (g : Site b → ℝ) (u : Site b) :
    ∃ v ∈ A, copyValue A g u = copyValue A g v := by
  by_cases he : u ∈ A
  · exact ⟨u,he,rfl⟩
  exact ⟨h.choose,h.choose_spec,by rw [copy_kept h.choose_spec,copyValue,ite_eq_right he,
    dite_eq_left h]⟩

noncomputable def levels (b : ℕ) (G : ℕ → Point → Prop) (f : Point → ℝ) : ℕ → Point → ℝ
  | 0 => f
  | k+1 => fun x => mean (copyValue (standing b G k x) (levels b G f k ∘ child b x))

def heights (b : ℕ) (G : ℕ → Point → Prop) (f : Point → ℝ) (s : ℝ) (k : ℕ) (x : Point)
    (u : Site b) :=
  s^k * copyValue (standing b G k x) (levels b G f k ∘ child b x) u

theorem height_kept (hu : G k (child b x u)) :
    heights b G f s k x u = s^k * levels b G f k (child b x u) := by
  rw [heights,copy_kept (mem_standing.mpr hu)]; rfl

theorem height_mean (b : ℕ) (G : ℕ → Point → Prop) (f : Point → ℝ) (s : ℝ) (k : ℕ) (x : Point) :
    mean (heights b G f s k x) = s^k * levels b G f (k+1) x := by
  rw [levels]; simp only [mean,heights,← mul_sum,mul_div_assoc]

def loadAt (b : ℕ) (e : Point → ℝ) (k : ℕ) (x : Point) :=
  Real.sqrt (expense b e k x)

def weights (b : ℕ) (e : Point → ℝ) (k : ℕ) (x : Point) :=
  loadAt b e k ∘ child b x

theorem weights_sq (hb : 0 < b) (he : ∀ x, 0 ≤ e x) (k : ℕ) (x : Point) :
    (∑ u, (weights b e k x u)^2) = loadAt b e (k+1) x ^ 2 := by
  simp only [weights,Function.comp_apply,loadAt,Real.sq_sqrt (expense_nonneg he _ _ _)]
  exact (expense_step hb _ _ _).symm

def Regularity (b : ℕ) (G : ℕ → Point → Prop) (f e : Point → ℝ) (s : ℝ) (k : ℕ) :=
  ∀ {i x y}, G k x → G k y → Adj i x y →
    s^k * |levels b G f k x - levels b G f k y| ≤ loadAt b e k x + loadAt b e k y

structure Regime (b : ℕ) (s : ℝ) : Prop where
  wide : 3 ≤ b
  positive : 0 < s
  margin : (142*s)^2 ≤ b

namespace Regularity
variable (h : Regularity b G f e s k)
include h

theorem filled (hr : Regime b s) (ha : Layered b d G) (hk : k < d) (hx : G (k+1) x) :
    Filled (standing b G k x) (heights b G f s k x) (weights b e k x) := by
  refine ⟨⟨fun _ => Real.sqrt_nonneg _,?_⟩,ha k hk x hx,?_⟩
  · intro u v i hu hv he
    rw [mem_standing] at hu hv
    rw [height_kept hu,height_kept hv,← mul_sub,abs_mul,abs_of_pos (pow_pos hr.positive _)]
    exact h hu hv (he.child _)
  intro u
  obtain ⟨v,hv,h'⟩ := copy_source (filled_nonempty hr.wide (ha k hk x hx))
    (levels b G f k ∘ child b x) u
  exact ⟨v,hv,congrArg (s^k * ·) h'⟩

theorem promote (hr : Regime b s) (ha : Layered b d G) (hk : k < d)
    (he : ∀ z, 0 ≤ e z) : Regularity b G f e s (k+1) := by
  intro i x y hx hy hj
  have hb : 0 < b := lt_of_lt_of_le (by decide) hr.wide
  have H : Joined i (standing b G k x) (standing b G k y)
      (heights b G f s k x) (heights b G f s k y) (weights b e k x) (weights b e k y) := by
    refine ⟨h.filled hr ha hk hx,h.filled hr ha hk hy,?_⟩
    intro u v hu hv hv'
    rw [mem_standing] at hu hv
    rw [height_kept hu,height_kept hv,← mul_sub,abs_mul,abs_of_pos (pow_pos hr.positive _)]
    exact h hu hv (hv'.child hj)
  have h₁ : 0 ≤ loadAt b e (k+1) x := Real.sqrt_nonneg _
  have h₂ : 0 ≤ loadAt b e (k+1) y := Real.sqrt_nonneg _
  have hl := H.contract hr.wide hr.margin (add_nonneg h₁ h₂)
    ((weights_sq hb he k x).trans_le (pow_le_pow_left₀ h₁ (le_add_of_nonneg_right h₂) _))
    ((weights_sq hb he k y).trans_le (pow_le_pow_left₀ h₂ (le_add_of_nonneg_left h₁) _))
  rw [height_mean,height_mean,← mul_sub,abs_mul,abs_of_pos (pow_pos hr.positive _),
    ← mul_assoc,← pow_succ'] at hl
  exact hl

theorem difference (hr : Regime b s) (ha : Layered b d G) (hk : k < d)
    (he : ∀ z, 0 ≤ e z) (hx : G (k+1) x) (hu : G k (child b x u)) :
    s^k * |levels b G f k (child b x u) - levels b G f (k+1) x| ≤
      16*b*loadAt b e (k+1) x := by
  have hb : 0 < b := lt_of_lt_of_le (by decide) hr.wide
  have hh := (h.filled hr ha hk hx).local_gap (Real.sqrt_nonneg _)
    (from_cost (Real.sqrt_nonneg _) (weights_sq hb he k x).le) hr.wide u
  rw [height_mean,height_kept hu,← mul_sub,abs_mul,abs_of_pos (pow_pos hr.positive _)] at hh
  exact hh

end Regularity

theorem lift_all (hr : Regime b s) (ha : Layered b d G)
    (he : ∀ z, 0 ≤ e z) (h : ∀ {i x y}, G 0 x → G 0 y → Adj i x y →
      |f x - f y| ≤ Real.sqrt (e x) + Real.sqrt (e y))
    (hk : k ≤ d) : Regularity b G f e s k := by
  induction k with
  | zero =>
    intro i x y hx hy hxy
    simpa [levels,loadAt] using h hx hy hxy
  | succ k ih => exact Regularity.promote (ih (by omega)) hr ha hk he

end BoxGrid
end Mott
