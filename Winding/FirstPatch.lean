module

public import Winding.RootTest

/-! # Seeding the first physical chart from the box statistic -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind
open BoxGrid Chime
open scoped Fin.NatCast
set_option synthInstance.maxSize 512

variable {E : Type} {ι : Type} [DecidableEq ι] {p N M H B R W a d b K S : ℕ}
  {x y X Z : Point} {z v : Port p N M} {i : Fin (M+1)}
  {T E₀ P : Finset (Port p N M)} {c : Toss ι} {Y : Survey (Port p N M)}

open Atlas
variable {F : Atlas ι p N M H} {A : Point → Prop}
  {ℓ : Layout H} {G : ℕ → Point → Prop} {U : Finset Point}
  {C : ℕ} {ε q δ : ℝ}

variable {V : Finset Point} {f : Point → Point}
variable [Fintype ι]

variable {L g u Z₀ m k t : ℕ} {ζ η ρ : ℝ} {α : Fin p}
  {D₀ : Toss ι → Prop}


variable [NeZero p] [NeZero L] {μ : Occ (Site L) p} {σ : Toss ι → Wiring p}

def rootPort (N M : ℕ) (α : Fin p) : Port p N M := sectionAt (0,0) α

theorem pin_carries (h : F.Realization ℓ A μ σ C S ε)
    (hp : pinned L ℓ α (fun c => (μ,σ c)) U f c) :
    belongs F (rootPort N M α) (posts F ℓ.B U f) c := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  obtain ⟨X,hX,hx⟩ := mem_biUnion.mp hx
  obtain ⟨_,h₁⟩ := hp X hX x hx
  obtain ⟨a,ha,hs⟩ := h₁
  rw [mem_singleton.mp ha] at hs
  rw [Atlas.mark,h.name]
  exact (h.cycle c _ _).mpr hs

omit [NeZero p] [NeZero L] in
theorem trip_rate (ℓ : Layout H) :
    (1/8:ℝ)^ℓ.capacity+(1/8:ℝ)^ℓ.capacity ≤ (1/4:ℝ)^ℓ.capacity := by
  calc
    _ = 2*(1/8:ℝ)^ℓ.capacity := by ring
    _ ≤ 2^ℓ.capacity*(1/8:ℝ)^ℓ.capacity :=
      mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) ℓ.cap.ne') (by positivity)
    _ = (1/4:ℝ)^ℓ.capacity := by rw [← mul_pow]; norm_num

omit [NeZero p] [NeZero L] in
theorem conditioned.mono (h : conditioned F ℓ A ε z D₀ δ) (hd : δ ≤ ρ) :
    conditioned F ℓ A ε z D₀ ρ :=
  fun _ _ _ hu => (h _ _ _ hu).trans hd

omit [NeZero p] [NeZero L] in
theorem small_cap (h : Climb ℓ g u Z₀ L) :
    (1/2:ℝ)^ℓ.capacity ≤ 1/(Z₀:ℝ) := by
  rw [div_pow,one_pow,h.cap]
  apply one_div_le_one_div_of_le h.realpos
  exact_mod_cast (Nat.le_self_pow (by decide : 210 ≠ 0) Z₀).trans (below_binary _)

theorem first_patch (E : Toss ι → Prop) (h : Climb ℓ g u Z₀ L) (hr : F.Realization ℓ A μ σ C S ε)
    (d₀ : Quota ℓ M t k m ε ζ η) (hw : 4*m ≤ 2^(8*u))
    (he : conditioned F ℓ A ε (rootPort N M α) D₀ ((1/4:ℝ)^ℓ.capacity)) :
    (fair ι).law.eval (fun c => if E c then oneBox ζ (ℓ.area L (212*u)) α (μ,σ c) else 0) ≤
      (fair ι).law.event (fun c => D₀ c ∧ E c) + 2*(lacks ℓ (212*u) (fine u) A + 1/(Z₀:ℝ)) := by
  refine d₀.retain (Q := fun c => (μ,σ c)) (a := α) E h hw (fair _).total
    (by positivity) ?_
  intro U V f hu
  refine ((Weighted.event_mono _ (fun _ _ he => ⟨he.1,pin_carries hr he.2⟩)).trans
    (he U V f hu)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (small_cap h) (by positivity))
  rw [← mul_pow]
  norm_num

end Mott.Wind
