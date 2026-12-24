module

public import Winding.ShellAttenuation

/-! # Pulling the clean boundaries back to the tour -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Shell
set_option synthInstance.maxSize 512

open BoxGrid Atlas Plots
set_option exponentiation.threshold 4096
variable {H L g u z b k n r m a l d S R j t : ℕ} {ℓ : Layout H} {X Y Z x y p : Point}
  {U V W D I : Finset Point} {A E G : Point → Prop}
variable {F : ℕ → Point → Prop} {f e : Point → ℝ} {σ v w C : ℝ}
  {β : Type} {J : Finset β} {a₀ : β → Point}
open Mobile Probe Level Detect
variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  (P : Switches ι α) (q : α → ℝ) {a₁ : α} {c : Toss ι} {j₀ : ι}
  {T U₀ V₀ : Finset α} {w₀ : α → ℝ} {loc : α → Point}

def region (ℓ : Layout H) (A E : Point → Prop) (loc : α → Point) (p : Point) (R : ℕ) :=
  univ.filter (fun x => insideBox ℓ A E p R (loc x))

def rimAt (ℓ : Layout H) (A E : Point → Prop) (loc : α → Point) (p : Point) (R : ℕ) :=
  univ.filter (fun x => surface ℓ A E p R (loc x))

@[simp] theorem region_mem {x : α} :
    x ∈ region ℓ A E loc p R ↔ insideBox ℓ A E p R (loc x) := by simp [region]

@[simp] theorem rim_mem {x : α} :
    x ∈ rimAt ℓ A E loc p R ↔ surface ℓ A E p R (loc x) := by simp [rimAt]

theorem rim_or_inside {x y : α} (hy : y ∈ region ℓ A E loc p R) (h : Near 1 (loc y) (loc x)) :
    x ∈ region ℓ A E loc p R ∪ rimAt ℓ A E loc p R :=
  mem_union.mpr (or_iff_not_imp_left.mpr fun hn =>
    rim_mem.mpr ⟨mt region_mem.mpr hn,loc y,region_mem.mp hy,h⟩)

def closeEdges (P : Switches ι α) (c : Toss ι) (T : Finset α) (loc : α → Point)
    (p : Point) (S : ℕ) :=
  ∀ x ∈ T, Near S p (loc (P.run c x)) → Near 1 (loc (P.run c x)) (loc x)

def shared (P : Switches ι α) (c : Toss ι) (loc : α → Point) :=
  ∀ j, loc (P.run c (P.left j)) = loc (P.run c (P.right j))

theorem exact_patch (hc : closeEdges P c T loc p S) (hs : shared P c loc)
    (hp : ¬ Near S p (loc a₁))
    (hq : ∀ x ∈ T, Near S p (loc (P.run c x)) →
      w₀ x - w₀ (P.run c x) = centered T a₁ q x)
    (hg : ∀ j, w₀ (P.run c (P.left j)) = w₀ (P.run c (P.right j)))
    (hr : R ≤ S) :
    Mobile.Chart P q c T a₁ (region ℓ A E loc p R) (rimAt ℓ A E loc p R) w₀ := by
  have hd (x) (hx : x ∈ region ℓ A E loc p R) : Near S p (loc x) :=
    (inner_close (region_mem.mp hx)).mono hr
  refine ⟨fun h => hp (hd _ h),fun x hx hi => rim_or_inside hi
    (hc x hx (hd _ hi)),fun x hx hi => hq _ hx (hd _ hi),?_⟩
  intro j _ hi
  have he : P.run c (P.left j) ∈ region ℓ A E loc p R ↔
      P.run c (P.right j) ∈ region ℓ A E loc p R := by rw [region_mem,region_mem,hs j]
  exact ⟨hi.elim id he.mpr,hi.elim he.mp id,hg _⟩

def accessPoint (ℓ : Layout H) (A E : Point → Prop) (l : ℕ) (f e : Point → ℝ)
    (x : Point) (v : ℝ) :=
  ∃ y, Near 1 x (parent (ℓ.b^l) y) ∧ ℓ.jointTree A E 0 (parent (ℓ.b^l) y) ∧
    (v - f y)^2 ≤ e y

theorem at_gate (hb : P.Built) (ht : loop (P.run c) a₁ = T)
    (h : RoomAt ℓ A E p k) (hc : Climb ℓ g u z L)
    (hf : Landscape ℓ.b (l+ℓ.d) ℓ.σ (summit ℓ A E l) f e)
    (he : localExpense ℓ l e p k C)
    (hj : j₀ ∈ gates P T) (hi : loc (P.run c (P.left j₀)) = p)
    (hv : closeEdges P c T loc p (ℓ.b^(460*k))) (hs : shared P c loc)
    (hp : ¬ Near (ℓ.b^(460*k)) p (loc a₁))
    (hq : ∀ x ∈ T, Near (ℓ.b^(460*k)) p (loc (P.run c x)) →
      w₀ x - w₀ (P.run c x) = centered T a₁ q x)
    (hg : ∀ j, w₀ (P.run c (P.left j)) = w₀ (P.run c (P.right j)))
    (ha : ∀ x ∈ T, Near (ℓ.b^(460*k)) p (loc x) → clean ℓ A E (loc x) →
      accessPoint ℓ A E l f e (loc x) (lifted P q T a₁ w₀ x)) :
    (ℓ.b:ℝ)^(180*k) * rooted P q a₁ T j₀ ^ 2 ≤ accessCost ℓ.b ℓ.σ * C := by
  have := h.wide
  have := h.floor
  have hr (i) (hi : i ∈ ringsAt ℓ.b k) := depth_le (by omega : 4 ≤ ℓ.b) (by omega) hi
  refine attenuation P q (w₀ := w₀) hb ht h hc hf he hj
    (fun i => region ℓ A E loc p (depthAt ℓ.b k i))
    (fun i => rimAt ℓ A E loc p (depthAt ℓ.b k i)) ?_ ?_ ?_
  · intro i h₁
    rw [region_mem,hi]
    exact h.long (by have := hr i h₁; omega) le_rfl (Near.refl _ _)
  · intro i h₁
    exact exact_patch P q hv hs hp hq hg (by have := hr i h₁; omega)
  intro i h₁ x hx hy
  have hz := rim_mem.mp hy
  obtain ⟨y,h₂,h₃,h₄⟩ := ha x hx (hz.near.mono (by have := hr i h₁; omega)) hz.clean
  exact ⟨y,⟨⟨loc x,hz,h₂.mono (pow_pos ℓ.base_pos _)⟩,h₃⟩,h₄⟩

end Mott.Wind.Shell
