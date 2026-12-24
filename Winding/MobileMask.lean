module

public import Winding.MobileSquare

/-! # Monotone sets of active switches at each possible support -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Mobile
set_option synthInstance.maxSize 512

open Probe Level Detect Freeze
variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  {f : Perm α} {A B T C : Finset α} {i j : ι} {a b : Toss ι} {p : α}
  (D : Switches ι α) (q : α → ℝ) {ρ : α → ℝ} {δ L v z K w : ℝ}
  (J : Finset α → Finset ι)
structure Rule : Prop where
  inside : ∀ T, J T ⊆ gates D T
  grows : ∀ {T U}, T ⊆ U → J T ⊆ J U

def fill (S : Finset ι) (h : S → ℝ) : ι → ℝ :=
  fun i => if hi : i ∈ S then h ⟨i,hi⟩ else 0

def ray (ρ : α → ℝ) (p : α) (δ d : ℝ) :=
  beam D q (selected D p ρ δ) p d

def scan (ρ : α → ℝ) (p : α) (δ d : ℝ) (a : Toss ι) (T : Finset α) :=
  fill (J T) (ray (circuit D (J T) a) q ρ p δ d T)

omit [Fintype α] [Fintype ι] in
theorem circuit_free {S : Finset ι} (he : Apart S a b) :
    circuit D S a = circuit D S b := by
  have hr : (fun c => D.run (pad S a c)) = (fun c => D.run (pad S b c)) :=
    funext fun c => congrArg D.run (pad_same he c)
  unfold circuit
  congr

omit [Fintype ι] in
theorem scan_free (ρ : α → ℝ) (p : α) (δ d : ℝ) (he : Apart (J T) a b) :
    scan D q J ρ p δ d a T = scan D q J ρ p δ d b T := by
  rw [scan,scan,circuit_free D he]

theorem stable_scan (hr : Rule D J) (ρ : α → ℝ) (p : α) (δ d : ℝ) :
    Stable (scan D q J ρ p δ d) := by
  intro x T i hi U hu
  have h : i ∈ J T := by
    by_contra hn
    exact hi (by simp [scan,fill,hn])
  apply scan_free
  intro j hj
  exact Function.update_of_ne (fun he : j = i => hj (he.symm ▸ hr.grows hu h)) _ _

omit [Fintype ι] in
theorem scan_absent (ρ : α → ℝ) (hδ : 0 < δ) (d : ℝ) (hx : p ∉ T) :
    scan D q J ρ p δ d a T = 0 := by
  rw [scan,ray,beam_zero _ _ _ ((selection _ ρ p hδ).absent hx)]
  funext i
  simp only [fill,Pi.zero_apply,dite_eq_ite,ite_self]

omit [Fintype α] [Fintype ι] in
theorem fill_apply {S : Finset ι} (h : S → ℝ) (i : S) : fill S h i.val = h i :=
  dite_eq_left i.property

omit [Fintype α] in
theorem fill_sum (S : Finset ι) (h : S → ℝ) (u : ι → ℝ → ℝ) (hu : ∀ i, u i 0 = 0) :
    ∑ i, u i (fill S h i) = ∑ i : S, u i.val (h i) := by
  rw [← sum_subset (subset_univ S) (fun i _ hi => by rw [fill,dite_eq_right hi,hu]),
    ← sum_attach S]
  exact sum_congr rfl fun i _ => by rw [fill_apply]

omit [Fintype α] in
theorem fill_norm (S : Finset ι) (h : S → ℝ) :
    norm2 (fill S h) = norm2 h := fill_sum S h (fun _ x => x^2) (by simp)

omit [Fintype α] in
theorem fill_bridge (S : Finset ι) (a : Toss ι) (h : S → ℝ) (A B : Finset α) :
    bridge D (fill S h) A B = bridge (circuit D S a) h A B :=
  fill_sum S h (fun i x => (flag (D.left i ∈ A) * flag (D.right i ∈ B) -
    flag (D.left i ∈ B) * flag (D.right i ∈ A)) * x) (by simp)

end Mott.Wind.Mobile
