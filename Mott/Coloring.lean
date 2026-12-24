module

public import Mott.Twigs

/-! # Passing to a separated subfamily without a volume-dependent loss -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

namespace BoxGrid



variable {b c : ℕ} {i j : Axis} {x y z : Point} {u v : Site b}

variable {d : ℕ}

variable {r j' t : ℕ} {X Y : Point} {V U W : Finset Point}

variable {ε θ D : ℝ} {P : Weighted Ω} {check : Ω → Point → Prop}


def Separated (V : Finset Point) :=
  ∀ x ∈ V, ∀ y ∈ V, x ≠ y → ¬Near 7 x y

theorem Separated.mono (h : Separated U) (hv : V ⊆ U) : Separated V :=
  fun x hx y hy => h x (hv hx) y (hv hy)

def color := digit (show 0 < 8 by decide)

theorem color_eq (h : Near 7 x y) (he : color x = color y) : x = y := by
  funext i
  have ht : x i % 8 = y i % 8 := congrArg Fin.val (congrFun he i)
  have := h i; omega

theorem separate (U : Finset Point) :
    ∃ V ⊆ U, Separated V ∧ U.card ≤ 512*V.card := by
  let f := fun u => (U.filter (fun x => color x = u)).card
  obtain ⟨u,_,hu⟩ := exists_max_image univ f univ_nonempty
  refine ⟨U.filter (fun x => color x = u),filter_subset _ _,?_,?_⟩
  · intro x hx y hy hn hh
    exact hn (color_eq hh ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm))
  have ht := count_by (f := color) (S := U) (T := univ)
    (fun _ _ => mem_univ _) (fun u hu' => hu u hu')
  rw [card_univ,site_card] at ht; exact ht

end BoxGrid
end Mott
