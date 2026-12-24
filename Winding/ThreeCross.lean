module

public import Winding.OuterSecond

/-! # Symmetrization of the three-cycle expression -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind.Probe
set_option synthInstance.maxSize 512

variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  {f g : Perm α} {e x : α} {A B T : Finset α} {U : Finset (Finset α)}


variable (D : Switches ι α) {a : Toss ι} {i j : ι}
  {k : Perm α} {y u v : α}


variable {C₀ E : Finset α} (n : Finset α → Finset α → ℝ)

variable (R : Finset α → ι → ℝ) (G : Finset α → Finset (Finset α) → ℝ)

variable (m : Bifun α)

theorem triAll_swap (f : Perm α) (F : Trifun α) :
    triAll f (fun A B C₀ => F A C₀ B) = triAll f F := by
  rw [← tri_reindex f (fun _ A B C₀ => F A C₀ B),← tri_reindex f (fun _ => F)]
  exact sum_congr rfl fun _ _ => tri_swap f _ F

theorem triAll_rotate (f : Perm α) (F : Trifun α) :
    triAll f (fun A B C₀ => F B A C₀) = triAll f F := by
  let G : Bifun α := fun A B => ∑ C₀ ∈ ((loops f).erase A).erase B, F A B C₀
  refine Eq.trans ?_ (pair_swap f G)
  change pairAll f (fun A B => ∑ C₀ ∈ ((loops f).erase A).erase B, F B A C₀) = _
  exact pair_congr fun _ _ _ _ _ => by unfold G; rw [erase_right_comm]

theorem triAll_mono {F G : Trifun α}
    (he : ∀ A B C₀, Three f A B C₀ → F A B C₀ ≤ G A B C₀) :
    triAll f F ≤ triAll f G :=
  sum_le_sum fun _ ha => sum_le_sum fun _ hb => sum_le_sum fun _ hc =>
    he _ _ _ (three_of_erase ha hb hc)

theorem triAll_congr {F G : Trifun α}
    (he : ∀ A B C₀, Three f A B C₀ → F A B C₀ = G A B C₀) :
    triAll f F = triAll f G :=
  sum_congr rfl fun _ ha => sum_congr rfl fun _ hb => sum_congr rfl fun _ hc =>
    he _ _ _ (three_of_erase ha hb hc)

theorem triAll_add (f : Perm α) (F G : Trifun α) :
    triAll f (fun A B C₀ => F A B C₀ + G A B C₀) = triAll f F + triAll f G :=
  by simp only [triAll,sum_add_distrib]

theorem triAll_sub (f : Perm α) (F G : Trifun α) :
    triAll f (fun A B C₀ => F A B C₀ - G A B C₀) = triAll f F - triAll f G :=
  by simp only [triAll,sum_sub_distrib]

theorem triAll_mul (f : Perm α) (r : ℝ) (F : Trifun α) :
    triAll f (fun A B C₀ => r * F A B C₀) = r * triAll f F :=
  by simp only [triAll,mul_sum]

def crossValue (A B C₀ : Finset α) :=
  outCross D R m A B C₀ - inOut D n R m A B C₀ - inOut D n R m A C₀ B +
  twoJoins D n (R (A ∪ B ∪ C₀)) A B C₀

theorem cross_expansion (f : Perm α) :
    triAll f (crossValue D n R m) =
    triAll f (outCross D R m) - 2 * triAll f (inOut D n R m) +
      triAll f (fun A B C₀ => twoJoins D n (R (A ∪ B ∪ C₀)) A B C₀) := by
  unfold crossValue
  rw [triAll_add,triAll_sub,triAll_sub,triAll_swap f (inOut D n R m)]
  ring

end Mott.Wind.Probe
