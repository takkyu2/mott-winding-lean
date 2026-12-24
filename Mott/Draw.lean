module

public import Mott.Forget

/-! # Local routing data on a finite mesh
A row contains a destination for every slot, and may be empty. -/

@[expose] public section
noncomputable section

open Classical Finset Equiv Matrix
namespace Mott

abbrev Row (S : Type) (K : ℕ) := Σ n : Fin (K + 1), Fin n.val → S
abbrev Draw (S : Type) (K : ℕ) := S → Row S K

variable {S : Type} {K p : ℕ}

def send [DecidableEq S] (z : Row S K) (a : S) : ℕ := ∑ j, if z.2 j = a then 1 else 0

def input (z : Draw S K) : S → ℕ := fun a => (z a).1.val

variable [Fintype S] [DecidableEq S]

def arrive (z : Draw S K) : S → ℕ := fun a => ∑ x, send (z x) a

theorem conserve_draw (z : Draw S K) : ∑ a, arrive z a = ∑ a, input z a := by
  unfold arrive send
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  simp [input]

def seatDraw (u : Occ S p) (hp : p ≤ K) (y : Config S p) : Draw S K :=
  fun a => ⟨⟨number u a, Nat.lt_succ_of_le ((number_le u a).trans hp)⟩,
    fun j => y ((frame u).symm ⟨a,j⟩)⟩

omit [DecidableEq S] in
@[simp] theorem seatDraw_input (u : Occ S p) (hp : p ≤ K) (y : Config S p) :
    input (seatDraw u hp y) = u.val := rfl

@[simp] theorem seatDraw_arrive (u : Occ S p) (hp : p ≤ K) (y : Config S p) :
    arrive (seatDraw u hp y) = (occupation y).val := by
  funext a
  change _ = number (occupation y) a
  rw [number_eq_sum, ← Equiv.sum_comp (frame u).symm (fun i => if y i = a then (1 : ℕ) else 0),
    Fintype.sum_sigma]
  rfl

omit [DecidableEq S] in
theorem seatDraw_injective (u : Occ S p) (hp : p ≤ K) : Function.Injective (seatDraw u hp) := by
  intro x y h
  funext i
  obtain ⟨⟨a,j⟩,rfl⟩ := (frame u).symm.surjective i
  have he := congrFun h a
  simp only [seatDraw, Sigma.mk.injEq, heq_eq_eq, true_and] at he
  exact congrFun he j

omit [DecidableEq S] in
theorem seatDraw_range (u : Occ S p) (hp : p ≤ K) (z : Draw S K) (h : input z = u.val) :
    ∃ y, seatDraw u hp y = z := by
  have he (a : S) : ∃ f : Fin (number u a) → S, z a =
      (⟨⟨number u a, Nat.lt_succ_of_le ((number_le u a).trans hp)⟩, f⟩ : Row S K) := by
    have hz : (z a).1 = (⟨number u a, Nat.lt_succ_of_le ((number_le u a).trans hp)⟩ :
        Fin (K+1)) := Fin.ext (congrFun h a)
    generalize z a = s at hz ⊢
    obtain ⟨n,f⟩ := s
    change n = _ at hz
    subst n
    exact ⟨f,rfl⟩
  choose f hf using he
  let g : Slots u → S := fun j => f j.1 j.2
  refine ⟨g ∘ frame u, ?_⟩
  funext a
  rw [hf a]
  simp only [seatDraw, Function.comp_apply, apply_symm_apply]
  rfl

theorem sum_inputs (u : Occ S p) (hp : p ≤ K) (f : Draw S K → ℝ) :
    ∑ z, (if input z = u.val then f z else 0) = ∑ y, f (seatDraw u hp y) := by
  rw [← sum_filter]
  have h : univ.filter (fun z : Draw S K => input z = u.val) = univ.image (seatDraw u hp) := by
    ext z
    simp only [mem_filter, mem_univ, true_and, mem_image]
    exact ⟨seatDraw_range u hp z, by rintro ⟨y,rfl⟩; rfl⟩
  rw [h, sum_image (seatDraw_injective u hp).injOn]

end Mott
