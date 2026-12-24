module

public import Winding.ProbeMoment
public import Winding.RecordTime

/-! # The physical section gives unit mass on all real particles -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind.Probe
set_option synthInstance.maxSize 512

variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  {f g : Perm α} {e x : α} {A B T : Finset α} {U : Finset (Finset α)}


variable (D : Switches ι α) (R : Finset α → ι → ℝ) {δ : ℝ}
  {ρ : α → ℝ} {C₀ : Finset α}


variable {p : ℕ} [NeZero p] (u : Fin p ↪ α) (d : α → ℝ)

def uniformPin (u : Fin p ↪ α) (x : α) : ℝ :=
  ∑ a, if u a = x then (p:ℝ)⁻¹ else 0

omit [Fintype α] [NeZero p] in
theorem uniform_nonneg (x : α) : 0 ≤ uniformPin u x :=
  sum_nonneg fun _ _ => by split <;> positivity

omit [Fintype α] [NeZero p] in
theorem uniform_size (A : Finset α) :
    netCharge (uniformPin u) A = (sectionLabels u A).card / (p:ℝ) := by
  rw [netCharge]
  simp only [uniformPin]
  rw [sum_comm]
  simp only [sum_ite_eq,← sum_filter,sum_const,nsmul_eq_mul,div_eq_mul_inv]
  rfl

theorem pin_law : Distribution (uniformPin u) := by
  refine ⟨uniform_nonneg u,?_⟩
  change netCharge (uniformPin u) univ ≤ 1
  rw [uniform_size]
  simp [sectionLabels,NeZero.ne p]

omit [NeZero p] in
theorem pin_sum (q : α → ℝ) :
    ∑ x, uniformPin u x * q x = ∑ j, (p:ℝ)⁻¹ * q (u j) := by
  simp only [uniformPin,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp

theorem long_read (δ : ℝ) (f : Perm α) :
    longSelf δ (uniformPin u) d f ≤
      Recorder.through Recorder.squares (Recorder.sizeCut p δ) u d f := by
  unfold longSelf Recorder.through
  refine sum_le_sum fun A _ => ?_
  split
  next ha =>
    rw [uniform_size,lt_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos p) : (0:ℝ) < p)] at ha
    rw [Recorder.sizeCut,ite_eq_left ha.le,one_mul]
    exact le_rfl
  exact mul_nonneg (Recorder.cut_pos _ _ _) (sq_nonneg _)

omit [NeZero p] in
theorem pair_as_loops (f : Perm α) (w : Finset α → ℝ)
    (he : ∀ a, powerIn D R d (u a) (loop f (u a)) = w (loop f (u a))) :
    pairing D R (uniformPin u) d f =
      ∑ A ∈ loops f, netCharge (uniformPin u) A * w A := by
  rw [pairing,mass_sum,pin_sum u (fun x => powerIn D R d x (loop f x)),pin_sum]
  exact sum_congr rfl fun a _ => by rw [he]

theorem pair_ge (a : Fin p) (w : Finset α → ℝ) (f : Perm α)
    (he : ∀ j, powerIn D R d (u j) (loop f (u j)) = w (loop f (u j)))
    (hw : ∀ A, 0 ≤ w A) :
    netCharge (uniformPin u) (loop f (u a)) * w (loop f (u a)) ≤
      pairing D R (uniformPin u) d f := by
  rw [pair_as_loops D R u d f w he]
  exact single_le_sum (f := fun A => netCharge (uniformPin u) A * w A)
    (fun A _ => mul_nonneg ((pin_law u).nonneg A) (hw A)) (listed f _)

end Mott.Wind.Probe
