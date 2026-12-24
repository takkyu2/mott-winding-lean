module

public import Winding.Poisson

/-! # Equality with the forward Dirichlet energy of the closed kernel -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind

variable {α : Type} [Fintype α] {f g : Perm α} {x y z e u v : α}
  {A B S : Finset α} {q d : α → ℝ}
variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : Switches ι α)
  {i : ι} {c : Toss ι}

def kernelEnergy (B : Finset α) (q p : α → ℝ) :=
  ∑ x ∈ B, ∑ y ∈ B, closedKernel D B x y * (q x + p y - p x)^2

omit [Fintype α] in
theorem forward_equation (hc : closes D B c) (q p : α → ℝ) (hx : x ∈ B) :
    (∑ y ∈ B, closedKernel D B x y * (q x + p y - p x) = 0) ↔
      p x - kernelAverage D B p x = q x := by
  simp only [mul_sub,mul_add,sum_sub_distrib,sum_add_distrib]
  rw [← sum_mul,← sum_mul,(conditional_kernel D hc).2.1 x hx,one_mul,one_mul]
  unfold kernelAverage
  constructor <;> intro h <;> linarith only [h]

omit [Fintype α] in
theorem kernel_square (hc : closes D B c) {p : α → ℝ}
    (hx : x ∈ B) (hp : p x - kernelAverage D B p x = q x) :
    ∑ y ∈ B, closedKernel D B x y * (q x + p y - p x)^2 =
      kernelAverage D B (fun y => p y ^ 2) x - (p x - q x)^2 := by
  calc
    _ = ∑ y ∈ B, (closedKernel D B x y * p y ^ 2 -
        2 * (p x - q x) * (closedKernel D B x y * p y) +
        closedKernel D B x y * (p x - q x)^2) := by
      exact sum_congr rfl fun y _ => by ring
    _ = _ := by
      rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,(conditional_kernel D hc).2.1 x hx]
      have ht : kernelAverage D B p x = p x - q x := by linarith only [hp]
      unfold kernelAverage at *
      rw [ht]
      ring

theorem kernel_energy_eq (hb : D.Built) (hc : loop (D.run c) e = B)
    (hq : ∑ z ∈ B, q z = 0) {p : α → ℝ}
    (hp : ∀ x ∈ B, p x - kernelAverage D B p x = q x) :
    kernelEnergy D B q p = energy D B e q := by
  have hi : B ∈ loops (D.run c) := hc ▸ listed _ _
  have ht : closes D B c := fun x hx => (loop_closed hi x).mpr hx
  have hh := adjoint_identity D hb hc hq p
  rw [sum_congr rfl (fun x hx => congrArg (entering D B e q x * ·) (hp x hx))] at hh
  rw [kernelEnergy,sum_congr rfl (fun x hx => kernel_square D ht hx (hp x hx)),
    sum_sub_distrib,kernelAverage_sum D ht,← sum_sub_distrib,energy_formula D hb hc hq]
  calc
    _ = 2 * (∑ x ∈ B, q x * p x) - ∑ x ∈ B, q x^2 := by
      rw [mul_sum,← sum_sub_distrib]
      exact sum_congr rfl fun x _ => by ring
    _ = _ := by
      rw [← hh,mul_sum,← sum_sub_distrib]
      exact sum_congr rfl fun x _ => by unfold entering; ring

/-- Existence, uniqueness up to an additive constant on B, and the value of
the energy for *any* solution of the forward row Poisson equations. -/
theorem forward_energy (hb : D.Built) (c : Toss ι) (e : α) (d : α → ℝ) :
    let B := loop (D.run c) e
    let q := centered B e d
    let solves := fun p : α → ℝ => ∀ x ∈ B,
      ∑ y ∈ B, closedKernel D B x y * (q x + p y - p x) = 0
    (∃ p, solves p) ∧ (∀ p r, solves p → solves r → ∃ k : ℝ, ∀ x ∈ B, p x - r x = k) ∧
      ∀ p, solves p → kernelEnergy D B q p = markedEnergy D d e c := by
  have ht : closes D (loop (D.run c) e) c :=
    fun x hx => (loop_closed (listed _ _) x).mpr hx
  have hq := centered_sum (own (D.run c) e) d
  obtain ⟨p,_,hp⟩ := forward_solution D hb (e := e) (c := c) rfl hq
  dsimp only
  refine ⟨⟨p,fun x hx => (forward_equation D ht _ p hx).mpr (hp x hx)⟩,?_,?_⟩
  · intro p r hp hr
    exact forward_unique D hb (c := c) (e := e) rfl
      (fun x hx => (forward_equation D ht _ p hx).mp (hp x hx))
      (fun x hx => (forward_equation D ht _ r hx).mp (hr x hx))
  intro p hp
  exact kernel_energy_eq D hb (c := c) (e := e) rfl hq
    (fun x hx => (forward_equation D ht _ p hx).mp (hp x hx))

end Mott.Wind
