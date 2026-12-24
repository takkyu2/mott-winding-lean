module

public import Winding.FockVector

/-! # Isometry and the constant term for one excitation -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Fock
set_option synthInstance.maxSize 512

open Probe
variable {κ : Type} [Fintype κ] [LinearOrder κ] {ι : Type}
variable (F : Frame ι κ) {i j : ι}
variable [Fintype ι] [DecidableEq ι]

theorem ip_vac (X : State κ) : ip vac X = X (zeroBits κ) := by
  rw [ip,sum_eq_single_of_mem (zeroBits κ) (mem_univ _)]
  · rw [vac,flag_one rfl,one_mul]
  intro x _ hn
  simp [vac,flag_zero hn]

theorem vac_unit : ip (vac : State κ) vac = 1 := by
  rw [ip_vac,vac,flag_one rfl]

theorem embed_ip (v : κ → ℝ) (f g : Toss ι → ℝ) :
    ip (embed F v f) (embed F v g) =
      norm v * ∑ a, weight F a (blade v vac) * f a * g a := by
  rw [embed,embed,blade_ip,lift_ip]

theorem embed_zero (v : κ → ℝ) (g : Toss ι → ℝ) :
    embed F v g (zeroBits κ) = -(∑ a, weight F a (blade v vac) * g a) := by
  rw [← ip_vac (embed F v g),embed,ip_swap,ip_blade,lift,ip_swap,ip_sum]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  rw [ip_smul,project_single,mul_comm]

theorem norm_weights (v : κ → ℝ) :
    ∑ a, weight F a (blade v vac) = norm v := by
  rw [weights,blade_ip,vac_unit,mul_one]

variable {β : Type} {b : Finset β} {m : β → ℝ} {s : β → Finset ι} {R : ℝ}

omit [DecidableEq ι] [Fintype ι] in
theorem site_budget (hr : 0 ≤ R)
    (h : ∀ i, ∑ a ∈ b, m a * flag (i ∈ s a) ≤ R) (j : κ) :
    ∑ a ∈ b, m a * flag (j ∈ (s a).image F.site) ≤ R := by
  by_cases hj : ∃ i, F.site i = j
  · obtain ⟨i,rfl⟩ := hj
    simpa using h i
  have hn (a : β) : j ∉ (s a).image F.site := fun hv =>
    let ⟨i,_,he⟩ := mem_image.mp hv
    hj ⟨i,he⟩
  simp only [flag_zero (hn _),mul_zero,sum_const_zero]
  exact hr

end Mott.Wind.Fock
