module

public import Winding.FockMoment

/-! # A Bessel inequality with twice the incidence bound for partial observations -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Fock
set_option synthInstance.maxSize 512

open Probe
variable {κ : Type} [Fintype κ] [LinearOrder κ] {ι : Type}
variable (F : Frame ι κ) {i j : ι}
variable [Fintype ι] [DecidableEq ι]

def Budget (w : Toss ι → ℝ) : Prop :=
  ∀ {β : Type} (b : Finset β) (m : β → ℝ) (s : β → Finset ι) {R : ℝ},
    (∀ t ∈ b, 0 ≤ m t) → 0 ≤ R → (∀ i, ∑ t ∈ b, m t * flag (i ∈ s t) ≤ R) →
    ∀ (f : Toss ι → ℝ) (g : β → Toss ι → ℝ),
    (∀ t ∈ b, Looks (s t) (g t)) → (∀ t ∈ b, ∑ a, w a * g t a = 0) →
    (∀ t ∈ b, ∑ a, w a * f a * g t a = ∑ a, w a * g t a * g t a) →
    ∑ t ∈ b, m t * (∑ a, w a * g t a * g t a) ≤ 2 * R * ∑ a, w a * f a * f a

theorem frame_budget (v : κ → ℝ) (hv : 0 < norm v) :
    Budget (weight F · (blade v vac)) := by
  intro β b m s R hm hR hr f g hg hz he
  have h := vector_bessel (s := fun t => (s t).image F.site) hm hR
    (site_budget F hR hr) (embed F v f) (fun t => embed F v (g t))
    (fun t ht => embed_band F v (hg t ht))
    (fun t ht => by rw [embed_zero,hz t ht,neg_zero])
  simp only [embed_ip] at h
  apply le_of_mul_le_mul_left _ hv
  rw [mul_sum,mul_left_comm (norm v) (2*R)]
  refine le_trans (le_of_eq (sum_congr rfl fun t ht => ?_)) h
  rw [he t ht]
  ring

theorem budget_of_frame (v : κ → ℝ) (hv : 0 < norm v)
    (w : Toss ι → ℝ) {c : ℝ} (hc : 0 < c)
    (hw : ∀ a, weight F a (blade v vac) = c * w a) : Budget w := by
  intro β b m s R hm hR hr f g hg hz he
  have h := frame_budget F v hv b m s hm hR hr f g hg
    (fun t ht => by simp_rw [hw,mul_assoc,← mul_sum,hz t ht,mul_zero])
    (fun t ht => by simp_rw [hw,mul_assoc c,← mul_sum,he t ht])
  simp only [hw,mul_assoc c,← mul_sum] at h
  apply le_of_mul_le_mul_left _ hc
  rw [mul_sum,mul_left_comm c (2*R)]
  refine le_trans (le_of_eq (sum_congr rfl fun t ht => ?_)) h
  exact mul_left_comm _ _ _

end Mott.Wind.Fock
