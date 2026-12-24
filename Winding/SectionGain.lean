module

public import Winding.SectionPrice

/-! # A trial current supported on a favorable section -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind.Probe
set_option synthInstance.maxSize 512

variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  {f g : Perm α} {e x : α} {A B T : Finset α} {U : Finset (Finset α)}


variable (D : Switches ι α) (R : Finset α → ι → ℝ) {δ : ℝ}
  {ρ : α → ℝ} {C₀ : Finset α}

variable {V M C z W : ℝ} {b : ι → ℝ}
  {p : ℕ} [NeZero p] (u : Fin p ↪ α) (d : α → ℝ)

theorem carry_read (v : Finset α → ℝ) (e : α) (A : Finset α) :
    powerIn D (carry R v) d e A = v A * powerIn D R d e A := by
  simp only [powerIn,carry,mul_assoc,mul_sum]

theorem support_paid (a : Fin p) (w : Finset α → ℝ) (f : Perm α) (hδ : 0 < δ)
    (he : ∀ j, powerIn D R d (u j) (loop f (u j)) = w (loop f (u j)))
    (hw : ∀ A, 0 ≤ w A) (hW : 0 ≤ W) {P : Prop}
    (hs : P → 6*δ ≤ netCharge (uniformPin u) (loop f (u a)) ∧ W ≤ w (loop f (u a))) :
    6*δ*W * flag P ≤ pairing D (carry R (withMass δ (uniformPin u))) (uniformPin u) d f := by
  let v := withMass δ (uniformPin u)
  have hn (A) : 0 ≤ v A * w A := mul_nonneg (ramp_pos _ _) (hw A)
  refine le_trans ?_ (pair_ge D (carry R v) u d a (fun A => v A * w A) f
    (fun j => by rw [carry_read,he]) hn)
  by_cases h : P
  · obtain ⟨h₁,h₂⟩ := hs h
    rw [flag_one h,mul_one,show v (loop f (u a)) = 1 from
      ramp_full (by positivity) (by linarith only [h₁]),one_mul]
    exact mul_le_mul h₁ h₂ hW ((pin_law u).nonneg _)
  rw [flag_zero h,mul_zero]
  exact mul_nonneg ((pin_law u).nonneg _) (hn _)

theorem section_gain (hD : D.Built) (a : Fin p) (w : Finset α → ℝ)
    (P : Toss ι → Prop) (hc : 0 ≤ C) (hv : 0 ≤ V) (hm : 0 ≤ M)
    (hb : ∀ A j, |R A j| ≤ b j) (hcap : ∀ j, b j ≤ C) (ht : ∑ j, b j ≤ M)
    (hchange : Changes R V) (hδ : 0 < δ) (hz : 0 ≤ z)
    (he : ∀ c j, powerIn D R d (u j) (loop (D.run c) (u j)) = w (loop (D.run c) (u j)))
    (hw : ∀ A, 0 ≤ w A) (hW : 0 ≤ W)
    (hs : ∀ c, P c → 6*δ ≤ netCharge (uniformPin u) (loop (D.run c) (u a)) ∧
      W ≤ w (loop (D.run c) (u a))) :
    (2*z*(6*δ*W))*(fair ι).law.event P - z^2 * price δ C V M ≤
      (fair ι).law.eval (fun c => Recorder.through Recorder.squares (Recorder.sizeCut p δ)
        u d (D.run c)) := by
  rw [mul_assoc (2*z),Weighted.event_flag,← Weighted.eval_mul _ (6*δ*W)]
  refine le_trans (sub_le_sub ?_ le_rfl) (section_moment D R u d z hD hc hv hm hb hcap ht
    hchange hδ)
  exact mul_le_mul_of_nonneg_left ((fair ι).law.eval_mono fun c _ =>
    support_paid D R u d a w _ hδ (he c) hw hW (hs c)) (by positivity)

end Mott.Wind.Probe
