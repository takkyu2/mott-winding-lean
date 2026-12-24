module

public import Winding.PinTransfer

/-! # An explicit probability estimate for a high-energy observed split -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Pinned
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] {f g : Perm α} {x y z : α} {P B : Finset α} (q : α → ℝ)
open Probe
variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : Switches ι α) (h : ι → ℝ)
variable {i : ι} {c : Toss ι}

variable {K u H v z : ℝ}
def spike (q : α → ℝ) (y : α) (u H : ℝ) (B : Finset α) :=
  cutFlag y B * flag (u*H ≤ netCharge q B ^ 2)

omit [Fintype α] in
theorem tail_point (hK : 0 < K) (hH : 0 < H) (hu : 0 < u) (y : α) (B : Finset α) :
    (12*u*K*H) * separated q y B ≤ u^2 * netCharge q B ^ 4 +
      ((12*u^2*K*H^2) * cutFlag y B + (6*K*H)^2 * spike q y u H B) := by
  unfold separated spike cutFlag netCharge
  by_cases hy : y ∈ B
  · rw [ite_eq_left hy,flag_one hy,one_mul]
    by_cases hw : u*H ≤ (∑ z ∈ B, q z) ^ 2
    · rw [flag_one hw]
      linarith only [sq_nonneg (u * (∑ z ∈ B, q z)^2 - 6*K*H),
        (by positivity : 0 < 12*u^2*K*H^2)]
    rw [flag_zero hw]
    linarith only [mul_le_mul_of_nonneg_left (le_of_not_ge hw)
      (by positivity : 0 ≤ 12*u*K*H), (by positivity : 0 ≤ u^2 * (∑ z ∈ B, q z)^4)]
  rw [ite_eq_right hy,flag_zero hy,zero_mul,mul_zero,mul_zero,mul_zero,add_zero,add_zero]
  positivity

theorem spike_mass (hb : D.Built) (hc : loop (D.run c) (D.left i) = univ)
    (hK : 0 < K) (hk : ∀ x y, signed D univ h x ≠ 0 → signed D univ h y ≠ 0 →
       resistance D univ (D.left i) x y ≤ K)
    (ht : halfNorm D h univ = H) (hH : 0 < H) (hu : 0 < u)
    (hl : 4 * u * H * chance D univ (D.left i) ≤ exposed D h i) :
    u^2 * chance D univ (D.left i) ≤
      6*K * twins D univ (D.left i) (spike (signed D univ h) (D.right i) u H) := by
  let r := signed D univ h
  have he := resistance_fourth D h hb hc hk
  rw [ht] at he
  have hs := twins_mono D (e := D.left i) (T := univ)
    (F := fun B => 12*u*K*H * separated r (D.right i) B)
    (G := fun B => u^2 * netCharge r B ^ 4 + (12*u^2*K*H^2 * cutFlag (D.right i) B +
      (6*K*H)^2 * spike r (D.right i) u H B)) (fun _ _ => tail_point r hK hH hu _ _)
  rw [twins_mul,twins_add,twins_add,twins_mul,twins_mul,twins_mul,cut_mass D hb] at hs
  simp only [netCharge,r,signed_sum] at hs
  rw [visible_energy D _ hb hc] at hl
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 6*K*H^2)
  linarith only [hs,mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 6*u*K*H),
    mul_le_mul_of_nonneg_left he (sq_nonneg u)]

end Mott.Wind.Pinned
