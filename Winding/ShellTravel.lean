module

public import Winding.ShellTicket

/-! # Reaching a clean boundary without paying for idle stretches of the clock -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Shell
set_option synthInstance.maxSize 512

open BoxGrid Atlas Plots
set_option exponentiation.threshold 4096
variable {H L g u z b k n r m a l d S R j t : ℕ} {ℓ : Layout H} {X Y Z x y p : Point}
  {U V W D I : Finset Point} {A E G : Point → Prop}
variable {F : ℕ → Point → Prop} {f e : Point → ℝ} {σ v w C : ℝ}
  {β : Type} {J : Finset β} {a₀ : β → Point}
open Mobile Probe Level Detect
variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  (P : Switches ι α) (q : α → ℝ) {a₁ : α} {c : Toss ι} {j₀ : ι}
  {T U₀ V₀ : Finset α} {w₀ : α → ℝ} {loc : α → Point}

theorem tour_diff {f : Perm α} (ht : loop f a₁ = T) {y : α} (hy : y ∈ T)
    (v : α → ℝ) : v y - v a₁ =
      ∑ x ∈ T, interval f y a₁ (f x) * (v (f x) - v x) := by
  have hs : f.SameCycle a₁ y := mem_loop.mp (ht.symm ▸ hy)
  have hp : a₁ ∈ T := ht ▸ own _ _
  have hv := loop_sum (show T ∈ loops f from ht ▸ listed _ _)
    (fun x => interval f y a₁ x * v x)
  simp only [mul_sub,sum_sub_distrib]
  rw [hv]
  simp_rw [interval_step hs,sub_mul,add_mul,ite_mul,one_mul,zero_mul,sum_sub_distrib,
    sum_add_distrib,sum_ite_eq',ite_eq_left hp,ite_eq_left hy]
  ring

theorem growth_along {f : Perm α} (ht : loop f a₁ = T) {y : α} (hy : y ∈ T)
    (v r : α → ℝ) (hr : ∀ x ∈ T, 0 ≤ r x)
    (hi : ∀ x ∈ T, v (f x) - v x ≤ r x) :
    v y - v a₁ ≤ ∑ x ∈ T, r x := by
  rw [tour_diff ht hy]
  refine sum_le_sum fun x hx => ?_
  rw [interval]
  split
  · rw [zero_mul]; exact hr _ hx
  exact (mul_le_mul_of_nonneg_left (hi _ hx) (flag_nonneg _)).trans
    (mul_le_of_le_one_left (hr _ hx) (flag_unit _).2)

theorem resistance_self (p : α) (T : Finset α) (x : α) : Probe.resistance P T p x x = 0 := by
  have he : cutTest x x = (fun _ => 0) := by funext A; rw [cut_sq,sub_self]; norm_num
  rw [Probe.resistance,he,twins]
  simp [Weighted.const_eval _ (fair ι).total]

theorem ticket_bound (hb : P.Built) (hc : loop (P.run c) a₁ = T)
    {y : α} (hy : y ∈ T) (hi : y ∈ U₀) (hC : 0 ≤ C)
    (ht : ∀ x ∈ T, P.run c x ∈ U₀ → x ∉ U₀ → Probe.resistance P T a₁ a₁ x ≤ C) :
    Probe.resistance P T a₁ a₁ y ≤ C +
      ∑ x ∈ T, if P.run c x ∈ U₀ then ticket P x else 0 := by
  let r := Probe.resistance P T a₁ a₁
  let v (x : α) := if x ∈ U₀ then max (r x - C) 0 else 0
  have hp : v a₁ = 0 := by simp [v,r,resistance_self,max_eq_right (neg_nonpos.mpr hC)]
  have hv (x : α) : 0 ≤ v x := by unfold v; split <;> simp
  have hh (x) (hx : x ∈ T) : v (P.run c x) - v x ≤
      (if P.run c x ∈ U₀ then ticket P x else 0) := by
    have hn := hv x
    have he : r (P.run c x) ≤ r x + ticket P x :=
      (resistance_triangle P hc _ x _).trans (add_le_add le_rfl (resistance_step P hb hc hx))
    by_cases h : P.run c x ∈ U₀
    · rw [ite_eq_left h,sub_le_iff_le_add]
      have h₁ : v (P.run c x) = max (r (P.run c x) - C) 0 := ite_eq_left h
      rw [h₁,max_le_iff]
      refine ⟨?_,add_nonneg (ticket_pos P _) hn⟩
      by_cases h' : x ∈ U₀
      · have hm : r x - C ≤ v x := (le_max_left _ _).trans_eq (ite_eq_left h').symm
        linarith only [he,hm]
      have hm : r x ≤ C := ht _ hx h h'
      linarith only [he,hm,hn]
    have h₁ : v (P.run c x) = 0 := ite_eq_right h
    rw [h₁,ite_eq_right h]
    exact sub_nonpos.mpr hn
  have hh' := growth_along hc hy v _ (fun x _ => by split; exact ticket_pos P _; exact le_rfl) hh
  rw [hp,sub_zero] at hh'
  have hym : r y - C ≤ v y := (le_max_left _ _).trans_eq (ite_eq_left hi).symm
  exact (sub_le_iff_le_add'.mp (hym.trans hh'))

end Mott.Wind.Shell
