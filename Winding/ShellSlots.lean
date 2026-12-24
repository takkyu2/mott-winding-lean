module

public import Winding.ShellTravel

/-! # An explicit polynomial bound on resistance at arbitrary active slots -/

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

def address (c : Toss ι) (loc : α → Point) (i : ι) := loc (P.run c (P.left i))

def capacity (c : Toss ι) (loc : α → Point) (N : ℕ) :=
  ∀ x, (univ.filter (fun i => address P c loc i = x)).card ≤ N

variable {N : ℕ}

omit [Fintype α] in
theorem count_slots (hs : capacity P c loc N) {V : Finset ι}
    (hv : ∀ i ∈ V, address P c loc i ∈ U) : V.card ≤ U.card*N :=
  count_by hv (fun x _ => (card_le_card (filter_subset_filter _ (subset_univ V))).trans (hs x))

theorem tickets (hb : P.Built) (hs : shared P c loc) (hn : capacity P c loc N)
    (hr : ∀ x ∈ U₀, Near R p (loc x)) (T : Finset α) :
    (∑ x ∈ T, if P.run c x ∈ U₀ then ticket P x else 0) ≤ 2*((2*R+1:ℕ):ℝ)^3*N := by
  let w (x : α) := if P.run c x ∈ U₀ then ticket P x else 0
  have hv (x) : w x ≤ 1 := by
    unfold w
    split
    · exact (flag_unit _).2
    exact zero_le_one
  have hg (x) (hl : ∀ i, x ≠ P.left i) (hr : ∀ i, x ≠ P.right i) : w x = 0 := by
    have h₀ : ¬∃ i, x = P.left i ∨ x = P.right i := fun ⟨i,h⟩ => h.elim (hl i) (hr i)
    simp [w,ticket,flag_zero h₀]
  let V := univ.filter fun i => address P c loc i ∈ ball R p
  have hi (i) (_ : i ∈ (univ : Finset ι)) :
      w (P.left i)+w (P.right i) ≤ if i ∈ V then (2:ℝ) else 0 := by
    split
    · exact (add_le_add (hv _) (hv _)).trans_eq (by norm_num)
    next h =>
      have hl : P.run c (P.left i) ∉ U₀ := fun hh =>
        h (mem_filter.mpr ⟨mem_univ _,mem_ball.mpr (hr _ hh)⟩)
      have ht : P.run c (P.right i) ∉ U₀ := fun hh =>
        h (mem_filter.mpr ⟨mem_univ _,mem_ball.mpr (by rw [address,hs]; exact hr _ hh)⟩)
      simp [w,hl,ht]
  have hh := (count_slots P hn (U := ball R p) (V := V) fun i h => (mem_filter.mp h).2).trans
    (Nat.mul_le_mul_right _ (ball_card _ _))
  have hz : (V.card:ℝ) ≤ ((2*R+1:ℕ):ℝ)^3*N := by exact_mod_cast hh
  refine le_trans (b := ∑ x, w x) (sum_le_sum_of_subset_of_nonneg (subset_univ T)
    (fun x _ _ => by change 0 ≤ (if P.run c x ∈ U₀ then ticket P x else 0); split; exact ticket_pos P _; exact le_rfl)) ?_
  rw [← sum_inputs P hb w hg]
  exact (sum_le_sum hi).trans (by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_comm _ (2:ℝ),mul_assoc]
    exact mul_le_mul_of_nonneg_left hz zero_le_two)

theorem via_short (hb : P.Built) (ht : loop (P.run c) a₁ = T)
    (h : RoomAt ℓ A E p k)
    (hv : closeEdges P c T loc p (ℓ.b^(460*k))) (hs : shared P c loc)
    (hn : capacity P c loc N) (hC : 0 ≤ C)
    (ha : ∀ x ∈ T, Near (ℓ.b^(460*k)) p (loc x) → clean ℓ A E (loc x) →
      Probe.resistance P T a₁ a₁ x ≤ C)
    {y : α} (hy : y ∈ T) (hi : Near 1 p (loc y)) :
    Probe.resistance P T a₁ a₁ y ≤ (C+54*N)*(ℓ.b:ℝ)^(18*k) := by
  have hk := h.floor
  have hp := h.wide
  have hr : ℓ.b^(6*k)+1 ≤ ℓ.b^(460*k) := by
    have := boost (by omega : 4 ≤ ℓ.b) (show 6*k < 460*k by omega)
    have := pow_pos ℓ.base_pos (6*k)
    omega
  let U := region ℓ A E loc p (ℓ.b^(6*k))
  have hu (x) (hx : x ∈ U) := inner_close (region_mem.mp hx)
  refine (ticket_bound P hb ht hy (region_mem.mpr (h.short hi)) hC ?_).trans
    ((add_le_add le_rfl (tickets P hb hs hn hu T)).trans ?_)
  · intro x hx hj hh
    have hh' := hv _ hx ((hu _ hj).mono (by omega))
    have hz : surface ℓ A E p (ℓ.b^(6*k)) (loc x) :=
      rim_mem.mp ((mem_union.mp (rim_or_inside hj hh')).resolve_left hh)
    exact ha _ hx (hz.near.mono hr) hz.clean
  have hn' : (1:ℝ) ≤ ℓ.b := by exact_mod_cast ℓ.base_pos
  have hq : (((2*ℓ.b^(6*k)+1:ℕ):ℝ))^3 ≤ 27*(ℓ.b:ℝ)^(18*k) := by
    have hh : ((2*ℓ.b^(6*k)+1:ℕ):ℝ) ≤ 3*(ℓ.b:ℝ)^(6*k) := by
      push_cast
      linarith only [one_le_pow₀ hn' (n := 6*k)]
    refine (pow_le_pow_left₀ (by positivity) hh 3).trans_eq ?_
    rw [mul_pow,← pow_mul,show 6*k*3 = 18*k by omega]
    norm_num
  linarith only [mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg N : (0:ℝ) ≤ _),
    mul_le_mul_of_nonneg_left (one_le_pow₀ hn' (n := 18*k)) hC]

end Mott.Wind.Shell
