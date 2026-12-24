module

public import Winding.LevelReturn

/-! # A split test using the actual charge, with no evaluation on short daughters -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Level
set_option synthInstance.maxSize 512

variable {x y v u d L H K b a e R : ℝ} {m n k : ℕ}
variable {δ w : ℝ}
open Probe
variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  (D : Switches ι α) {T : Finset α} {p : α} {c : Toss ι} (h : ι → ℝ) (q : α → ℝ)

variable {ρ : α → ℝ}


def longTest (ρ q : α → ℝ) (δ d : ℝ) (A : Finset α) :=
  if δ < netCharge ρ A then test d (netCharge q A) else 0

def splitTest (ρ q : α → ℝ) (δ L H : ℝ) (n : ℕ) (T B : Finset α) :=
  ∑ k ∈ range n, (spend δ ρ (T \ B) B * longTest ρ q δ (level L k) T -
    fraction δ ρ (T \ B) B * longTest ρ q δ (level L k) (T \ B) +
    fraction δ ρ B (T \ B) * longTest ρ q δ (level L k) B) *
      (amp (level L k) H * netCharge q B)

omit [Fintype α] in
theorem long_eq {A B : Finset α} (hδ : 0 < δ) (ht : 3*δ < netCharge ρ A + netCharge ρ B)
    (d : ℝ) :
    fraction δ ρ A B * longTest ρ q δ d A = share δ (netCharge ρ A) (netCharge ρ B) *
      test d (netCharge q A) := by
  by_cases ha : δ < netCharge ρ A
  · simp [longTest,fraction,ha]
  rw [fraction,share_zero hδ (le_of_not_gt ha) (by linarith),zero_mul,zero_mul]

theorem split_eq (hb : D.Built) (hc : loop (D.run c) p = T)
    (hδ : 0 < δ) (ht : 3*δ < netCharge ρ T) (L H : ℝ) (n : ℕ) :
    twins D T p (splitTest ρ q δ L H n T) =
      twins D T p (payment D (rooted D q p T) ρ δ L H (netCharge q T) n T) := by
  refine twins_congr D fun a ha => ?_
  let B := off D T p a
  have hs : B ⊆ T := sdiff_subset
  have he : flow D T (rooted D q p T) B = netCharge q B :=
    rooted_closed D q hb hc ha.2 hs fun h => (mem_sdiff.mp h).2 (own _ _)
  have hd := ht.trans_eq (mass_add hs).symm
  have hg : netCharge q T - netCharge q B = netCharge q (T \ B) :=
    sub_eq_of_eq_add (mass_add hs).symm
  unfold splitTest payment shared
  refine sum_congr rfl fun k _ => ?_
  rw [he,hg,long_eq q hδ hd,long_eq q hδ (by rw [add_comm]; exact hd)]
  rw [longTest,ite_eq_left (show δ < netCharge ρ T by linarith)]
  rfl

theorem split_positive (hb : D.Built) (hc : loop (D.run c) p = univ)
    (hL : 0 < L) (hK : 0 < K) (ha : 0 < a)
    (hH : halfNorm D (rooted D q p univ) univ = H) (hm : L ≤ a*H)
    (hρ : Distribution ρ) (hδ : 0 < δ) (hw : 3*δ < w) (ht : w ≤ netCharge ρ univ)
    (hk : ∀ x y, resistance D univ p x y ≤ K)
    (hx : netCharge q univ ^ 2 ≤ tolerance a K w ^ 2*L) :
    ∀ᶠ n : ℕ in atTop, chance D univ p * (w * factor a K) ≤
      twins D univ p (splitTest ρ q δ L H n univ) := by
  simp_rw [split_eq D q hb hc hδ (hw.trans_le ht)]
  exact payment_positive D _ hb hc hL hK ha hH hm hρ (by linarith) ht
    (fun x y _ _ => hk x y) (fun x _ _ => hk p x) δ hx

end Mott.Wind.Level
