module

public import Winding.MobileRisk

/-! # A sum-of-squares certificate for the loss rate of one switch -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Mobile
set_option synthInstance.maxSize 512

open Probe Level Detect Freeze
variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  {f : Perm α} {A B T C : Finset α} {i j : ι} {a b : Toss ι} {p : α}
  (D : Switches ι α) (q : α → ℝ) {ρ : α → ℝ} {δ L v z K w : ℝ}
  (J : Finset α → Finset ι)
  {R : ℝ} {β : Type} {c : Toss ι}
theorem split_norm (hb : D.Built) (hc : loop (D.run c) p = T) :
    twins D T p (fun C => netCharge q C ^ 2) = chance D T p * powerAt D q p T := by
  rw [← power_eq]
  refine Eq.trans ?_ (Probe.isometry D hb hc (rooted D q p T))
  refine twins_congr D fun x hx => ?_
  have hn : p ∉ off D T p x := fun h => (mem_sdiff.mp h).2 (own _ _)
  exact congrArg (· ^ 2) (rooted_closed D q hb hc hx.2 sdiff_subset hn).symm

theorem split_squares (hb : D.Built) (hc : loop (D.run c) p = T)
    (I : Finset β) (u : β → α → ℝ) (f : Finset α → ℝ)
    (he : ∀ c, Twin (D.run c) T p →
      f (off D T p c) ≤ ∑ i ∈ I, netCharge (u i) (off D T p c) ^ 2) :
    twins D T p f ≤ chance D T p * ∑ i ∈ I, powerAt D (u i) p T := by
  refine (twins_mono D (G := fun C => ∑ i ∈ I, netCharge (u i) C ^ 2) he).trans_eq ?_
  rw [twins_sum D T p I (fun i C => netCharge (u i) C ^ 2),mul_sum]
  exact sum_congr rfl fun i _ => split_norm D (u i) hb hc

omit [Fintype ι] in
theorem risk_squares (hb : D.Built) (hc : loop (D.run a) p = T)
    (j : J T) (I : Finset β) (u : β → α → ℝ)
    (he : ∀ c, let E := circuit D (J T) a
      Twin (E.run c) T p → j.val ∉ J (loop (E.run c) p) →
      1 ≤ ∑ i ∈ I, netCharge (u i) (off E T p c) ^ 2) :
    risk D J p T a j ≤ ∑ i ∈ I, powerAt (circuit D (J T) a) (u i) p T := by
  let E := circuit D (J T) a
  have hh : loop (E.run (Freeze.slice (J T) a)) p = T := Freeze.realized D hc _
  rw [risk,div_le_iff₀ (chance_pos E hh),mul_comm]
  refine split_squares E (circuit_built D hb _ _) hh I u (gone J T j) ?_
  intro b ht
  have ht' : T \ off E T p b = loop (E.run b) p := by
    rw [off,Finset.sdiff_sdiff_eq_self ht.1]
  rw [gone,ht']
  by_cases hz : j.val ∉ J (loop (E.run b) p)
  · rw [flag_one hz]
    exact he b ht hz
  rw [flag_zero hz]
  exact sum_nonneg fun i _ => sq_nonneg _

def priceAt (ρ : α → ℝ) (p : α) (δ : ℝ) (R : ℝ) :=
  ∀ (T : Finset α) (a : Toss ι), loop (D.run a) p = T → 3*δ < netCharge ρ T →
    ∀ j : J T, risk D J p T a j ≤ R

theorem price_le (hδ : 0 < δ) (hL : 0 < L) (hR : 0 ≤ R) (hs : priceAt D J ρ p δ R) :
    damage D q J ρ p δ L ≤ R := by
  rw [damage_eq D q J ρ p hδ]
  exact Weighted.eval_upper _ (fair ι).total fun a _ =>
    average_le D q J ρ p hδ hL hR _ a (hs _ _ rfl)

end Mott.Wind.Mobile
