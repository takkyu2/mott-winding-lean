module

public import Winding.MobileThird

/-! # Expressing the remainder as a conditional variance at the smaller union -/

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
  {M S V : Finset ι} {U : Finset α} {d : ℝ}
def common (U C : Finset α) := J (U ∪ C) ∩ gates D U

def margin (ρ : α → ℝ) (δ : ℝ) (U C : Finset α) (a : Toss ι) :=
  withMass δ ρ U ^ 2 * flag (admitted (circuit D (J (U ∪ C)) a) (U ∪ C))

def correction (ρ : α → ℝ) (p : α) (δ L : ℝ) (n : ℕ) (a : Toss ι) (U C : Finset α) :=
  Freeze.variation D q U p (common D J U C) (J U) L n a * margin D J ρ δ U C a

theorem remainder_skip (ρ : α → ℝ) (hδ : 0 < δ) (d : ℝ) (a : Toss ι)
    (ha : p ∉ A) (hb : p ∉ B) (C : Finset α) :
    remainder D q J ρ p δ d a A B C = 0 := by
  have hn : p ∉ A ∪ B := by simp [ha,hb]
  let E := circuit D (J (A ∪ B ∪ C)) a
  dsimp only [remainder,between,ray]
  rw [scan_absent D q J ρ hδ d hn,beam_zero E q d ((selection E ρ p hδ).absent hn)]
  simp [bridge]

theorem remainder_symm (ρ : α → ℝ) (p : α) (δ d : ℝ) (a : Toss ι) (A B C : Finset α) :
    remainder D q J ρ p δ d a B A C = remainder D q J ρ p δ d a A B C := by
  dsimp only [remainder]
  rw [union_comm B A,between_swap D _ A B,between_swap (circuit D _ _) _ A B]
  ring

theorem correction_zero (ρ : α → ℝ) (δ L : ℝ) (n : ℕ) (hn : ¬Twin (D.run a) U p)
    (C : Finset α) : correction D q J ρ p δ L n a U C = 0 := by
  simp [correction,Freeze.variation,power,daughter,hn]

theorem correction_eq (hb : D.Built) (hr : Rule D J) (ρ : α → ℝ) (p : α)
    (hδ : 0 < δ) (L : ℝ) (n : ℕ) (a : Toss ι)
    (hB : B ∈ (loops (D.run a)).erase (loop (D.run a) p)) (C : Finset α) :
    let A := loop (D.run a) p
    ∑ k ∈ range n, remainder D q J ρ p δ (level L k) a A B C =
      correction D q J ρ p δ L n a (A ∪ B) C := by
  let A := loop (D.run a) p
  have hd : Disjoint A B := (disjoint_of_other hB).symm
  have hm := (mem_erase.mp hB).2
  have hx : off D (A ∪ B) p a = B := sdiff_ab hd
  have ht : Twin (D.run a) (A ∪ B) p := ⟨subset_union_left,by change off D (A ∪ B) p a ∈ _; rwa [hx]⟩
  dsimp only [correction,Freeze.variation]
  rw [sum_mul]
  refine sum_congr rfl fun k _ => ?_
  dsimp only [remainder]
  rw [scan_between D q J hb hr ρ hδ (own _ _) (listed _ _) hm hd,
    ray_between D q hb ρ hδ (own _ _) (listed _ _) hm hd,
    power,daughter,ite_eq_left ht,hx]
  unfold beat common margin
  ring

theorem remainder_expand (hb : D.Built) (hr : Rule D J) (ρ : α → ℝ) (p : α)
    (hδ : 0 < δ) (L : ℝ) (n : ℕ) (a : Toss ι) :
    ∑ k ∈ range n, triAll (D.run a) (remainder D q J ρ p δ (level L k) a) =
      2 * ∑ U, ∑ C ∈ outside (D.run a) U, correction D q J ρ p δ L n a U C := by
  rw [third_comm (D.run a) (range n) (fun k => remainder D q J ρ p δ (level L k) a)]
  exact rooted_triples _ p _ _
    (fun A B C ha hb => sum_eq_zero fun k _ => remainder_skip D q J ρ hδ _ a ha hb C)
    (fun A B C => sum_congr rfl fun k _ => remainder_symm D q J ρ p δ _ a A B C)
    (fun _ hB C => correction_eq D q J hb hr ρ p hδ L n a hB C)
    (fun _ hn C => correction_zero D q J ρ δ L n hn C)

end Mott.Wind.Mobile
