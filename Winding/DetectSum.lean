module

public import Winding.DetectProfit
public import Winding.SecondBound
public import Winding.PinWeights
public import Winding.RootAverage

/-! # Rooted reindexing of the ordered pair integral -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Detect
set_option synthInstance.maxSize 512

open Probe Level
variable {δ w v L H K a x y b : ℝ} {m n : ℕ}
variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  {f : Perm α} {p : α} {A B T : Finset α}
  (D : Switches ι α) {c : Toss ι} (h : ι → ℝ) (q : α → ℝ) {ρ : α → ℝ}

theorem root_sum (f : Perm α) (p : α) (F : Finset α → ℝ)
    (h0 : ∀ A, p ∉ A → F A = 0) :
    ∑ A ∈ loops f, F A = F (loop f p) := by
  rw [sum_eq_single_of_mem _ (listed f p)]
  exact fun A ha hn => h0 A fun hp => hn (identify ha hp).symm

def sides (f : Perm α) (p : α) (F : Bifun α) :=
  ∑ B ∈ (loops f).erase (loop f p), F (loop f p) B

theorem rooted_pairs (f : Perm α) (p : α) (F : Bifun α)
    (h0 : ∀ A B, p ∉ A → p ∉ B → F A B = 0) :
    pairAll f F = sides f p (fun A B => F A B + F B A) := by
  let G := fun A B : Finset α => if p ∈ A then F A B else 0
  let J := fun A B : Finset α => if p ∈ A then F B A else 0
  have he : pairAll f F = pairAll f (fun A B => G A B + J B A) := by
    refine pair_congr fun A B ha hb hn => ?_
    by_cases hx : p ∈ A
    · simp only [G,J,hx,ite_true,ite_eq_right (disjoint_left.mp (distinct_loops ha hb hn) hx),
        add_zero]
    by_cases hy : p ∈ B
    · simp [G,J,hx,hy]
    simp [G,J,hx,hy,h0 A B hx hy]
  rw [he,pair_add,pair_swap f J,← pair_add,pairAll,root_sum f p]
  · simp only [G,J,ite_eq_left (own f p),sides]
  intro A hx
  simp [G,J,hx]

theorem pairs_symmetric (f : Perm α) (p : α) (F : Bifun α)
    (h0 : ∀ A B, p ∉ A → p ∉ B → F A B = 0)
    (hs : ∀ A B, F B A = F A B) :
    pairAll f F = 2 * sides f p F := by
  rw [rooted_pairs f p F h0,sides,sides,mul_sum]
  exact sum_congr rfl fun B _ => by rw [two_mul,hs (loop f p) B]

theorem mean_one (p : α) (F : Finset α → ℝ) :
    ∑ T, F T * chance D T p = (fair ι).law.eval fun c => F (loop (D.run c) p) := by
  simp_rw [chance,Weighted.event_flag,← Weighted.eval_mul]
  rw [← Weighted.eval_sum _ univ (fun T c => F T * flag (loop (D.run c) p = T))]
  exact Weighted.eval_congr _ fun c _ => by simp [flag,mul_ite]

theorem mean_two (p : α) (F : Bifun α) :
    ∑ T, twins D T p (F T) = (fair ι).law.eval fun c =>
      sides (D.run c) p (fun A B => F (A ∪ B) B) := by
  simp only [sides,partner_index,twins,off]
  exact (Weighted.eval_sum _ univ
    (fun T c => if Twin (D.run c) T p then F T (T \ loop (D.run c) p) else 0)).symm

end Mott.Wind.Detect
