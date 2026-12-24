module

public import Mott.AtCut

/-! # Physical sites of the input ports and all their destinations -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {p n m : ℕ}

variable {S : Type} [Fintype S] [DecidableEq S] {K : ℕ} {hp : p ≤ K}
  {z : Film S K n m} {π : Reel p n m}


theorem Closed.next {z : Film S K n m} (h : Closed z) (t : Stamp n m) :
    arrive (z t.1 t.2) = input (z (tick n m t).1 (tick n m t).2) := by
  obtain ⟨j,i⟩ := t
  cases i using Fin.lastCases with
  | cast i => rw [tick_middle]; exact h.1.2 j i
  | last =>
    rw [tick_edge]
    cases j using Fin.lastCases with
    | cast j => simp only [rotate_mid]; exact h.1.1 j
    | last => simp only [finRotate_last]; exact h.2

theorem Closed.pop (h : Closed z) (h₀ : ∑ x, initial z x = p) (t : Stamp n m) :
    ∑ x, input (z t.1 t.2) x = p := by
  refine tick_induction (A := fun t => ∑ x, input (z t.1 t.2) x = p) h₀ ?_ t
  intro t _ ht
  rw [← h.next t,conserve_draw,ht]

structure Chart (hp : p ≤ K) (z : Film S K n m) where
  profile : Stamp n m → Occ S p
  dest : Port p n m → S
  showDraw : ∀ t, seatDraw (profile t) hp (fun i => dest (t,i)) = z t.1 t.2
  target : ∀ t, arrive (z t.1 t.2) = (profile (tick n m t)).val

def Closed.chart (hz : Closed z) (hp : p ≤ K) (h₀ : ∑ x, initial z x = p) :
    Chart hp z :=
  let prof : Stamp n m → Occ S p := fun t => ⟨input (z t.1 t.2),hz.pop h₀ t⟩
  have h (t) : ∃ y, seatDraw (prof t) hp y = z t.1 t.2 :=
    seatDraw_range (prof t) hp (z t.1 t.2) rfl
  ⟨prof,fun a => (h a.1).choose a.2,fun t => (h t).choose_spec,hz.next⟩

namespace Chart
variable (D : Chart hp z)

def site (a : Port p n m) := place (D.profile a.1) a.2

theorem source (t : Stamp n m) : input (z t.1 t.2) = (D.profile t).val := by
  rw [← D.showDraw t]; rfl

theorem profile_eq (t : Stamp n m) : occupation (fun i => D.site (t,i)) = D.profile t :=
  occupation_place (D.profile t)

def Follows (π : Reel p n m) := ∀ a, D.site (dial π a) = D.dest a

theorem routing_stamp (t : Stamp n m) (σ : Wiring p) :
    routing hp (z t.1 t.2) σ =
      if ∀ i, D.site (tick n m t,σ i) = D.dest (t,i) then
        1 / (seamFactor (D.profile (tick n m t)) : ℝ) else 0 := by
  rw [routing_eq hp (D.source t) (D.target t)]
  have he : seatDraw (D.profile t) hp (place (D.profile (tick n m t)) ∘ σ) = z t.1 t.2 ↔
      ∀ i, D.site (tick n m t,σ i) = D.dest (t,i) := by
    rw [← D.showDraw t,(seatDraw_injective _ _).eq_iff,funext_iff]
    rfl
  exact if_congr he rfl rfl

theorem spool_weight (π : Reel p n m) :
    (spool hp z).w π =
      if D.Follows π then ∏ j : Fin (m+1), ∏ i : Fin (n+1),
        1 / (seamFactor (D.profile (tick n m (j,i))) : ℝ) else 0 := by
  have he (j : Fin (m+1)) (i : Fin (n+1)) := D.routing_stamp (j,i) (π j i)
  dsimp only at he
  simp only [spool,he,prod_ite_zero,mem_univ,true_implies]
  refine if_congr ?_ rfl rfl
  constructor
  · rintro h ⟨⟨j,i⟩,a⟩; exact h j i a
  exact fun h j i a => h ((j,i),a)

theorem follows_of_ne (h : (spool hp z).w π ≠ 0) : D.Follows π := by
  by_contra hn
  exact h (by rw [D.spool_weight,ite_eq_right hn])

end Chart
end Mott
