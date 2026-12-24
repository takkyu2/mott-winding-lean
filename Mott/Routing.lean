module

public import Mott.Route
public import Mott.Flow

/-! # Conditional routing given each draw of ordered destinations -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix
namespace Mott

variable {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] {K p n m : ℕ}


variable {z : Draw S K} {u v : Occ S p} {π : Wiring p}

def routed (hp : p ≤ K) (z : Draw S K) : Finset (Wiring p) :=
  univ.filter fun π => ∃ u v : Occ S p, seatDraw u hp (place v ∘ π) = z

theorem routed_iff (hp : p ≤ K) (hi : input z = u.val) (ha : arrive z = v.val) :
    π ∈ routed hp z ↔ seatDraw u hp (place v ∘ π) = z := by
  simp only [routed,mem_filter,mem_univ,true_and]
  refine ⟨?_,fun h => ⟨u,v,h⟩⟩
  rintro ⟨u',v',rfl⟩
  have hu : u' = u := Subtype.ext hi
  simp only [seatDraw_arrive,occupation_comp,occupation_place] at ha
  have hv : v' = v := Subtype.ext ha
  rw [hu,hv]

theorem routed_card (hp : p ≤ K) (hi : input z = u.val) (ha : arrive z = v.val) :
    (routed hp z).card = seamFactor v := by
  obtain ⟨y,rfl⟩ := seatDraw_range u hp z hi
  simp only [seatDraw_arrive] at ha
  have hv : occupation y = v := Subtype.ext ha
  have he : routed hp (seatDraw u hp y) =
      univ.filter fun π : Wiring p => place v ∘ π = y := by
    ext π
    rw [routed_iff hp hi (by rw [seatDraw_arrive,hv]),mem_filter]
    simp only [mem_univ,true_and,(seatDraw_injective u hp).eq_iff]
  rw [he,← Fintype.card_subtype]
  change Fintype.card (Seam (place v) y) = seamFactor v
  rw [seam_count,occupation_place,hv,ite_eq_left rfl]

def uniformOn {α : Type} (D : Finset α) (x : α) : ℝ :=
  if x ∈ D then 1 / (D.card : ℝ) else 0

theorem uniformOn_nonneg {α : Type} (D : Finset α) (x : α) : 0 ≤ uniformOn D x := by
  rw [uniformOn]; split <;> positivity

theorem uniformOn_sum {α : Type} [Fintype α] {D : Finset α} (h : D.Nonempty) :
    ∑ x, uniformOn D x = 1 := by
  have hp : (0:ℝ) < D.card := by exact_mod_cast card_pos.mpr h
  simp only [uniformOn,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
  field_simp

def routing (hp : p ≤ K) (z : Draw S K) : Wiring p → ℝ :=
  uniformOn (if (routed hp z).Nonempty then routed hp z else {1})

theorem routing_nonneg (hp : p ≤ K) (z : Draw S K) (π : Wiring p) :
    0 ≤ routing hp z π := uniformOn_nonneg _ _

theorem routing_total (hp : p ≤ K) (z : Draw S K) : ∑ π, routing hp z π = 1 := by
  unfold routing
  apply uniformOn_sum
  split
  · assumption
  exact singleton_nonempty _

theorem routing_eq (hp : p ≤ K) (hi : input z = u.val) (ha : arrive z = v.val) (π : Wiring p) :
    routing hp z π = if seatDraw u hp (place v ∘ π) = z then 1 / (seamFactor v : ℝ) else 0 := by
  have he := routed_card hp hi ha
  have hn := card_pos.mp (show 0 < (routed hp z).card by rw [he]; exact seamFactor_pos v)
  simp only [routing,ite_eq_left hn,uniformOn,routed_iff hp hi ha,he]

def packet (hp : p ≤ K) (B : Matrix S S ℝ) (h t : ℝ) : Record S (Draw S K × Wiring p) where
  first a := input a.1
  last a := arrive a.1
  wt a := drawWeight B h t a.1 * routing hp a.1 a.2

theorem packet_preserves (hp : p ≤ K) (B : Matrix S S ℝ) (h t : ℝ) :
    (packet hp B h t).Preserves := fun _ _ => conserve_draw _

theorem packet_part (hp : p ≤ K) (B : Matrix S S ℝ) (h t : ℝ)
    (u v : Occ S p) (z : Draw S K) (π : Wiring p) :
    (packet hp B h t).part u v (z,π) =
      if seatDraw u hp (place v ∘ π) = z then wire (slice p h B t) u v π else 0 := by
  simp only [Record.part,packet]
  by_cases he : seatDraw u hp (place v ∘ π) = z
  · subst z
    have hr : arrive (seatDraw u hp (place v ∘ π)) = v.val := by
      rw [seatDraw_arrive,occupation_comp,occupation_place]
    simp only [seatDraw_input,hr,and_self,ite_true,routing_eq hp (u := u) rfl hr,
      wire_slice_fiber B h t u v hp]
    ring
  rw [ite_eq_right he]
  by_cases hh : input z = u.val ∧ arrive z = v.val
  · simp only [routing_eq hp hh.1 hh.2,ite_eq_right he,mul_zero,ite_self]
  exact ite_eq_right hh

theorem packet_carries (hp : p ≤ K) (B : Matrix S S ℝ) (h t : ℝ) :
    (packet hp B h t).Carries Prod.snd (slice p h B t) := by
  intro u v F
  rw [Fintype.sum_prod_type]
  conv_rhs => rw [sum_comm]
  simp only [packet_part,ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]

end Mott
