module

public import Winding.Packets

/-! # From ordered slot paths to the decorated labelled kernel -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix
namespace Mott.Wind
set_option synthInstance.maxSize 512

variable {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] {K p n m : ℕ}

/-- Increment on each input leg. It is fixed before sampling the
arrival permutation, even at a site with several particles. -/
def legValue (hp : p ≤ K) (δ : S → S → ℝ) (z : Draw S K) : Vector p :=
  if h : ∑ x, input z x = p then
    let u : Occ S p := ⟨input z,h⟩
    fun i => δ (place u i) ((seatDraw_range u hp z rfl).choose i)
  else fun _ => 0

omit [DecidableEq S] in
theorem legValue_seat (hp : p ≤ K) (δ : S → S → ℝ) (u : Occ S p) (y : Config S p) :
    legValue hp δ (seatDraw u hp y) = fun i => δ (place u i) (y i) := by
  have hh : ∑ x, input (seatDraw u hp y) x = p := u.2
  rw [legValue,dite_eq_left hh]
  have he := seatDraw_injective u hp (seatDraw_range u hp (seatDraw u hp y) rfl).choose_spec
  change (fun i => δ (place u i) ((seatDraw_range u hp (seatDraw u hp y) rfl).choose i)) = _
  rw [he]

def packetValue (hp : p ≤ K) (δ : S → S → ℝ) (z : Draw S K × Wiring p) :=
  legValue hp δ z.1

theorem packet_jet (hp : p ≤ K) (δ : S → S → ℝ) (C : Finset (Fin p))
    (B : Matrix S S ℝ) (h t : ℝ) :
    transfer (packet hp B h t) Prod.snd (packetValue hp δ) C =
      framed (addJet δ C (slice p h B t)) := by
  ext ⟨⟨u,τ⟩,i⟩ ⟨⟨v,υ⟩,j⟩
  rw [transfer,of_apply,Fintype.sum_prod_type,sum_comm]
  simp only [packet_part,ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true,packetValue,
    legValue_seat]
  rw [sum_eq_single_of_mem (υ * τ⁻¹) (mem_univ _)]
  · have hs := slice_anonymous p h t B (place u) (place v ∘ (υ * τ⁻¹ : Wiring p)) τ
    have he : (place v ∘ (υ * τ⁻¹ : Wiring p)) ∘ τ = place v ∘ υ := by
      ext a; simp
    rw [he] at hs
    rw [wire,← hs,framed,of_apply,addJet,of_apply,factor,mul_assoc,inv_mul_cancel,mul_one,
      ite_eq_left rfl]
    simp [tagged,raw]
    ring
  intro σ _ hn
  have he : σ * τ ≠ υ := fun h => hn (eq_mul_inv_iff_mul_eq.mpr h)
  rw [factor,ite_eq_right he,mul_zero]

def filmD (hp : p ≤ K) (δ : S → S → ℝ) (z : Film S K n m) (u : Port p n m) :=
  legValue hp δ (z u.1.1 u.1.2) u.2

def routeD (hp : p ≤ K) (δ : S → S → ℝ) (z : Film S K n m) (π : Reel p n m) : Vector p :=
  fun a => ∑ t : Stamp n m, filmD hp δ z (markPort π t a)

omit [DecidableEq S] in
theorem paths_route (hp : p ≤ K) (δ : S → S → ℝ) (z : Film S K n m) (π : Reel p n m) :
    paths (fun w => cascade (Prod.snd ∘ w))
      (paths Prod.snd (packetValue hp δ)) (windTogether (z,π)) = routeD hp δ z π := by
  funext a
  rw [routeD,Fintype.sum_prod_type]
  rfl

theorem show_jet (hp : p ≤ K) (δ : S → S → ℝ) (C : Finset (Fin p))
    (B : Matrix S S ℝ) (h t : ℝ) (n m : ℕ) :
    transfer (showRecord hp n m B h t) (fun w => Mott.turn (windTogether.symm w).2)
      (fun w => routeD hp δ (windTogether.symm w).1 (windTogether.symm w).2) C =
      framed (((addJet δ C (slice p h B t)) ^ (n+1)) ^ (m+1)) := by
  have he : (fun w : Rewound S K p n m =>
        routeD hp δ (windTogether.symm w).1 (windTogether.symm w).2) =
      paths (fun w => cascade (Prod.snd ∘ w)) (paths Prod.snd (packetValue hp δ)) := by
    funext w
    obtain ⟨⟨z,π⟩,rfl⟩ := windTogether.surjective w
    rw [symm_apply_apply,paths_route]
  rw [he,framed_pow,framed_pow,← packet_jet hp,
    ← transfer_block (packet_preserves hp B h t),
    ← transfer_block ((packet_preserves hp B h t).block n)]
  rfl

end Mott.Wind
