module

public import Winding.CertMetric
public import Winding.OnRow

/-! # Uniformly few contacts on a stationary route -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind
set_option synthInstance.maxSize 512
open BoxGrid Chime Atlas

variable {L H R n m p d N M : ℕ} [NeZero L]
  {X Y x y : Point} {i : Axis} {s t δ : Site L} {ℓ : Layout H}

variable {τ : Type} {K : ℕ} [NeZero K] [NeZero p] [Fintype τ] [DecidableEq τ]
  {B : Book τ L K n m p d} {a b : Fin p} {j : B.Mark}
  {v w : Port p n m} {l l' : Stamp n m}

variable {α : Stamp N M ≃ τ} {h k : Stamp N M} {t₀ : Fin (N+1)}

namespace Signal
variable (D : Signal B)

variable {δ : Site L}

variable {T V k₀ a₀ : ℕ} {f : Site T → Fin p} {u q : Site T} {word : List (Ringing T)}
  {histo : Stamp N M → Chime T} {P : Picker B.Mark (Stamp N M)}


theorem quiet_route {l : ℕ} (w : Fin l → Chime T) (u : Site T) :
    Travels (List.ofFn w) u u (∑ t, Chime.toll (w t) u) := by
  induction l with
  | zero => simp only [List.ofFn_zero,univ_eq_empty,sum_empty]; exact .nil _
  | succ l ih =>
    rw [List.ofFn_succ,Fin.sum_univ_succ]
    exact .step false (ih (fun j => w j.succ))

def rail (α : Stamp N M ≃ τ) (a : Fin p) :=
  univ.filter fun j => ∃ l : Fin (N+1), InputOf (D.board α) j ((0,l),a)

omit [NeZero L] in
theorem rail_short (hv : View (D.board α) f histo P)
    (hs : Slow (forwardList histo 0) V) (hu : Interior u 2) :
    (D.rail α (f u)).card ≤ V := by
  let S := univ.filter fun t : Fin (N+1) => meets (histo (0,t)) u
  have hs' : S.card ≤ V := by
    have he := hs u u _ (quiet_route (histo ∘ scanRow 0) u)
    simpa only [S,Chime.toll,Function.comp_apply,show ∀ t, scanRow (0 : Fin (M+1)) t =
      ((0,t) : Stamp N M) from fun t => rfl,← sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id] using he
  suffices him : ((D.rail α (f u)).image some) ⊆ S.image (fun l => P.get (0,l)) by
    rw [← card_image_of_injective _ (show Function.Injective (@some B.Mark) from fun _ _ h => Option.some.inj h)]
    exact (card_le_card him).trans (card_image_le.trans hs')
  intro b hb
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
  obtain ⟨l,hl⟩ := (mem_filter.mp hj).2
  have hg := (hv.gate _ _ hu _).mp hl
  exact mem_image.mpr ⟨l,mem_filter.mpr ⟨mem_univ _,hg.1⟩,hg.2⟩

end Signal
end Mott.Wind
