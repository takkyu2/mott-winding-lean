module

public import Winding.FrozenStripe

/-! # The charge on a split is represented by the retained voltage gaps -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Freeze
set_option synthInstance.maxSize 512

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J K F : Finset ι} {x y : Toss ι}
open Probe
variable {α : Type} [Fintype α] (D : Switches ι α) (q : α → ℝ)
  {T : Finset α} {p : α} {a : Toss ι} {d L : ℝ}

def coef (T : Finset α) (p : α) (J : Finset ι) (a : Toss ι) (i : ι) :=
  if hi : i ∈ J then rooted (circuit D J a) q p T ⟨i,hi⟩ else 0

omit [Fintype ι] in
theorem pad_same (hh : Apart J x y) (b : Toss J) : pad J x b = pad J y b := by
  funext i
  by_cases hi : i ∈ J
  · rw [pad_in _ _ hi,pad_in _ _ hi]
  rw [pad_out _ _ hi,pad_out _ _ hi,hh _ hi]

omit [Fintype ι] in
theorem coef_free (T : Finset α) (p : α) (J : Finset ι) (i : ι) :
    Ignores J (fun a => coef D q T p J a i) := by
  intro x y h
  have he : circuit D J x = circuit D J y := by
    have hr : (fun b => D.run (pad J x b)) = (fun b => D.run (pad J y b)) :=
      funext fun b => congrArg D.run (pad_same h b)
    unfold circuit
    congr
  simp only [coef,he]

theorem on_fibre (hb : D.Built) (ha : J ⊆ gates D T) (hl : live D T p J a) (b : Toss ι) :
    daughter D q T p (mix J a b) =
      stripe D T p J (coef D q T p J a) (mix J a b) := by
  rw [daughter,stripe]
  split
  next ht =>
    let c := slice J b
    have hm : mix J a b = pad J a c := by
      funext i
      by_cases hi : i ∈ J <;> simp [pad,c,slice,hi,mix]
    rw [hm] at ht ⊢
    obtain ⟨v,hv⟩ := hl
    let E := circuit D J a
    have hn : p ∉ off D T p (pad J a c) := fun h => (mem_sdiff.mp h).2 (own _ _)
    have hf := rooted_closed E q (circuit_built D hb _ _) hv (a := c)
      (B := off D T p (pad J a c)) ht.2 sdiff_subset hn
    rw [netCharge,← hf,← cut_flow D ha a]
    have he : (fun j : J => coef D q T p J a j.val) = rooted E q p T :=
      funext fun j => dite_eq_left j.property
    rw [he]
  rfl

def heat (T : Finset α) (p : α) (J : Finset ι) (a : Toss ι) :=
  ∑ j ∈ J, coef D q T p J a j ^ 2

theorem energy_eq (hb : D.Built) (ha : J ⊆ gates D T) (hl : live D T p J a) :
    energy (fair ι) (single D T p) (power D q T p) J a = heat D q T p J a := by
  have he : (fair ι).avg J (power D q T p) a =
      (fair ι).avg J (fun c => stripe D T p J (coef D q T p J a) c ^ 2) a := by
    exact Weighted.eval_congr _ fun b _ => congrArg (· ^ 2) (on_fibre D q hb ha hl b)
  rw [energy,he,stripe_avg D hb ha,mul_div_cancel_left₀ _ ((live_iff D).mp hl).ne']
  rfl

end Mott.Wind.Freeze
