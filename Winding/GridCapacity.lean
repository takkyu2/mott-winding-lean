module

public import Winding.GridPocket

/-! # The number of selected switches at any block is independent of the fine clock -/

@[expose] public section
noncomputable section
open Finset Equiv Filter
namespace Mott.Wind.Grid
set_option synthInstance.maxSize 2048

open BoxGrid Chime Atlas

variable {L H R n m p d N M : ℕ} [NeZero L]
  {X Y x y : Point} {i : Axis} {s t δ : Site L} {ℓ : Layout H}

variable {τ : Type} {K : ℕ} [NeZero K] [NeZero p] [Fintype τ] [DecidableEq τ]
  {B : Book τ L K n m p d} {a b : Fin p} {j : B.Mark}
  {v w : Port p n m} {l l' : Stamp n m}

variable {α : Stamp N M ≃ τ} {h k : Stamp N M} {t₀ : Fin (N+1)}
open Signal Lines
variable {D D' : Signal B}
variable {T V k₀ a₀ q₀ r₀ : ℕ} {f : Site T → Fin p} {u q : Site T}
  {word word' : List (Ringing T)}
  {histo : Stamp N M → Chime T} {P : Picker B.Mark (Stamp N M)}
  {U : Finset (Port p n m)} {W : Port p n m → ℝ} {J : Finset B.Mark}
  {ρ : ℝ} {π : Reel p n m} {ω : Test B}
variable {F : Atlas B.Mark p N M H} {A : Point → Prop}
open Probe
variable {J₀ : Finset B.Mark} {j₀ : ↥J} {f₀ : ↥J → ℝ} {x₀ y₀ : Port p n m}
variable {g₀ u₀ z₀ : ℕ}
open Passage

def limit (H V : ℕ) := ⌈vicinityVolume H * V⌉₊

omit [NeZero L] in
theorem same_set (hj : j ∈ chosen D α H V) (hh : 0 < H)
    (hs : separation s (B.path j).y ≤ 3*H) :
    j ∈ D.links α H V s := by
  classical
  obtain ⟨_,_,hh'⟩ := mem_biUnion.mp hj
  obtain ⟨t,ht,hi⟩ := mem_biUnion.mp hh'
  obtain ⟨ht,_,hv⟩ := (mem_filter.mp ht).2
  refine mem_biUnion.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,ht,?_,hv⟩,hi⟩
  obtain ⟨l,hi⟩ := (mem_filter.mp hi).2
  let v := markPort D.π (B.path j).a (B.name t)
  have hf : separation (B.chart.site v) (B.chart.dest v) ≤ 1 := by
    simpa only [sep_self,zero_add] using (cubic_sep (B.chart.site v) (B.follows_edge v)).2
  have hn : separation t (B.chart.site v) ≤ 1 := D.close ht _
  have he : separation t (B.path j).y ≤ 2 := by
    rw [← arrival (D.fine_input hi).2]
    exact (sep_triangle _ (B.chart.site v) _).trans (Nat.add_le_add hn hf)
  have hp := sep_triangle s (B.path j).y t
  rw [sep_symm (B.path j).y t] at hp
  omega

theorem capacity (hJ : J ⊆ chosen D α H V) (hh : 0 < H) (δ : Site L) :
    Shell.capacity (live D J) (setting D J) (Back.loc B H δ) (limit H V) := by
  intro X
  rw [address]
  let U := univ.filter fun i : ↥J => point B H δ J i = X
  change U.card ≤ _
  rcases U.eq_empty_or_nonempty with hu|⟨i,hi⟩
  · rw [hu,card_empty]; exact Nat.zero_le _
  apply le_trans _ (show (D.links α H V (B.path i.val).y).card ≤ limit H V from
    Nat.cast_le (α := ℝ) |>.mp ((D.links_size _ _ _ _).trans (Nat.le_ceil _)))
  refine card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
  intro k hk
  have he : point B H δ J i = point B H δ J k :=
    (mem_filter.mp hi).2.trans (mem_filter.mp hk).2.symm
  exact same_set (hJ k.property) hh (Plots.home_equal hh he)

end Mott.Wind.Grid
