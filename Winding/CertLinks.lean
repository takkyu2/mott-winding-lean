module

public import Winding.CertRail

/-! # Uniformly local sets of physical inputs -/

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


def nearby (H : ℕ) (s : Site L) := univ.filter fun t => separation s t ≤ 16*H

theorem nearby_le (H : ℕ) (s : Site L) :
    ((nearby H s).card : ℝ) ≤ vicinityVolume H := by
  calc
    _ = ∑ t ∈ nearby H s, vicinity H t s := by
      have he (t) (ht : t ∈ nearby H s) : vicinity H t s = 1 :=
        vicinity_one ((sep_symm _ _).trans_le (mem_filter.mp ht).2)
      rw [sum_congr rfl he]
      simp
    _ ≤ _ := (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => vicinity_pos _ _ _)).trans (vicinity_size _ _)

def short (α : Stamp N M ≃ τ) (H V : ℕ) (s : Site L) :=
  univ.filter fun t => B.Regular t ∧ separation s t + 2 ≤ 16*H ∧ (D.rail α (B.name t)).card ≤ V

def links (α : Stamp N M ≃ τ) (H V : ℕ) (s : Site L) :=
  (D.short α H V s).biUnion fun t => D.rail α (B.name t)

omit [NeZero L] in
theorem links_mem (ha : localName (B := B) H δ s a)
    (hc : (D.rail α a).card ≤ V) (hi : InputOf (D.board α) j ((0,t₀),a)) :
    j ∈ D.links α H V s := by
  obtain ⟨t,ht,_,rfl,hd⟩ := ha
  exact mem_biUnion.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,ht,hd,hc⟩,
    mem_filter.mpr ⟨mem_univ _,t₀,hi⟩⟩

theorem short_size (α : Stamp N M ≃ τ) (H V : ℕ) (s : Site L) :
    ((D.short α H V s).card : ℝ) ≤ vicinityVolume H := by
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (nearby_le H s)
  intro t ht
  have hh := (mem_filter.mp ht).2.2.1
  exact mem_filter.mpr ⟨mem_univ _,by omega⟩

theorem links_size (α : Stamp N M ≃ τ) (H V : ℕ) (s : Site L) :
    ((D.links α H V s).card : ℝ) ≤ vicinityVolume H * V := by
  have hh : (D.links α H V s).card ≤ (D.short α H V s).card * V := by
    refine card_biUnion_le.trans ((sum_le_sum (g := fun _ => V)
      (fun t ht => (mem_filter.mp ht).2.2.2)).trans ?_)
    simp
  exact (Nat.cast_le.mpr hh).trans (by rw [Nat.cast_mul]; gcongr; exact D.short_size _ _ _ _)

omit [NeZero L] in
theorem links_near (hj : j ∈ D.links α H V s) :
    separation s (B.path j).y ≤ 16*H := by
  obtain ⟨t,ht,hi⟩ := mem_biUnion.mp hj
  obtain ⟨ht,hs,_⟩ := (mem_filter.mp ht).2
  obtain ⟨l,hi⟩ := (mem_filter.mp hi).2
  let v := markPort D.π (B.path j).a (B.name t)
  have hv := (B.input_iff.mp (D.fine_input hi).2)
  have hf : separation (B.chart.site v) (B.chart.dest v) ≤ 1 := by
    simpa only [sep_self,zero_add] using (cubic_sep (B.chart.site v) (B.follows_edge v)).2
  rw [← B.launch_dest j hv.1 hv.2]
  change separation s (B.chart.dest v) ≤ _
  have hh : separation t (B.chart.site v) ≤ 1 := D.close ht _
  exact (sep_triangle _ t _).trans
    ((Nat.add_le_add_left (sep_triangle _ (B.chart.site v) _) _).trans (by omega))

end Signal
end Mott.Wind
