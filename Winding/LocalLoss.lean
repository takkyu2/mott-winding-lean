module

public import Winding.Window

/-! # Localizing the switch loss at fixed spatial cost -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind
set_option synthInstance.maxSize 512
open BoxGrid Chime Atlas

variable {L H R n m p d N M : ℕ} [NeZero L]
  {X Y x y : Point} {i : Axis} {s t δ : Site L} {ℓ : Layout H}


def vicinity (H : ℕ) (s t : Site L) : ℝ :=
  ∏ i, Circle.band L (8*H) (s i - t i)

def vicinityVolume (H : ℕ) : ℝ := (4*(↑(8*H+1 : ℕ):ℝ))^3

theorem vicinityVolume_pos (H : ℕ) : 0 < vicinityVolume H := by unfold vicinityVolume; positivity

theorem vicinity_pos (H : ℕ) (s t : Site L) : 0 ≤ vicinity H s t :=
  prod_nonneg (fun _ _ => flag_nonneg _)

theorem vicinity_one (h : separation s t ≤ 16*H) : vicinity H s t = 1 := by
  refine prod_eq_one fun j _ => ?_
  have hh := (ring_le s t j).trans h
  rw [Circle.dist_difference] at hh
  exact flag_one (by omega)

theorem vicinity_size (H : ℕ) (t : Site L) : ∑ s, vicinity H s t ≤ vicinityVolume H := by
  let e := fun i u => Circle.band L (8*H) (u - t i)
  have he (i) : ∑ u, e i u ≤ 4*(↑(8*H+1 : ℕ):ℝ) :=
    ((Equiv.subRight (t i)).sum_comp (Circle.band L (8*H))).trans_le (Circle.band_size L (8*H))
  unfold vicinity
  rw [← Fintype.prod_sum (κ := fun _ : Axis => Fin L) e]
  refine le_trans (Finset.prod_le_prod₀ (fun i _ => sum_nonneg fun _ _ => flag_nonneg _)
    (fun i _ => he i)) ?_
  simp [vicinityVolume,Axis]

variable {τ : Type} {K : ℕ} [NeZero K] [NeZero p] [Fintype τ] [DecidableEq τ]
  {B : Book τ L K n m p d} {a b : Fin p} {j : B.Mark}
  {v w : Port p n m} {l l' : Stamp n m}

variable {α : Stamp N M ≃ τ} {h k : Stamp N M} {t₀ : Fin (N+1)}

namespace Signal
variable (D : Signal B)

variable {δ : Site L}


def tab (H : ℕ) (s : Site L) := ∑ j, vicinity H s (B.path j).y * D.drop j

theorem tab_pos (H : ℕ) (s : Site L) : 0 ≤ D.tab H s :=
  sum_nonneg fun j _ => mul_nonneg (vicinity_pos _ _ _) (D.drop_pos j)

theorem tab_sum (H : ℕ) : ∑ s, D.tab H s ≤ vicinityVolume H * D.loss := by
  rw [D.loss_eq,mul_sum]
  unfold tab
  rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (vicinity_size _ _) (D.drop_pos j)

theorem tab_ge (hi : InputOf (D.board α) j (h,B.name t))
    (ht : B.Regular t) (hs : separation s t + 2 ≤ 16*H) : D.drop j ≤ D.tab H s := by
  let v := markPort D.π (B.path j).a (B.name t)
  have hv := (B.input_iff.mp (D.fine_input hi).2)
  have hf : separation (B.chart.site v) (B.chart.dest v) ≤ 1 := by
    simpa only [sep_self,zero_add] using (cubic_sep (B.chart.site v) (B.follows_edge v)).2
  have he : separation s (B.path j).y ≤ 16*H := by
    rw [← B.launch_dest j hv.1 hv.2]
    change separation s (B.chart.dest v) ≤ _
    have hh : separation t (B.chart.site v) ≤ 1 := D.close ht _
    exact (sep_triangle _ t _).trans
      ((Nat.add_le_add_left (sep_triangle _ (B.chart.site v) _) _).trans (by omega))
  calc
    _ = vicinity H s (B.path j).y * D.drop j := by rw [vicinity_one he,one_mul]
    _ ≤ _ := single_le_sum (f := fun j => vicinity H s (B.path j).y * D.drop j)
      (fun j _ => mul_nonneg (vicinity_pos _ _ _) (D.drop_pos j)) (mem_univ j)

def localName (H : ℕ) (δ s : Site L) (a : Fin p) :=
  ∃ t, B.Regular t ∧ cushioned 2 δ t ∧ a = B.name t ∧ separation s t + 2 ≤ 16*H

omit [NeZero L] [Fintype τ] [DecidableEq τ] in
theorem localName.valid (ha : localName (B := B) H δ s a) : valid (B := B) δ a :=
  let ⟨t,ht,hc,he,_⟩ := ha
  ⟨t,ht,hc,he⟩

theorem local_cost (ha : localName (B := B) H δ s a) (hi : InputOf (D.board α) j (h,a)) :
    D.drop j ≤ D.tab H s := by
  obtain ⟨t,ht,_,rfl,hs⟩ := ha
  exact D.tab_ge hi ht hs

end Signal
end Mott.Wind
