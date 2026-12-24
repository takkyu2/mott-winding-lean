module

public import Winding.Exposure

/-! # Excision of the visits to one cluster, including all returns -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind
set_option synthInstance.maxSize 512
open BoxGrid Chime Atlas

namespace Passage

variable {L H R k a b m u v j l r : ℕ}
  {f : ℕ → Site L} {q : Site L → ℕ} {A E η : ℝ}
  {X Y x y : Point} {i : Axis} {s t δ : Site L} {ℓ : Layout H}
variable {d n : ℕ} {G : Point → Prop}

variable [NeZero L]

theorem excise (hd : 1024 ≤ d) (hh : 0 < H) (hab : a ≤ b) (hs : steps f a b)
    (hw : within f (radius H d (k+1)) a b)
    (ht : trimmed H d G δ (k+1) f q a b) :
    ∃ u v, a ≤ u ∧ u ≤ v ∧ v ≤ b ∧ separation (f u) (f v) ≤ 25*extent H d k ∧
      trimmed H d G δ k f q a u ∧ trimmed H d G δ k f q v b := by
  let V := (Ico a b).filter (fun j => exposed H d G δ k (f j))
  by_cases h : V.Nonempty
  · let u := V.min' h
    let v := V.max' h
    have hu : u ∈ V := min'_mem _ _
    have hv : v ∈ V := max'_mem _ _
    obtain ⟨h₁,hu'⟩ := mem_filter.mp hu
    obtain ⟨h₂,hv'⟩ := mem_filter.mp hv
    obtain ⟨h₃,h₄⟩ := mem_Ico.mp h₁
    obtain ⟨h₅,h₆⟩ := mem_Ico.mp h₂
    have huv : u ≤ v := min'_le _ _ hv
    refine ⟨u,v+1,h₃,by omega,by omega,?_,?_,?_⟩
    · have hx := cluster hd hh ((ht.margin a le_rfl (by omega)).mono
        (show radius H d (k+1) ≤ extent H d (k+1) from Nat.div_le_self _ _))
        (ht.absent a le_rfl (by omega)) (hw u h₃ h₄.le) (hw v h₅ h₆.le) hu' hv'
      have he := (sep_triangle _ _ _).trans (Nat.add_le_add hx (hs v h₅ h₆))
      have := extent_base (by omega : 2 ≤ d) H k
      omega
    · refine (ht.part le_rfl h₄.le).down hd ?_
      intro j hj hu₀ he
      have hv₀ : j ∈ V := mem_filter.mpr ⟨mem_Ico.mpr ⟨hj,hu₀.trans h₄⟩,he⟩
      exact not_le_of_gt hu₀ (min'_le _ _ hv₀)
    refine (ht.part (h₅.trans (Nat.le_succ _)) le_rfl).down hd ?_
    intro j hj hu₀ he
    have hv₀ : j ∈ V := mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,hu₀⟩,he⟩
    exact not_le_of_gt hj (le_max' _ _ hv₀)
  have hx := ht.down hd (fun j hj hj' he =>
    h ⟨j,mem_filter.mpr ⟨mem_Ico.mpr ⟨hj,hj'⟩,he⟩⟩)
  exact ⟨a,a,le_rfl,le_rfl,hab,by simp,hx.part le_rfl hab,hx⟩

theorem short_step (hd : 1024 ≤ d) (hh : 0 < H) (hab : a ≤ b) (hs : steps f a b)
    (hw : within f (radius H d (k+1)) a b)
    (ht : trimmed H d G δ (k+1) f q a b)
    (ih : ∀ u v, u ≤ v → steps f u v → trimmed H d G δ k f q u v →
      spanD f u v ≤ slope k * fare f q u v + slack H d k) :
    spanD f a b ≤ slope k * fare f q a b + slack H d (k+1) := by
  obtain ⟨u,v,hu,hv,hb,he,hi,hj⟩ := excise hd hh hab hs hw ht
  have h₁ := ih _ _ hu (hs.part le_rfl (hv.trans hb)) hi
  have h₂ := ih _ _ hb (hs.part (hu.trans hv) le_rfl) hj
  have h₃ : spanD f u v ≤ 25*(extent H d k:ℝ) := by unfold spanD; exact_mod_cast he
  have h₄ := mul_nonneg (zero_le_one.trans (slope_pos k)) (fare_pos f q hv)
  rw [slack,← fare_add f q a u b,← fare_add f q u v b]
  linarith only [h₁,h₂,h₃,h₄,slack_bound hd H k,distance f a u b,distance f u v b,
    show 0 ≤ (extent H d k:ℝ) by positivity]

theorem passage (hd : 1024 ≤ d) (hh : 0 < H) (hab : a ≤ b) (hs : steps f a b)
    (ht : trimmed H d G δ k f q a b) :
    spanD f a b ≤ slope k * fare f q a b + slack H d k := by
  induction k generalizing a b with
  | zero =>
    rw [slack,add_zero,show slope 0 = 1 by norm_num [slope],one_mul]
    refine paid hab hs ?_
    intro j h₁ h₂
    exact Nat.pos_of_ne_zero fun he => by
      obtain ⟨_,h,_⟩ := ht.listed j h₁ h₂ he
      omega
  | succ k ih =>
    have hr : 0 < radius H d (k+1) := by
      have := room hd H k
      have := extent_base (by omega : 2 ≤ d) H k
      have := extent_gap hd H k
      unfold radius; omega
    rw [← slope_next]
    refine extend_estimate hab hs (zero_lt_one.trans_le (slope_pos _)) (by positivity)
      hr (rate_step hd _ _) ?_
    exact fun u v hu hv hb hw => short_step hd hh hv (hs.part hu hb) hw (ht.part hu hb)
      (fun _ _ => ih)

end Passage
end Mott.Wind
