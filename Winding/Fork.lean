module

public import Winding.Arena

/-! # Both kinds of forks are covered by the same witness family -/

@[expose] public section
noncomputable section
open Classical Equiv Finset Filter
namespace Mott.Wind
open BoxGrid Atlas
set_option synthInstance.maxSize 512
set_option exponentiation.threshold 4096

variable {H L N M C S K g u z b k n r d t : ℕ}
  {ε D τ θ : ℝ} {ℓ : Layout H} {X Y Z x y : Point} {U V : Finset Point}
  {Ω : Type} {P : Weighted Ω} {test : Ω → Point → Prop} {A : Point → Prop}


theorem fork_spread (hu : Spread b k 1 U) (hv : Spread b k 1 V)
    (hs : ∀ x ∈ U, ∀ y ∈ V, parent (b^k) x ≠ parent (b^k) y) :
    Spread b (k+1) 1 (U ∪ V) := by
  have he : (U ∪ V).card ≤ 1*2^(k+1) := by
    rw [pow_succ]
    exact (card_union_le _ _).trans (by have := hu.size; have := hv.size; omega)
  refine ⟨he,?_⟩
  intro j X
  by_cases hj : k < j
  · exact (card_filter_le _ _).trans (he.trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide) hj)))
  have hd (x) (hx : x ∈ U) (y) (hy : y ∈ V) (ht : parent (b^j) x = X)
      (ht' : parent (b^j) y = X) : False := by
    apply hs _ hx _ hy
    rw [← parent_extend (le_of_not_gt hj),← parent_extend (le_of_not_gt hj) y,ht,ht']
  rw [fiberAt,filter_union]
  rcases eq_empty_or_nonempty (fiberAt (b^j) U X) with h|h
  · rw [show U.filter (fun x => parent (b^j) x = X) = ∅ from h,empty_union]
    exact hv.count j X
  obtain ⟨x,hx⟩ := h
  obtain ⟨hx,ht⟩ := mem_filter.mp hx
  have hh : V.filter (fun y => parent (b^j) y = X) = ∅ :=
    eq_empty_iff_forall_notMem.mpr (fun y hy => hd x hx y (mem_filter.mp hy).1 ht
      (mem_filter.mp hy).2)
  rw [hh,union_empty]
  exact hu.count j X

theorem arena_join (hY : Near (reach b (k+1)) X Y) (hZ : Near (reach b (k+1)) X Z)
    (hu : U ∈ arena b k Y) (hv : V ∈ arena b k Z)
    (hs : ∀ x ∈ U, ∀ y ∈ V, parent (b^k) x ≠ parent (b^k) y) :
    U ∪ V ∈ arena b (k+1) X := by
  obtain ⟨hc,hu'⟩ := arena_spec hu
  obtain ⟨hd,hv'⟩ := arena_spec hv
  have hh : Disjoint U V := disjoint_left.mpr (fun x hx hx' => hs x hx x hx' rfl)
  exact arena_succ hY hZ hu hv (by rw [card_union_of_disjoint hh,hc,hd,pow_succ]; omega)
    (fork_spread hu' hv' hs)

theorem trouble_pair (hb : 2 ≤ b) (hY : Near (reach b (k+1)) X Y)
    (hZ : Near (reach b (k+1)) X Z) (hy : trouble b A k Y) (hz : trouble b A k Z)
    (hs : ¬Near (5*reach b k) Y Z) : trouble b A (k+1) X := by
  obtain ⟨U,hu,hu'⟩ := hy
  obtain ⟨V,hv,hv'⟩ := hz
  refine ⟨U ∪ V,arena_join hY hZ hu hv ?_,?_⟩
  · exact fun x hx y hy => scale_separate (by omega : 0 < b) le_rfl
      (arena_range hb hu hx) (arena_range hb hv hy) hs
  exact fun x hx => (mem_union.mp hx).elim (hu' x) (hv' x)

theorem trouble_fixed (hb : 0 < b) (ha : ¬ready b A k (parent (b^k) X)) :
    ∃ U ∈ arena b k X, (∀ x ∈ U, parent (b^k) x = parent (b^k) X) ∧ ∀ x ∈ U, ¬A x := by
  induction k generalizing X with
  | zero =>
    simp only [pow_zero,parent_one,ready_zero] at ha
    exact ⟨{X},by simp [arena],by simp,by simpa⟩
  | succ k ih =>
    obtain ⟨v,w,hvw,hv,hw⟩ := unready.mp ha
    let f (v : Site b) := child (b^k) (child b (parent (b^(k+1)) X) v)
      (fun _ => ⟨0,pow_pos hb _⟩)
    have he (v : Site b) : parent (b^k) (f v) = child b (parent (b^(k+1)) X) v := parent_child _ _
    have hh (v : Site b) : parent (b^(k+1)) (f v) = parent (b^(k+1)) X := by
      rw [parent_succ (f v),he,parent_child]
    have hn (v : Site b) : Near (reach b (k+1)) X (f v) :=
      (same_tile_near (pow_pos hb _) (hh v).symm).mono (reach_lower hb _)
    obtain ⟨U,hu,hu',h₁⟩ := ih (X := f v) (by rw [he]; exact hv)
    obtain ⟨V,hz,hz',h₂⟩ := ih (X := f w) (by rw [he]; exact hw)
    refine ⟨U ∪ V,arena_join (hn v) (hn w) hu hz ?_,?_,
      fun x hx => (mem_union.mp hx).elim (h₁ x) (h₂ x)⟩
    · intro x hx y hy
      rw [hu' _ hx,hz' _ hy,he,he]
      exact fun h => hvw (child_inj _ _ h)
    intro x hx
    rw [parent_succ x]
    rcases mem_union.mp hx with hx|hx
    · rw [hu' _ hx,he,parent_child]
    · rw [hz' _ hx,he,parent_child]

theorem clear_ready (hb : 0 < b) (h : ¬trouble b A k X) :
    ready b A k (parent (b^k) X) := by
  by_contra hn
  obtain ⟨U,hu,_,he⟩ := trouble_fixed hb hn
  exact h ⟨U,hu,he⟩

end Mott.Wind
