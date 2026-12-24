module

public import Winding.Loaded

/-! # Relabelling and taking a section preserve the loop sum -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix
namespace Mott.Wind
set_option synthInstance.maxSize 512

variable {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] {K p n m : ℕ}

theorem representative {f : Perm A} {B : Finset A} (h : B ∈ loops f) :
    ∃ x, loop f x = B := by
  obtain ⟨x,_,hx⟩ := mem_image.mp h
  exact ⟨x,hx⟩

theorem self_image {f : Perm A} {g : Perm S}
    {s : A → S} (hs : Function.Surjective s)
    (hh : ∀ x y, f.SameCycle x y ↔ g.SameCycle (s x) (s y))
    {d : A → ℝ} {e : S → ℝ}
    (he : ∀ B ∈ loops f, (∑ x ∈ B, d x) = ∑ y ∈ B.image s, e y) :
    self d f = self e g := by
  have hi (x) : (loop f x).image s = loop g (s x) := by
    ext z
    obtain ⟨y,rfl⟩ := hs z
    rw [mem_image,mem_loop,← hh]
    refine ⟨?_,fun h => ⟨y,mem_loop.mpr h,rfl⟩⟩
    rintro ⟨u,hu,he'⟩
    rw [hh,← he',← hh]
    exact mem_loop.mp hu
  have hp (B) (hb : B ∈ loops f) (x) : s x ∈ B.image s ↔ x ∈ B := by
    obtain ⟨u,_,rfl⟩ := mem_image.mp hb
    rw [hi,mem_loop,mem_loop,hh]
  refine sum_bij (fun B _ => B.image s) ?_ ?_ ?_ ?_
  · intro B hb
    obtain ⟨x,_,rfl⟩ := mem_image.mp hb
    rw [hi]; exact listed _ _
  · intro B hb D hd he
    ext x
    rw [← hp _ hb,← hp _ hd,he]
  · intro B hb
    obtain ⟨x,rfl⟩ := representative hb
    obtain ⟨a,rfl⟩ := hs x
    exact ⟨loop f a,listed _ _,hi _⟩
  intro B hb
  exact congrArg (· ^ 2) (he _ hb)

theorem self_conj (f g : Perm A) (d : A → ℝ) :
    self (d ∘ g) (g⁻¹ * f * g) = self d f := by
  refine self_image g.surjective ?_ (fun B _ => (sum_image g.injective.injOn).symm)
  intro x y
  simpa only [inv_inv] using (Perm.sameCycle_conj (g := g⁻¹) (f := f) (x := x) (y := y))

theorem mark_past (π : Reel p n m) (t : Stamp n m) (a : Fin p) :
    past π (markPort π t a) = a := symm_apply_apply _ _

theorem same_past (π : Reel p n m) (u v : Port p n m) :
    (dial π).SameCycle u v ↔ (Mott.turn π).SameCycle (past π u) (past π v) := by
  have hs (z : Port p n m) : (dial π).SameCycle (sectionAt (0,0) (past π z)) z := by
    obtain ⟨t,a⟩ := z
    obtain ⟨a,rfl⟩ := (offsetPerm π t).surjective a
    change (dial π).SameCycle (sectionAt (0,0) (past π (markPort π t a))) (markPort π t a)
    rw [mark_past]; exact mark_same _ _ _
  rw [← dial_section π _ _]
  exact ⟨fun h => ((hs u).trans h).trans (hs v).symm,
    fun h => ((hs u).symm.trans h).trans (hs v)⟩

theorem past_inside (π : Reel p n m) (B : Finset (Port p n m)) (hb : B ∈ loops (dial π))
    (t : Stamp n m) (a : Fin p) :
    markPort π t a ∈ B ↔ a ∈ B.image (past π) := by
  constructor
  · exact fun h => mem_image.mpr ⟨_,h,mark_past _ _ _⟩
  rintro h
  obtain ⟨v,hv,rfl⟩ := mem_image.mp h
  rw [← identify hb hv,mem_loop,same_past,mark_past]

theorem sum_past (π : Reel p n m) (B : Finset (Port p n m)) (hb : B ∈ loops (dial π))
    (d : Port p n m → ℝ) :
    ∑ u ∈ B, d u = ∑ a ∈ B.image (past π), ∑ t : Stamp n m, d (markPort π t a) := by
  rw [sum_comm]
  conv_lhs => rw [← univ_inter B,← filter_mem_eq_inter]
  rw [sum_filter,Fintype.sum_prod_type]
  refine sum_congr rfl fun t _ => ?_
  rw [← Equiv.sum_comp (offsetPerm π t)]
  have he : B.image (past π) = univ.filter (fun a => markPort π t a ∈ B) := by
    ext a; simp only [mem_filter,mem_univ,true_and,past_inside _ _ hb]
  rw [he,sum_filter]
  rfl

omit [DecidableEq S] in
theorem dial_self (hp : p ≤ K) (δ : S → S → ℝ) (z : Film S K n m) (π : Reel p n m) :
    self (filmD hp δ z) (dial π) = self (routeD hp δ z π) (Mott.turn π) :=
  self_image (fun a => ⟨_,past_zero π a⟩) (same_past π)
    (fun B hb => sum_past π B hb (filmD hp δ z))

end Mott.Wind
