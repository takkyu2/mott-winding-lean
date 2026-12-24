module

public import Winding.ProbeContact

/-! # Isometry for two or three cycles on an arbitrary specified set of wires -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind.Probe
set_option synthInstance.maxSize 512

variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  {f g : Perm α} {e x : α} {A B T : Finset α} {U : Finset (Finset α)}

variable (D : Switches ι α)

theorem filter_inside (hu : U ⊆ inside f T) :
    inside f T \ U = inside f (T \ joinSet U) := by
  have h₀ : U ⊆ loops f := hu.trans (filter_subset _ _)
  ext C
  rw [mem_sdiff,inside,inside,mem_filter,mem_filter]
  refine ⟨fun h => ⟨h.1.1,fun x hx => mem_sdiff.mpr ⟨h.1.2 hx,?_⟩⟩,
    fun h => ⟨⟨h.1,h.2.trans sdiff_subset⟩,?_⟩⟩
  · intro hj
    have he := (mem_join h₀).mp hj
    rw [identify h.1.1 hx] at he
    exact h.2 he
  intro hc
  obtain ⟨x,_,rfl⟩ := mem_image.mp h.1
  exact (mem_sdiff.mp (h.2 (own _ _))).2 ((mem_join h₀).mpr hc)

theorem join_sub (hu : U ⊆ inside f T) : joinSet U ⊆ T := by
  intro x hx
  obtain ⟨A,ha,hx⟩ := mem_biUnion.mp hx
  exact (mem_filter.mp (hu ha)).2 hx

theorem parts_local (f : Perm α) (T : Finset α)
    (F : Finset (Finset α) → Finset (Finset α) → ℝ) :
    parts (inside f T) F =
      ∑ S ∈ T.powerset, if sealed f S then F (inside f S) (inside f (T \ S)) else 0 := by
  rw [parts,← sum_filter]
  refine sum_bij' (fun U _ => joinSet U) (fun S _ => inside f S)
    (fun U hu => mem_filter.mpr ⟨mem_powerset.mpr (join_sub (mem_powerset.mp hu)),
      sealed_join ((mem_powerset.mp hu).trans (filter_subset _ _))⟩)
    (fun S hs => mem_powerset.mpr ?_)
    (fun U hu => inside_join ((mem_powerset.mp hu).trans (filter_subset _ _)))
    (fun S hs => (mem_filter.mp hs).2.join) ?_
  · intro A ha
    obtain ⟨hm,h⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨hm,h.trans (mem_powerset.mp (mem_filter.mp hs).1)⟩
  intro U hu
  rw [inside_join ((mem_powerset.mp hu).trans (filter_subset _ _)),filter_inside (mem_powerset.mp hu)]

def singleTest (G : Finset α → ℝ) (V : Finset (Finset α)) :=
  if V.card = 1 then G (joinSet V) else 0

theorem test_one (G : Finset α → ℝ) (f : Perm α) (T : Finset α) :
    (if sealed f T then singleTest G (inside f T) else 0) =
    if T ∈ loops f then G T else 0 := by
  by_cases ht : T ∈ loops f
  · obtain ⟨x,_,rfl⟩ := mem_image.mp ht
    have h := (single_iff (f := f) (own f x)).mpr rfl
    rw [ite_eq_left h.1,singleTest,ite_eq_left h.2,h.1.join,ite_eq_left (listed _ _)]
  rw [ite_eq_right ht]
  by_cases hs : sealed f T
  · have hn : (inside f T).card ≠ 1 := by
      intro he
      obtain ⟨A,ha⟩ := card_eq_one.mp he
      have hi : A ∈ inside f T := ha ▸ mem_singleton_self _
      have hv := hs.join
      simp only [ha,joinSet,singleton_biUnion,id_eq] at hv
      exact ht (hv ▸ (mem_filter.mp hi).1)
    rw [ite_eq_left hs,singleTest,ite_eq_right hn]
  rw [ite_eq_right hs]

omit [Fintype α] in
theorem cut_closed (ha : A ⊆ T) (hs : sealed f A) :
    sealed f T ↔ sealed f (T \ A) := by
  constructor
  · intro ht x
    simp only [mem_sdiff,ht x,hs x]
  intro ht x
  have hv := ht x
  rw [mem_sdiff,mem_sdiff,hs x] at hv
  by_cases hx : x ∈ A
  · exact iff_of_true (ha ((hs x).mpr hx)) (ha hx)
  simpa [hx] using hv

theorem local_external (hb : D.Built) (F : Finset (Finset α) → ℝ) (G : Finset α → ℝ)
    (ha : A ⊆ T)
    (he : (fair ι).law.eval (fun a => boxed A F (D.run a)) = 0) :
    (fair ι).law.eval (fun a => if sealed (D.run a) T then
      (if sealed (D.run a) A then F (inside (D.run a) A) *
        singleTest G (inside (D.run a) (T \ A)) else 0) else 0) = 0 := by
  let H := fun V : Finset (Finset α) => if T \ A ∈ V then G (T \ A) else 0
  refine Eq.trans ?_ (external_zero D A F H hb he)
  refine Weighted.eval_congr _ fun a _ => ?_
  have hd : Disjoint (T \ A) A := disjoint_left.mpr fun _ hx => (mem_sdiff.mp hx).2
  simp only [boxed,H,outside,mem_filter,hd,and_true,ite_mul,zero_mul]
  by_cases hs : sealed (D.run a) A
  · rw [ite_eq_left hs,ite_eq_left hs,← test_one,cut_closed ha hs,mul_ite,mul_zero]
  simp [hs]

end Mott.Wind.Probe
