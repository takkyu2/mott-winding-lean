module

public import Winding.ProbeDual

/-! # Cycle subfamilies indexed by their union of wires -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind.Probe
set_option synthInstance.maxSize 512

variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  {f g : Perm α} {e x : α} {A B T : Finset α} {U : Finset (Finset α)}

def joinSet (U : Finset (Finset α)) := U.biUnion id
def inside (f : Perm α) (T : Finset α) := (loops f).filter (· ⊆ T)
def outside (f : Perm α) (T : Finset α) := (loops f).filter (fun A => Disjoint A T)
def sealed (f : Perm α) (T : Finset α) := ∀ x, f x ∈ T ↔ x ∈ T

theorem mem_join (hu : U ⊆ loops f) :
    x ∈ joinSet U ↔ loop f x ∈ U := by
  simpa only [joinSet,mem_biUnion,id_eq] using
    (show (∃ A ∈ U, x ∈ A) ↔ loop f x ∈ U from
      ⟨fun ⟨_,ha,hx⟩ => (identify (hu ha) hx).symm ▸ ha,fun hx => ⟨_,hx,own _ _⟩⟩)

theorem sealed_join (hu : U ⊆ loops f) : sealed f (joinSet U) := by
  intro x
  rw [mem_join hu,mem_join hu,loop_eq (Perm.sameCycle_apply_right.mp
    (show f.SameCycle (f x) (f x) from .rfl))]

theorem inside_join (hu : U ⊆ loops f) : inside f (joinSet U) = U := by
  ext A
  rw [inside,mem_filter]
  constructor
  · rintro ⟨ha,h⟩
    obtain ⟨x,_,rfl⟩ := mem_image.mp ha
    exact (mem_join hu).mp (h (own f x))
  intro ha
  exact ⟨hu ha,fun x hx => mem_biUnion.mpr ⟨_,ha,hx⟩⟩

theorem outside_join (hu : U ⊆ loops f) : outside f (joinSet U) = loops f \ U := by
  ext A
  rw [outside,mem_filter,mem_sdiff]
  refine and_congr_right fun ha => ?_
  obtain ⟨x,_,rfl⟩ := mem_image.mp ha
  rw [disjoint_left]
  exact ⟨fun h hm => h (own _ _) ((mem_join hu).mpr hm),
    fun hm y hy h => hm (by rw [loop_eq (mem_loop.mp hy)]; exact (mem_join hu).mp h)⟩

theorem sealed.sub (h : sealed f T) (hx : x ∈ T) : loop f x ⊆ T :=
  fun _ hy => follow (A := (· ∈ T)) hx (mem_loop.mp hy) fun y => (h y).mpr

theorem sealed.join (h : sealed f T) : joinSet (inside f T) = T := by
  ext x
  rw [mem_join (show inside f T ⊆ loops f from filter_subset _ _),inside,mem_filter]
  exact ⟨fun hx => hx.2 (own _ _),fun hx => ⟨listed _ _,h.sub hx⟩⟩

theorem same_loop (ha : A ∈ loops f) (he : ∀ z ∈ A, f z = g z) : A ∈ loops g := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp ha
  have h : loop f x = loop g x := by
    apply Subset.antisymm
    · intro y hy
      refine (mem_inter.mp (follow (A := (· ∈ loop f x ∩ loop g x))
        (mem_inter.mpr ⟨own f x,own g x⟩) (mem_loop.mp hy) ?_)).2
      intro z hz
      obtain ⟨hl,hr⟩ := mem_inter.mp hz
      exact mem_inter.mpr ⟨(loop_closed (listed f x) z).mpr hl,by
        rw [he z hl]; exact (loop_closed (listed g x) z).mpr hr⟩
    intro y hy
    refine follow (A := (· ∈ loop f x)) (own f x) (mem_loop.mp hy) ?_
    intro z hz
    rw [← he z hz]
    exact (loop_closed (listed _ _) z).mpr hz
  rw [h]
  exact listed _ _

theorem inside_eq (he : ∀ z ∈ T, f z = g z) : inside f T = inside g T := by
  ext A
  simp only [inside,mem_filter]
  exact ⟨fun h => ⟨same_loop h.1 (fun _ hz => he _ (h.2 hz)),h.2⟩,
    fun h => ⟨same_loop h.1 (fun _ hz => (he _ (h.2 hz)).symm),h.2⟩⟩

end Mott.Wind.Probe
