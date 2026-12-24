module

public import Winding.PinContrast

/-! # The only missed cycle after removing a pin-free detour -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Pinned
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] {f g : Perm α} {x y z : α} {P B : Finset α} (q : α → ℝ)

def missed (f : Perm α) (P : Finset α) := univ.filter (fun z => ¬ Live f P z)

@[simp] theorem mem_missed : x ∈ missed f P ↔ ¬Live f P x := by simp [missed]

theorem disjoint_missed (f : Perm α) (P : Finset α) : Disjoint (missed f P) P :=
  disjoint_left.mpr fun x hx hp => (mem_missed.mp hx) ⟨x,hp,.rfl⟩

theorem dead_other (hf : FlipAt f g x y) (h : covered f P) (hx : x ∈ missed g P) :
    y ∉ missed g P := by
  obtain ⟨p,hp,he⟩ := h x
  have hp' := mem_union_left (loop f y) (mem_loop.mpr he.symm)
  rw [loop_change hf] at hp'
  rcases mem_union.mp hp' with hh|hh
  · exact ((mem_missed.mp hx) ⟨_,hp,(mem_loop.mp hh).symm⟩).elim
  exact fun hy => (mem_missed.mp hy) ⟨_,hp,(mem_loop.mp hh).symm⟩

theorem missed_loop (hf : FlipAt f g x y) (h : covered f P) (hx : x ∈ missed g P) :
    missed g P = loop g x := by
  have hy : Live g P y := not_not.mp (mt mem_missed.mpr (dead_other hf h hx))
  have hs : P ⊆ insert x P := subset_insert _ _
  ext z
  rw [mem_missed,mem_loop]
  constructor
  · intro hz
    have h₁ : Live g (insert x P) x := ⟨_,mem_insert_self _ _,.rfl⟩
    obtain ⟨u,hu,he⟩ := hf.live_mono h₁ (hy.mono hs) ((h z).mono hs)
    rcases mem_insert.mp hu with rfl|hu
    · exact he
    exact (hz ⟨_,hu,he⟩).elim
  rintro hz ⟨p,hp,he⟩
  exact mem_missed.mp hx ⟨p,hp,he.trans hz.symm⟩

theorem covered_join (hf : FlipAt f g x y) (hm : missed f P ∈ loops f)
    (hx : x ∈ missed f P) (hy : y ∉ missed f P) : covered g P := by
  have hn : ¬ f.SameCycle x y := fun h =>
    hy ((identify hm hx) ▸ mem_loop.mpr h : y ∈ missed f P)
  have hy' : Live f P y := not_not.mp (mt mem_missed.mpr hy)
  obtain ⟨p,hp,hc⟩ := hy'
  have hpx : p ∈ loop g x := by
    rw [loop_join hf hn]
    exact mem_union_right _ (mem_loop.mpr hc.symm)
  have lx : Live g P x := ⟨p,hp,(mem_loop.mp hpx).symm⟩
  have ly : Live g P y := ⟨p,hp,(mem_loop.mp hpx).symm.trans (join_flip hf hn)⟩
  intro z
  by_cases hz : z ∈ missed f P
  · have hz' : z ∈ loop g x := by
      rw [loop_join hf hn,identify hm hx]
      exact mem_union_left _ hz
    exact ⟨p,hp,(mem_loop.mp hpx).symm.trans (mem_loop.mp hz')⟩
  exact hf.live_mono lx ly (not_not.mp (mt mem_missed.mpr hz))

end Mott.Wind.Pinned
