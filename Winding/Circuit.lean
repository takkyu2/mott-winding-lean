module

public import Mott.Pairs

/-! # Cycle calculus on an arbitrary finite set of wires -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind

variable {α : Type} [Fintype α] {f g : Perm α} {x y z e u v : α}
  {B : Finset α} {q d : α → ℝ}

def loop (f : Perm α) (x : α) := univ.filter (fun y => f.SameCycle x y)

def loops (f : Perm α) := univ.image (loop f)

@[simp] theorem mem_loop : y ∈ loop f x ↔ f.SameCycle x y := by simp [loop]

theorem own (f : Perm α) (x : α) : x ∈ loop f x := mem_loop.mpr .rfl

theorem listed (f : Perm α) (x : α) : loop f x ∈ loops f := mem_image_of_mem _ (mem_univ _)

theorem loop_eq (h : f.SameCycle x y) : loop f x = loop f y := by
  ext z
  rw [mem_loop,mem_loop]
  exact ⟨h.symm.trans,h.trans⟩

theorem identify (hb : B ∈ loops f) (hx : x ∈ B) : loop f x = B := by
  obtain ⟨y,_,rfl⟩ := mem_image.mp hb
  exact loop_eq (mem_loop.mp hx).symm

theorem loop_closed (hb : B ∈ loops f) (x : α) : f x ∈ B ↔ x ∈ B := by
  obtain ⟨y,_,rfl⟩ := mem_image.mp hb
  rw [mem_loop,mem_loop,Perm.sameCycle_apply_right]

theorem loop_sum (hb : B ∈ loops f) (q : α → ℝ) : ∑ z ∈ B, q (f z) = ∑ z ∈ B, q z := by
  refine sum_bij (fun z _ => f z) (fun z hz => (loop_closed hb z).mpr hz)
    (fun _ _ _ _ he => f.injective he) ?_ (fun _ _ => rfl)
  intro z hz
  exact ⟨f.symm z,(loop_closed hb _).mp (by simpa),f.apply_symm_apply _⟩

theorem loops_disjoint (h : ¬ f.SameCycle x y) : Disjoint (loop f x) (loop f y) :=
  disjoint_left.mpr fun _ hx hy => h ((mem_loop.mp hx).trans (mem_loop.mp hy).symm)

theorem same_pin (h : f.SameCycle x y) (hn : x ≠ y) :
    nextPin f {x,y} x = y := by
  have ha := next_arrival f (mem_insert_self x {y})
  rcases mem_insert.mp ha.1 with he | he
  · have hh := follow (A := Arc f {x,y} x) (.start (by simp)) h (by
      intro z hz
      by_cases ht : f z ∈ ({x,y} : Finset α)
      · have hd : Arrival f {x,y} x (f z) := ⟨ht,by simpa⟩
        rw [hd.unique ha,he]
        exact .start (by simp)
      exact hz.pass ht)
    exact (hn (hh.stop (by simp))).elim
  exact mem_singleton.mp he

theorem apart_pin (h : ¬ f.SameCycle x y) : nextPin f {x,y} x = x := by
  rcases mem_insert.mp (next_mem f (mem_insert_self x {y})) with he | he
  · exact he
  exact (h ((mem_singleton.mp he) ▸ next_same f {x,y} x)).elim

omit [Fintype α] in
theorem moved_arc (hf : FlipAt f g x y) (ha : Arc f {x,y} x u) :
    ∃ v, Arc g {x,y} y v ∧ g v = f u := by
  induction ha with
  | start _ => exact ⟨y,.start (by simp),hf.second⟩
  | @pass z _ hn ih =>
    obtain ⟨u,hu,he⟩ := ih
    have hv : Arc g {x,y} y (f z) := by rw [← he] at hn ⊢; exact hu.pass hn
    simp only [mem_insert,mem_singleton,not_or] at hn
    exact ⟨f z,hv,hf.other _ hn.1 hn.2⟩

theorem pair_next (hf : FlipAt f g x y) : nextPin g {x,y} y = nextPin f {x,y} x := by
  have ha := next_arrival f (mem_insert_self x {y})
  obtain ⟨v,hv,he⟩ := moved_arc hf ha.2
  rw [apply_symm_apply] at he
  exact (next_arrival g (show y ∈ ({x,y} : Finset α) by simp)).unique
    ⟨ha.1,by rw [g.symm_apply_eq.mpr he.symm]; exact hv⟩

theorem separate_flip (hf : FlipAt f g x y) (hn : x ≠ y) (h : f.SameCycle x y) :
    ¬g.SameCycle x y := by
  intro hg
  have he := pair_next hf
  rw [same_pin h hn, pair_comm, same_pin hg.symm hn.symm] at he
  exact hn he

theorem join_flip (hf : FlipAt f g x y) (h : ¬f.SameCycle x y) :
    g.SameCycle x y := by
  have he := pair_next hf
  rw [apart_pin h] at he
  exact (he ▸ next_same g {x,y} y : g.SameCycle y x).symm

theorem loop_change (hf : FlipAt f g x y) : loop f x ∪ loop f y = loop g x ∪ loop g y := by
  have hu (f : Perm α) (z : α) : z ∈ loop f x ∪ loop f y ↔ Live f {x,y} z := by simp [Live]
  ext z
  rw [hu,hu]
  have hi : x ∈ ({x,y} : Finset α) := by simp
  have hj : y ∈ ({x,y} : Finset α) := by simp
  exact ⟨hf.live_mono (Arc.start hi).live (Arc.start hj).live,
    hf.symm.live_mono (Arc.start hi).live (Arc.start hj).live⟩

theorem loop_join (hf : FlipAt f g x y) (h : ¬ f.SameCycle x y) :
    loop g x = loop f x ∪ loop f y := by
  rw [loop_change hf,loop_eq (join_flip hf h),union_idempotent]

end Mott.Wind
