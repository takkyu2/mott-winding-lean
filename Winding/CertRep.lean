module

public import Winding.RoadGain

/-! # A simultaneous linear representation on a specified class of circuits -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind.Cert
set_option synthInstance.maxSize 512

variable {ι Ω : Type} [Fintype ι] {P Q : Ω → Prop} {W : Ω → ι → ℝ}
  {J K : Finset ι} {m n c : ℕ} {j : ι} {f g h u v : Ω → ℝ}


def Box (J : Finset ι) (n : ℕ) (r : ι → ℝ) :=
  (∀ j, |r j| ≤ n) ∧ ∀ j, j ∉ J → r j = 0

def Rep (P : Ω → Prop) (W : Ω → ι → ℝ) (J : Finset ι) (n : ℕ) (f g : Ω → ℝ) :=
  ∃ r, Box J n r ∧ ∀ ω, P ω → f ω - g ω = ∑ j, r j * W ω j

omit [Fintype ι] in
theorem Box.zero (J : Finset ι) (n : ℕ) : Box J n 0 := by
  constructor <;> simp

omit [Fintype ι] in
theorem Box.add {r t : ι → ℝ} (hr : Box J m r) (ht : Box J n t) : Box J (m+n) (r+t) := by
  refine ⟨fun j => ?_,fun j hj => by rw [Pi.add_apply,hr.2 _ hj,ht.2 _ hj,zero_add]⟩
  rw [Nat.cast_add]
  exact (abs_add_le _ _).trans (add_le_add (hr.1 _) (ht.1 _))

omit [Fintype ι] in
theorem Box.mono {r : ι → ℝ} (hr : Box J m r) (hs : J ⊆ K) (hn : m ≤ n) : Box K n r :=
  ⟨fun j => (hr.1 j).trans (Nat.cast_le.mpr hn),fun j hj => hr.2 j (mt (@hs j) hj)⟩

theorem Rep.same (P : Ω → Prop) (W : Ω → ι → ℝ) (J : Finset ι) (n : ℕ) (f : Ω → ℝ) :
    Rep P W J n f f :=
  ⟨0,Box.zero _ _,fun _ _ => by simp⟩

theorem Rep.trans (hf : Rep P W J m f g) (hg : Rep P W J n g h) :
    Rep P W J (m+n) f h := by
  obtain ⟨r,hr,he⟩ := hf
  obtain ⟨t,ht,hf⟩ := hg
  refine ⟨r+t,hr.add ht,fun ω hw => ?_⟩
  simp only [Pi.add_apply,add_mul,sum_add_distrib,← he _ hw,← hf _ hw]
  ring

theorem Rep.symm (hf : Rep P W J m f g) : Rep P W J m g f := by
  obtain ⟨r,hr,he⟩ := hf
  refine ⟨-r,⟨fun j => by simpa using hr.1 j,fun j hj => by simp [hr.2 j hj]⟩,fun ω hw => ?_⟩
  simp only [Pi.neg_apply,neg_mul,sum_neg_distrib,← he _ hw,neg_sub]

theorem Rep.rewrite (hf : Rep P W J n f g) (he : ∀ ω, P ω → f ω - g ω = u ω - v ω) :
    Rep P W J n u v := by
  obtain ⟨r,hr,hf⟩ := hf
  exact ⟨r,hr,fun ω hw => (he ω hw).symm.trans (hf ω hw)⟩

theorem Rep.mono (hf : Rep P W J m f g) (hq : ∀ ω, Q ω → P ω) (hs : J ⊆ K) (hn : m ≤ n) :
    Rep Q W K n f g := by
  obtain ⟨r,hr,hf⟩ := hf
  exact ⟨r,hr.mono hs hn,fun ω hw => hf ω (hq ω hw)⟩

theorem Rep.bound (hf : Rep P W J m f g) (hn : m ≤ n) : Rep P W J n f g :=
  hf.mono (fun _ => id) (Subset.refl _) hn

theorem Rep.at_gate (hj : j ∈ J) (he : ∀ ω, P ω → f ω - g ω = W ω j) :
    Rep P W J 1 f g := by
  refine ⟨fun i => if i = j then 1 else 0,⟨?_,?_⟩,?_⟩
  · intro i; dsimp only; split <;> norm_num
  · intro i hi; exact ite_eq_right (by rintro rfl; exact hi hj)
  exact fun ω hw => by simp [ite_mul,he ω hw]

theorem Rep.two_sides (hj : j ∈ J) (he : ∀ ω, P ω → f ω - g ω = 2*W ω j) :
    Rep P W J 2 f g := by
  refine ⟨fun i => if i = j then 2 else 0,⟨?_,?_⟩,?_⟩
  · intro i; dsimp only; split <;> norm_num
  · intro i hi; exact ite_eq_right (by rintro rfl; exact hi hj)
  exact fun ω hw => by simp [ite_mul,he ω hw]

end Mott.Wind.Cert
