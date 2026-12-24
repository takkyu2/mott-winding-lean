module

public import Mott.Flow

/-! # Revealing all cycles that miss the pins
The visible switches may include an adaptively inspected part of the pinned paths. -/

@[expose] public section
noncomputable section
open Classical Equiv Finset
namespace Mott

variable {ι : Type} [DecidableEq ι]

variable {α : Type} [Finite α] {x y : Toss ι} {P E T : Finset α}


namespace Switches
variable {Γ : Type} {D : Switches ι α} {H : Toss ι → Γ} {F : Finset ι}
  {i : ι} {a b : α}

structure Snapshot (D : Switches ι α) (H : Toss ι → Γ) (P : Finset α) (x : Toss ι)
    (F : Finset ι) : Prop where
  exact : ∀ y, H y = H x ↔ (∀ z, Live (D.run y) P z ↔ Live (D.run x) P z) ∧
    (∀ i ∈ F, y i = x i)
  live : ∀ i, i ∉ F → Live (D.run x) P (D.left i) ∧ Live (D.run x) P (D.right i)

variable [Fintype ι]

def seen (D : Switches ι α) (P : Finset α) (S : Toss ι → Finset ι) (x : Toss ι) :=
  S x ∪ univ.filter fun i => ¬(Live (D.run x) P (D.left i) ∧ Live (D.run x) P (D.right i))

def expose (D : Switches ι α) (P : Finset α) (S : Toss ι → Finset ι) (x : Toss ι) :=
  (Live (D.run x) P, fun i => if i ∈ D.seen P S x then some (x i) else none)

omit [Finite α] in
theorem snapshot (D : Switches ι α) (P : Finset α) (S : Toss ι → Finset ι)
    (hs : ∀ x y, (∀ i ∈ S x, y i = x i) → S y = S x)
    (x : Toss ι) : D.Snapshot (D.expose P S) P x (D.seen P S x) := by
  constructor
  · intro y
    rw [expose,expose,Prod.mk.injEq]
    constructor
    · rintro ⟨he,h⟩
      refine ⟨fun z => Iff.of_eq (congrFun he z),?_⟩
      intro i hi
      have ha := congrFun h i
      simp only [ite_eq_left hi] at ha
      split at ha
      · exact Option.some.inj ha
      contradiction
    rintro ⟨he,h⟩
    have h' : Live (D.run y) P = Live (D.run x) P := funext fun z => propext (he z)
    have hs' : S y = S x := hs x y fun i hi => h _ (mem_union_left _ hi)
    have hu : D.seen P S y = D.seen P S x := by simp only [seen,hs',h']
    refine ⟨h',funext fun i => ?_⟩
    rw [hu]
    split
    · rw [h i ‹_›]
    rfl
  · intro i hi
    by_contra hn
    exact hi (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hn⟩))

omit [Fintype ι] [Finite α] in
theorem Snapshot.exchange (hs : D.Snapshot H P x F) (hi : i ∉ F) (hy : H y = H x)
    {w : Toss ι} (he : Apart {i} y w)
    (hl : ∀ z, Live (D.run y) P z ↔ Live (D.run w) P z) : H w = H x := by
  obtain ⟨h,h'⟩ := (hs.exact _).mp hy
  exact (hs.exact _).mpr ⟨fun z => (hl z).symm.trans (h z),
    fun k hk => (he k (by rw [mem_singleton]; rintro rfl; contradiction)).symm.trans (h' k hk)⟩

def contrast (D : Switches ι α) (P T : Finset α) (i : ι) (x : Toss ι) :=
  sent (D.run x) P T (D.left i) - sent (D.run x) P T (D.right i)

omit [Fintype ι] in
theorem Snapshot.distinct (hs : D.Snapshot H P x F) (hi : i ∉ F) (hy : H y = H x)
    {w : Toss ι} (he : Apart {i} y w) (hn : D.contrast P T i y ≠ 0) :
    H w = H x ∧ D.contrast P T i y = D.contrast P T i w := by
  by_cases ht : y i = w i
  · rw [← he.eq_of_at ht]; exact ⟨hy,rfl⟩
  have hf := D.toggle i y w he ht
  obtain ⟨ha,hb⟩ := hs.live _ hi
  have hl := ((hs.exact _).mp hy).1
  obtain ⟨j,hj⟩ := ((hl _).mpr ha).arc
  obtain ⟨k,hk⟩ := ((hl _).mpr hb).arc
  have hne : j ≠ k := by
    rintro rfl; exact hn (by rw [contrast,hj.sent_eq,hk.sent_eq,sub_self])
  refine ⟨hs.exchange hi hy he (hf.live_iff hj hk hne),?_⟩
  rw [contrast,contrast,hj.sent_eq,hk.sent_eq,(hf.arc_fixed hj hk hne).sent_eq,
    (hf.swap.arc_fixed hk hj hne.symm).sent_eq]

omit [Fintype ι] in
theorem Snapshot.ignores (hs : D.Snapshot H P x F) (hi : i ∉ F) (T : Finset α) :
    Ignores {i} (fun y => D.contrast P T i y * flag (H y = H x)) := by
  intro y w he
  have h (y w) (he : Apart {i} y w)
      (hn : D.contrast P T i y * flag (H y = H x) ≠ 0) :
      D.contrast P T i y * flag (H y = H x) = D.contrast P T i w * flag (H w = H x) := by
    have hy : H y = H x := by
      by_contra h; exact hn (by rw [flag_zero h,mul_zero])
    obtain ⟨hw,hh⟩ := hs.distinct hi hy he (T := T) (left_ne_zero_of_mul hn)
    rw [hh,flag_one hy,flag_one hw]
  by_cases hy : D.contrast P T i y * flag (H y = H x) = 0
  · by_cases hw : D.contrast P T i w * flag (H w = H x) = 0
    · exact hy.trans hw.symm
    exact (h w y he.symm hw).symm
  exact h y w he hy

end Switches
end Mott
