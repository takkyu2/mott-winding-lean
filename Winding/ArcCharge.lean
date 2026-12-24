module

public import Winding.Slit
public import Winding.Shadow

/-! # Charging short arcs by the predecessor of each endpoint

For fixed first label, two distinct final labels have different
predecessor pins. Hence the number of returns is paid only once. -/

@[expose] public section
noncomputable section
open Classical Equiv Finset
namespace Mott.Wind
open Samplers
set_option synthInstance.maxSize 512

variable {S U V ι α : Type} [Fintype S] [Fintype U] [Fintype V] [Fintype ι]
  {p : ℕ} [NeZero p] {n : Occ S p} {q : Tip S p} {ok : S → Prop}
  {e : Fin p ↪ α} {g : U → S} {T : Finset α}
  {A : ι → Weighted S} {x : ι × V → U → S} {c d : ℝ} {δ : ℝ}

variable {N M t : ℕ} {E : Finset (Fin p)}
  {P : Finset (Port p N M)} {F : Perm (Port p N M)}

variable {R : Finset (Port p N M)} {f : Wiring p}

def arcFee (F : Perm (Port p N M)) (P : Finset (Port p N M)) (E : Finset (Fin p))
    (f : Wiring p) (t m : ℕ) (z : Port p N M) :=
  (∑ a ∈ P, flag (z ∈ cutShadow F t {a})) + m*flag (blind E f t z.2)

omit [NeZero p] in
theorem fee_pos (z : Port p N M) (f : Wiring p) (m : ℕ) :
    0 ≤ arcFee F P E f t m z :=
  add_nonneg (sum_nonneg fun _ _ => flag_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (flag_nonneg _))

def closeTo (E : Finset (Fin p)) (f : Wiring p) (t : ℕ) (i j : Fin p) :=
  Short f t i j ∨ blind E f t i

omit [NeZero p] in
theorem forward_count (hl : ∀ a, (F ^ ((M+1)*(N+1))) (sectionAt (0,0) a) =
      sectionAt (0,0) (f a)) (he : ∀ z ∈ R, z.1 = (0,0)) {m : ℕ} (hm : R.card ≤ m)
    (P : Finset (Port p N M)) (E : Finset (Fin p)) (t : ℕ) (z : Port p N M) (hz : z ∈ R) :
    (∑ y ∈ R, flag (closeTo E f t z.2 y.2)) ≤ (1+(returns F (R ∪ P) R:ℝ)) +
        arcFee F P E f t m z := by
  let b := (nextPin F (R ∪ P)).symm
  let h := fun v => if v ∈ P then flag (z ∈ cutShadow F t {v}) else 0
  have eq (x) (hx : x ∈ R) : (sectionAt (0,0) : Fin p ↪ Port p N M) x.2 = x :=
    Prod.ext (he x hx).symm rfl
  have step (y) (hy : y ∈ R) :
      flag (closeTo E f t z.2 y.2) ≤ ((if z = y then (1:ℝ) else 0) +
        received F (R ∪ P) R y) + (h (b y) + flag (blind E f t z.2)) := by
    have hn : 0 ≤ h (b y) := ite_nonneg (flag_nonneg _) le_rfl
    have hr : 0 ≤ received F (R ∪ P) R y := flag_nonneg _
    have hd := flag_nonneg (blind E f t z.2)
    have hc : 0 ≤ (if z = y then (1:ℝ) else 0) := ite_nonneg zero_le_one le_rfl
    by_cases hs : closeTo E f t z.2 y.2
    swap
    · rw [flag_zero hs]; exact add_nonneg (add_nonneg hc hr) (add_nonneg hn hd)
    rw [flag_one hs]
    by_cases hzy : z = y
    · rw [ite_eq_left hzy]
      linarith only [hr, hn, hd]
    rw [ite_eq_right hzy]
    rcases hs with hs | hs
    · have hp : b y ∈ R ∪ P := next_mem F.symm (mem_union_left _ hy)
      rcases mem_union.mp hp with hu|hu
      · rw [received_pin (mem_union_left _ hy),flag_one hu]
        linarith only [hn,hd]
      have hi := hs.map hl
      rw [eq z hz,eq y hy] at hi
      obtain ⟨r,hr',he'⟩ := short_previous hi (mem_union_left P hz) (mem_union_left P hy) hzy
      have hh : h (b y) = 1 := by
        unfold h
        rw [ite_eq_left hu,flag_one (show z ∈ cutShadow F t {b y} from
          mem_filter.mpr ⟨shadow_later hr' (mem_singleton.mpr he'),he z hz⟩)]
      linarith only [hr,hd,hh]
    have hh := flag_one hs
    linarith only [hr,hn,hh]
  have hsum : ∑ y ∈ R, h (b y) ≤ ∑ v ∈ P, flag (z ∈ cutShadow F t {v}) := by
    rw [← sum_image b.injective.injOn]
    unfold h
    rw [← sum_filter,filter_mem_eq_inter]
    exact sum_le_sum_of_subset_of_nonneg inter_subset_right fun _ _ _ => flag_nonneg _
  refine (sum_le_sum step).trans ?_
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_ite_eq,ite_eq_left hz,
    ← returns_in F subset_union_left,sum_const,nsmul_eq_mul]
  exact add_le_add le_rfl (add_le_add hsum
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) (flag_nonneg _)))

end Mott.Wind
