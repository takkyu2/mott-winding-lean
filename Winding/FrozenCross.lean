module

public import Winding.FrozenBill

/-! # Cross terms between two nested reveal schedules -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Freeze
set_option synthInstance.maxSize 512

variable {ι : Type} [Fintype ι] [DecidableEq ι] (C : Coins ι)
  (u w : Toss ι → ℝ) {J K F : Finset ι} {d : ℝ} {x : Toss ι}

variable {G : Finset ι}

def pairing (J K : Finset ι) :=
  C.law.eval fun a => w a * conditional C u w J a * conditional C u w K a

def cross (J K F G : Finset ι) :=
  C.law.eval fun a => w a * (conditional C u w K a - conditional C u w J a) *
    (conditional C u w G a - conditional C u w F a)

theorem pairing_symm (J K : Finset ι) : pairing C u w J K = pairing C u w K J :=
  C.law.eval_congr fun _ _ => by ring

theorem pairing_of_subset (hu : ∀ a, 0 ≤ u a) (hw : ∀ a, u a ≤ w a) (hk : K ⊆ J) :
    pairing C u w J K = potential C u w J := by
  rw [pairing_symm]
  exact projection C u w hu hw ((conditional_ignores C u w J).mono hk)

theorem cross_eq (J K F G : Finset ι) :
    cross C u w J K F G =
      (pairing C u w K G - pairing C u w K F) -
      (pairing C u w J G - pairing C u w J F) := by
  unfold cross pairing
  rw [← Weighted.eval_sub,← Weighted.eval_sub,← Weighted.eval_sub]
  exact C.law.eval_congr fun _ _ => by ring

theorem intersection (hu : ∀ a, 0 ≤ u a) (hw : ∀ a, u a ≤ w a)
    (hk : K ⊆ J) (hf : F ⊆ J) (hg : G ⊆ K) :
    cross C u w J K F G = cross C u w (K ∪ F) K F (K ∩ F) := by
  rw [cross_eq,cross_eq,pairing_of_subset C u w hu hw hg,
    pairing_of_subset C u w hu hw (hg.trans hk),pairing_of_subset C u w hu hw hf,
    pairing_of_subset C u w hu hw inter_subset_left,
    pairing_of_subset C u w hu hw (inter_subset_left.trans subset_union_left),
    pairing_of_subset C u w hu hw subset_union_right,sub_self,sub_self]

theorem crossing_bound (hu : ∀ a, 0 ≤ u a) (hw : ∀ a, u a ≤ w a)
    (hk : K ⊆ J) (hf : F ⊆ J) (hg : G ⊆ K) :
    2 * cross C u w J K F G ≤ spent C u w (K ∪ F) K + spent C u w F (K ∩ F) := by
  rw [intersection C u w hu hw hk hf hg,cross,spent,spent,← Weighted.eval_mul,← Weighted.eval_add]
  refine C.law.eval_mono fun a _ => ?_
  have ht := mul_nonneg ((hu a).trans (hw a))
    (sq_nonneg ((conditional C u w K a - conditional C u w (K ∪ F) a) -
      (conditional C u w (K ∩ F) a - conditional C u w F a)))
  linarith only [ht]

theorem separated (hu : ∀ a, 0 ≤ u a) (hw : ∀ a, u a ≤ w a)
    (hk : K ⊆ J) (hf : F ⊆ K) (hg : G ⊆ F) : cross C u w J K F G = 0 := by
  rw [cross_eq,pairing_of_subset C u w hu hw (hg.trans hf),
    pairing_of_subset C u w hu hw hf,pairing_of_subset C u w hu hw ((hg.trans hf).trans hk),
    pairing_of_subset C u w hu hw (hf.trans hk),sub_self,sub_self,sub_zero]

end Mott.Wind.Freeze
