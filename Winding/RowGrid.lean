module

public import Winding.OverlapSize

/-! # A deterministic line of test boxes, in either chart's coordinates -/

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

variable {i : Axis} {a j m : ℕ} {η : ℝ} {A' : Point → Prop}


def shift (i : Axis) (a : ℕ) (x : Point) : Point :=
  fun j => x j + if j = i then a else 0

theorem shift_inj (i : Axis) (a : ℕ) : Function.Injective (shift i a) := by
  intro x y he
  exact funext fun j => Nat.add_right_cancel (congrFun he j)

def stake (ℓ : Layout H) (i : Axis) (a : ℕ) (v : Fin (slots ℓ)) : Point :=
  shift i a (fun j => ℓ.o j * ℓ.b^ℓ.d + v.val * (2*spaceOut ℓ))

def stakes (ℓ : Layout H) (i : Axis) (a : ℕ) := univ.image (stake ℓ i a)

theorem stake_shift (ℓ : Layout H) (i : Axis) (a : ℕ) :
    (stakes ℓ i 0).image (shift i a) = stakes ℓ i a := by
  rw [stakes,stakes,image_image]
  apply image_congr
  intro v _
  funext j
  simp [stake,shift]

theorem stake_parent_inj (ℓ : Layout H) (i : Axis) (a : ℕ) :
    Function.Injective (parent (spaceOut ℓ) ∘ stake ℓ i a) := by
  have hp : 0 < spaceOut ℓ := pow_pos ℓ.base_pos _
  have hw (v w : Fin (slots ℓ)) (hv : v.val < w.val) :
      stake ℓ i a v i + spaceOut ℓ < stake ℓ i a w i := by
    have hh := Nat.mul_le_mul_right (2*spaceOut ℓ) hv
    rw [Nat.succ_mul] at hh
    simp only [stake,shift,↓reduceIte]
    omega
  intro v w he
  have hn := same_tile_near hp he i
  rcases lt_trichotomy v.val w.val with hv|hv|hv
  · exact False.elim (not_lt_of_ge hn.2 (hw v w hv))
  · exact Fin.ext hv
  exact False.elim (not_lt_of_ge hn.1 (hw w v hv))

theorem stakes_card (ℓ : Layout H) (i : Axis) (a : ℕ) : (stakes ℓ i a).card = slots ℓ := by
  rw [stakes,card_image_of_injective _ (Function.Injective.of_comp (stake_parent_inj _ _ _)),
    card_univ,Fintype.card_fin]

theorem stakes_in (h : Climb ℓ g u z L) (ha : a ≤ stride ℓ) : stakes ℓ i a ⊆ ℓ.blocks := by
  intro x hx
  obtain ⟨v,_,rfl⟩ := mem_image.mp hx
  rw [Layout.blocks,tiles_cube]
  apply cube_mem.mpr
  intro j
  have hh := Nat.mul_le_mul_right (spaceOut ℓ) v.isLt.le
  have hp := reach_pos ℓ.base_pos ℓ.n
  have hw := overlap_room h
  have hr := hh.trans (overlap_slots h)
  simp only [stake,shift,Nat.mul_left_comm v.val 2]
  unfold stride at *
  split <;> omega

theorem stakes_inj (ℓ : Layout H) (i : Axis) (a : ℕ) (hk : k ≤ 2*ℓ.n+8) :
    Set.InjOn (parent (ℓ.b^k)) (stakes ℓ i a) := by
  intro x hx y hy he
  obtain ⟨v,_,rfl⟩ := mem_image.mp hx
  obtain ⟨w,_,rfl⟩ := mem_image.mp hy
  have hh := congrArg (parent (ℓ.b^(2*ℓ.n+8-k))) he
  rw [parent_extend hk,parent_extend hk] at hh
  exact congrArg _ (stake_parent_inj ℓ i a hh)

theorem stakes_spread (hv : V ⊆ stakes ℓ i a) (hs : V.card ≤ 2^k) : Spread ℓ.b k 1 V := by
  refine ⟨by rwa [one_mul],?_⟩
  intro j X
  rw [one_mul]
  by_cases hj : j ≤ 2*ℓ.n+8
  · refine le_trans (card_le_one.mpr ?_) (show 0 < 2^j by positivity)
    intro x hx y hy
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    obtain ⟨hy,he'⟩ := mem_filter.mp hy
    exact stakes_inj ℓ i a hj (hv hx) (hv hy) (he.trans he'.symm)
  exact (card_filter_le _ _).trans ((card_le_card hv).trans
    ((stakes_card ℓ i a).le.trans (Nat.pow_le_pow_right (by decide) (by omega))))

theorem stakes_light (h : Climb ℓ g u z L) (hv : V ⊆ stakes ℓ i a) : ℓ.light 1 V id := by
  have hh := stakes_spread (k := 2*ℓ.n+8) hv ((card_le_card hv).trans_eq (stakes_card _ _ _))
  simpa only [Nat.cast_one,Layout.light] using hh.sparse (d := ℓ.d) h.radix.spatial

end Mott.Wind
