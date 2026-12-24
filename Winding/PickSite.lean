module

public import Winding.Detour

/-! # A single choice of representative on the physical torus

The rule for selecting an active site does not see the chart number. Only
the verification of its existence uses a chart.
-/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind
set_option synthInstance.maxSize 512
open BoxGrid Chime Atlas

variable {L H R n m p d N M : ℕ} [NeZero L]
  {X Y x y : Point} {i : Axis} {s t δ : Site L} {ℓ : Layout H}


def around (R : ℕ) (s t : Site L) := ∀ j, ringSep (s j) (t j) ≤ R

omit [NeZero L] in
theorem around.length (h : around R s t) : separation s t ≤ 3*R := by
  refine (sum_le_sum (s := univ) (fun i _ => h i)).trans_eq ?_
  simp [Axis]

theorem close_around (h : Near R (coords (s-δ)) (coords (t-δ))) : around R s t := by
  intro j
  have ht := h j
  unfold coords at ht
  have he : ringSep ((s-δ) j) ((t-δ) j) = ringSep (s j) (t j) := by
    simp only [Pi.sub_apply,sub_eq_add_neg,Circle.dist_shift]
  rw [← he]
  unfold ringSep Nat.dist; omega

theorem around.lift (h : around R s t) (hs : cushioned R δ s) :
    Near R (coords (s-δ)) (coords (t-δ)) := by
  intro j
  have hi : ringSep ((s-δ) j) ((t-δ) j) ≤ R := by
    simp only [Pi.sub_apply,sub_eq_add_neg,Circle.dist_shift]
    exact h j
  have := hs j
  unfold ringSep Nat.dist at hi
  unfold coords
  omega

omit [NeZero L] in
theorem center_pad (h : Zone H L (parent H (coords (s-δ)))) (hp : 0 < H) :
    cushioned H δ s := by
  intro j
  have hi := h j
  have he := parent_cell hp (coords (s-δ)) j
  unfold coords at hi he; omega

omit [NeZero L] in
theorem cushioned.mono (h : cushioned H δ s) (hr : R ≤ H) : cushioned R δ s :=
  fun j => by have := h j; omega

variable {τ : Type} {K : ℕ} [NeZero K] [NeZero p] [Fintype τ] [DecidableEq τ]
  {B : Book τ L K n m p d} {a b : Fin p} {j : B.Mark}
  {v w : Port p n m} {l l' : Stamp n m}

variable {α : Stamp N M ≃ τ} {h k : Stamp N M} {t₀ : Fin (N+1)}

namespace Signal
variable (D : Signal B)

variable {δ : Site L}

variable [NeZero (3*H)] {g : Garden H L} {w : Point → τ → Chime (3*H)}
  {A : Point → Prop}

def usable (s : Site L) := B.Regular s ∧ D.active (0,0) (B.name s)
def found (R : ℕ) (s : Site L) := ∃ t, D.usable t ∧ around R s t
def pick (R : ℕ) (s : Site L) :=
  if h : D.found R s then h.choose else s

def extend (R : ℕ) (s : Site L) :=
  D.value (D.pick R s) - chartJump R D.axis s (D.pick R s)

omit [NeZero L] [Fintype τ] [NeZero (3*H)] in
theorem pick_ok (hf : D.found R s) : D.usable (D.pick R s) ∧ around R s (D.pick R s) := by
  rw [pick,dite_eq_left hf]
  exact hf.choose_spec

omit [NeZero (3*H)] in
theorem pick_lift (hf : D.found R s) (hs : cushioned R δ s) (hl : 2*R < L) :
    D.extend R s - gauge D.axis δ s =
      D.reading δ (0,0) (B.name (D.pick R s)) := by
  obtain ⟨hu,ha⟩ := D.pick_ok hf
  rw [extend,chartJump_sub (ha.lift hs) hl,reading,D.start hu.1]
  ring

omit [Fintype τ] in
theorem available (ho : Ordered B α) (hz : ℓ.zoned L)
    {w : Point → τ → Chime (3*H)}
    (hp : Patch B g δ α D.aligned w ℓ D.root D.c A)
    (hx : Safe H (8*ℓ.B) (intact ℓ A) (coords (s-δ))) :
    D.found (ℓ.B/16) s := by
  let F := localAtlas B g δ α D.aligned w
  let x := coords (s-δ)
  have hr := ℓ.room
  have hg := ℓ.gap
  have hq := quiet_bound (F := F) (by omega : 8*ℓ.B ≤ H) g.side
    (fun X h => (hp.fit X h).sparse) hx
  let f : Fin (27*ℓ.K+1) → Point := fun i j => x j + i.val
  have hi : Function.Injective f := fun i j he => Fin.ext (Nat.add_left_cancel (congrFun he 0))
  have hn (i : Fin (27*ℓ.K+1)) : Near (ℓ.B/16) x (f i) := by
    intro j; unfold f; omega
  by_contra he
  let P : Finset (Port p N M) := {rootPort N M D.root}
  have hs : univ.image f ⊆ (ball (8*ℓ.B) x).filter (F.dark P D.c 0) := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    have hy := (hn i).mono (by omega : ℓ.B/16 ≤ 8*ℓ.B)
    have hk := hx _ hy
    have hz' := hz _ hk.1
    refine mem_filter.mpr ⟨mem_ball.mpr hy,fun h => he ⟨wrap L (f i)+δ,⟨?_,?_⟩,?_⟩⟩
    · exact (hp.shows _ hk).1 _ (local_window hz')
    · exact (D.section_iff ho _).mpr h
    apply close_around (δ := δ)
    rw [add_sub_cancel_right,coords_wrap (fun j => by have := hz'.inner g.side j; omega)]
    exact hn i
  have hl := (card_le_card hs).trans hq
  rw [card_image_of_injective _ hi,card_univ,Fintype.card_fin] at hl
  omega

end Signal
end Mott.Wind
