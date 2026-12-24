module

public import Winding.CertLinks
public import Winding.VoltageVariation

/-! # Recording the time-zero pins and both exits of every eligible gate -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind
set_option synthInstance.maxSize 512
open BoxGrid Chime Atlas

variable {L H R n m p d N M : ℕ} [NeZero L]
  {X Y x y : Point} {i : Axis} {s t δ : Site L} {ℓ : Layout H}

variable {τ : Type} {K : ℕ} [NeZero K] [NeZero p] [Fintype τ] [DecidableEq τ]
  {B : Book τ L K n m p d} {a b : Fin p} {j : B.Mark}
  {v w : Port p n m} {l l' : Stamp n m}

variable {α : Stamp N M ≃ τ} {h k : Stamp N M} {t₀ : Fin (N+1)}

namespace Signal
variable (D : Signal B)

variable {δ : Site L}

variable {T V k₀ a₀ : ℕ} {f : Site T → Fin p} {u q : Site T} {word : List (Ringing T)}
  {histo : Stamp N M → Chime T} {P : Picker B.Mark (Stamp N M)}


def key (α : Stamp N M ≃ τ) (H V : ℕ) (s : Site L) :=
  ((D.short α H V s).image (fun t => rootPort n m (B.name t))) ∪
    ((D.links α H V s).image (fun j => D.net.run (fun _ => false) (D.net.left j)) ∪
     (D.links α H V s).image (fun j => D.net.run (fun _ => false) (D.net.right j)))

def keyCost (H V : ℕ) := vicinityVolume H * (1 + 2 * (V : ℝ))

theorem key_size (α : Stamp N M ≃ τ) (H V : ℕ) (s : Site L) :
    ((D.key α H V s).card : ℝ) ≤ keyCost H V := by
  have hn : (D.key α H V s).card ≤ (D.short α H V s).card +
      ((D.links α H V s).card + (D.links α H V s).card) :=
    (card_union_le _ _).trans (Nat.add_le_add card_image_le
      ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)))
  refine (Nat.cast_le.mpr hn).trans ?_
  push_cast
  unfold keyCost
  linarith [D.short_size α H V s,D.links_size α H V s]

omit [NeZero L] in
theorem key_output (hj : j ∈ D.links α H V s) (hi : B.Input j v) :
    D.path v ∈ D.key α H V s := by
  apply mem_union_right
  have he := Probe.inputs D.net (B.contacts.built _) j D.c (fun _ => false)
  change v = D.net.left j ∨ v = D.net.right j at hi
  rcases hi with rfl|rfl
  · rcases he with he|he
    · exact mem_union_left _ (mem_image.mpr ⟨j,hj,he.1.symm⟩)
    exact mem_union_right _ (mem_image.mpr ⟨j,hj,he.1.symm⟩)
  rcases he with he|he
  · exact mem_union_right _ (mem_image.mpr ⟨j,hj,he.2.symm⟩)
  exact mem_union_left _ (mem_image.mpr ⟨j,hj,he.2.symm⟩)

abbrev Test (B : Book τ L K n m p d) := Toss B.Mark × Fin p

def repin (ω : Test B) : Signal B := {D with c := ω.1, root := ω.2}

def currents (ω : Test B) :=
  Probe.voltageGap D.net (filmD B.slots (seam D.axis) B.z) (D.repin ω).focus (D.repin ω).wire

def keeps (U : Finset (Port p n m)) (ω : Test B) :=
  U ⊆ (D.repin ω).wire

def retains (α : Stamp N M ≃ τ) (H V : ℕ) (s : Site L) :=
  D.keeps (D.wire ∩ D.key α H V s)

omit [NeZero L] [Fintype τ] [DecidableEq τ] in
theorem repin_self : D.repin (D.c,D.root) = D := rfl

omit [NeZero L] in
theorem retains_self (α : Stamp N M ≃ τ) (H V : ℕ) (s : Site L) :
    D.retains α H V s (D.c,D.root) := inter_subset_left

omit [NeZero L] in
theorem retain_active (ha : localName (B := B) H δ s a) (hc : (D.rail α a).card ≤ V)
    (hh : D.active (0,0) a) (ω : Test B) (hw : D.retains α H V s ω) :
    (D.repin ω).active (0,0) a := by
  apply hw
  refine mem_inter.mpr ⟨hh,mem_union_left _ ?_⟩
  obtain ⟨t,ht,_,rfl,hd⟩ := ha
  exact mem_image.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,ht,hd,hc⟩,by rw [mark_zero]; rfl⟩

end Signal
end Mott.Wind
