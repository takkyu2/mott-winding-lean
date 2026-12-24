module

public import Winding.Gauge

/-! # The incoming voltage on the fine physical clock

The charge subtracted at the root is included already in the voltage at
time zero. All later transitions used in a row avoid the temporal seam.
-/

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


structure Signal (B : Book τ L K n m p d) where
  π : Reel p n m
  c : Toss B.Mark
  axis : Axis
  root : Fin p
  aligned : B.Aligned π


namespace Signal
variable (D : Signal B)

def focus := rootPort n m D.root
def net := B.contacts.circuit D.π
def path := D.net.run D.c
def wire := loop D.path D.focus
def charge := centered D.wire D.focus (filmD B.slots (seam D.axis) B.z)
def drop (j : B.Mark) := bill D.net D.wire D.focus D.charge j
def loss := current B D.axis D.focus D.π D.c
def incoming := entering D.net D.wire D.focus D.charge
def relative (δ : Site L) (v : Port p n m) := D.incoming v - gauge D.axis δ (B.chart.dest v)
def value (s : Site L) := D.incoming (rootPort n m (B.name s))

omit [NeZero L] in
theorem drop_pos (j : B.Mark) : 0 ≤ D.drop j := bill_nonneg _ _ _ _ _

omit [NeZero L] in
theorem loss_eq : D.loss = ∑ j, D.drop j := rfl

omit [NeZero L] [Fintype τ] in
theorem neutral : ∑ v ∈ D.wire, D.charge v = 0 :=
  centered_sum (own _ _) _

omit [NeZero L] [Fintype τ] in
theorem forward (hv : v ∈ D.wire) : D.path v ∈ D.wire :=
  (loop_closed (listed D.path D.focus) _).mpr hv

omit [NeZero L] [Fintype τ] in
theorem moves (v : Port p n m) : B.chart.site (D.path v) = B.chart.dest v := by
  rw [path,net,Contacts.circuit_run]
  exact B.contacts.change_follows _ D.aligned.follows _

omit [NeZero L] in
theorem start (hs : B.Regular s) (δ : Site L) :
    D.relative δ (markPort D.π (0,0) (B.name s)) = D.value s - gauge D.axis δ s := by
  have hh : B.chart.site (rootPort n m (B.name s)) = s := B.name_site hs
  have he : B.chart.dest (rootPort n m (B.name s)) = s :=
    (B.idle_dest (by rw [hh]; exact B.quiet_zero hs)).trans hh
  rw [relative,mark_zero,← show rootPort n m (B.name s) = sectionAt (0,0) (B.name s) from rfl,he]
  rfl

omit [NeZero L] [Fintype τ] [DecidableEq τ] in
theorem close (hs : B.Regular s) (l : Stamp n m) :
    separation s (B.chart.site (markPort D.π l (B.name s))) ≤ 1 := by
  have ht := B.stable D.aligned hs l
  by_cases hf : B.Free l s
  · rw [ht.1 hf,sep_self]; omega
  unfold Book.Free at hf
  push Not at hf
  obtain ⟨j,hj,hb⟩ := hf
  have he := ht.2 j hj hb
  let z := markPort D.π (B.path j).a (B.name s)
  have hi : B.Input j z := B.input_iff.mpr ⟨rfl,he.symm ▸ hj⟩
  have hh := B.between D.aligned.follows hi hb
  unfold z at hh
  rw [carry_mark] at hh
  have hv := B.follows_edge z
  rw [B.launch_dest j (B.input_iff.mp hi).1 (B.input_iff.mp hi).2,
    show B.chart.site z = s from he,← hh] at hv
  simpa only [sep_self,zero_add] using (cubic_sep s hv).2

theorem balance (hn : D.focus ≠ D.path v) (hs : cushioned 1 δ (B.chart.site (D.path v))) :
    D.relative δ (D.path v) = field D.net D.wire D.focus D.charge (D.path v) -
      gauge D.axis δ (B.chart.dest v) := by
  have he : D.charge (D.path v) = gauge D.axis δ (B.chart.dest (D.path v)) -
      gauge D.axis δ (B.chart.dest v) := by
    rw [charge,centered,ite_eq_right hn,sub_zero,filmD_site,seam_at B.large hs
      (B.follows_edge (D.path v)),D.moves]
  rw [relative,incoming,entering,he]
  ring

end Signal
end Mott.Wind
