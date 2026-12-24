module

public import Mott.Ordered
public import Mott.Overlay

/-! # Physical permutation on the compressed clock -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

variable {ι τ γ : Type} {p : ℕ}

variable {N M Q b d : ℕ}


def seamOnly (N M : ℕ) (σ : Wiring p) : Reel p N M :=
  fun j i => if (j,i) = terminal N M then σ else 1

theorem seam_turn (w : Reel p N M) (σ : Wiring p) :
    turn (fun j i => seamOnly N M σ j i * w j i) = σ * turn w := by
  let u : Reel p N M := fun j i => seamOnly N M σ j i * w j i
  have he (t : Stamp N M) : offsetPerm u t = offsetPerm w t := by
    refine tick_induction (A := fun z => offsetPerm u z = offsetPerm w z) (by simp) ?_ t
    intro z hz ih
    rw [← advance_at u hz,← advance_at w hz,ih]
    simp [u,seamOnly,hz]
  change turn u = _
  rw [← finish_at u,← finish_at w,he]
  simp [u,seamOnly,terminal,mul_assoc]

namespace Stage
variable (D : Stage ι (Stamp N M) p) (σ : Wiring p) (c : Toss ι)

def machine [DecidableEq ι] : Switches ι (Port p N M) := D.network (dial (seamOnly N M σ))

theorem built_machine [DecidableEq ι] : (D.machine σ).Built := D.built _

def reel : Reel p N M := fun j i => D.stepAt c (j,i)

theorem as_dial [DecidableEq ι] :
    (D.machine σ).run c = dial (fun j i => seamOnly N M σ j i * D.reel c j i) := by
  ext ⟨⟨j,i⟩,a⟩ : 1
  change dial (seamOnly N M σ) (D.flip c ((j,i),a)) = _
  rw [← D.step_apply]
  rfl

theorem machine_section [DecidableEq ι] :
    SectionOf ((D.machine σ).run c) (σ * turn (D.reel c)) (sectionAt (0,0)) := by
  rw [as_dial,← seam_turn]; exact dial_section _

theorem arranged (A : Stage ι τ p) (e : τ ↪ Fin m) (α : Stamp N M ≃ τ)
    (ha : StrictMono (fun i => e (α (finProdFinEquiv.symm i)))) :
    turn ((A.reindex α.symm.toEmbedding).reel c) = cascade ((A.reindex e).stepAt c) := by
  rw [A.compress c e (finProdFinEquiv.symm.trans α) ha,turn,← flat_cascade]
  apply congrArg cascade; funext i
  let t := finProdFinEquiv.symm i
  have he := A.reindex_apply c α.symm.toEmbedding (α t)
  simp only [Equiv.toEmbedding_apply,Equiv.symm_apply_apply] at he
  exact he

end Stage

set_option synthInstance.maxSize 512
namespace Book
variable {K : ℕ} [NeZero K] [NeZero p] (B : Book τ L K n m p d)
  {π : Reel p n m} (α : Stamp N M ≃ τ) (hπ : B.chart.Follows π)

def boardStage : Stage B.Mark (Stamp N M) p := (B.panel hπ).reindex α.symm.toEmbedding

def switchboard [DecidableEq τ] : Switches B.Mark (Port p N M) :=
  (B.boardStage α hπ).machine (turn π)

theorem board_section [DecidableEq τ] (c : Toss B.Mark)
    (ha : StrictMono (fun i => B.cal.layer (α (finProdFinEquiv.symm i)))) :
    SectionOf ((B.switchboard α hπ).run c) (turn (B.contacts.replace c π))
      (sectionAt (0,0)) := by
  rw [B.turn_layers hπ,← (B.panel hπ).arranged c B.cal.layer α ha]
  exact (B.boardStage α hπ).machine_section _ _

end Book

end Mott
