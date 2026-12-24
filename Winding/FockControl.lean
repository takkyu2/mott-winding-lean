module

public import Winding.FockBand

/-! # Support under observations starting from a single excited mode -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Fock
set_option synthInstance.maxSize 512

open Probe
variable {κ : Type} [Fintype κ] [LinearOrder κ] {ι : Type}
variable (F : Frame ι κ) {i j : ι}

def Controlled (v : κ → ℝ) (S : Finset κ) (X : State κ) :=
  Band S (0+1) X ∧ Band S 0 (blade v X)

variable {v : κ → ℝ} {S : Finset κ} {X : State κ}

theorem controlled_init (v : κ → ℝ) : Controlled v ∅ (blade v vac) := by
  refine ⟨(band_vac _).second v,?_⟩
  rw [blade_sq]
  exact (band_vac _).smul _

theorem controlled_read (hx : Controlled v S X) (hi : F.site i ∉ S) :
    Controlled v (insert (F.site i) S) (read F i X) := by
  rw [read_at]
  refine ⟨Band.first (hx.1.second _) hi,?_⟩
  rw [blade_left,eq_sub_of_add_eq (blade_pair v (F.mode i) X)]
  exact (Band.first ((hx.1.smul _).sub (hx.2.second _)) hi).neg

theorem controlled_half (hx : Controlled v S X) (hi : F.site i ∉ S) (a : Toss ι) :
    Controlled v (insert (F.site i) S) (half F a i X) := by
  have hr := controlled_read F hx hi
  rw [half_at,Controlled,map_smul,map_add,map_smul]
  exact ⟨((hx.1.weaken hi).add (hr.1.smul _)).smul _,
     ((hx.2.weaken hi).add (hr.2.smul _)).smul _⟩

variable [DecidableEq ι]

theorem controlled_sieve (v : κ → ℝ) (a : Toss ι) {s : List ι} (hs : s.Nodup) :
    Controlled v (s.toFinset.image F.site) (sieve F a s (blade v vac)) := by
  induction s with
  | nil => simpa only [List.toFinset_nil,image_empty,sieve,LinearMap.id_apply] using controlled_init v
  | cons j s ih =>
    rw [sieve_cons,List.toFinset_cons,image_insert]
    apply controlled_half F (ih hs.of_cons) _ a
    simp [List.nodup_cons.mp hs |>.1]

end Mott.Wind.Fock
