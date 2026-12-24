module

public import Winding.CertHits

/-! # Counting the merges that can alter a local decision -/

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


variable {U U' Z Z' : Finset (Port p n m)} {e e' : Samples ℓ}
  {A₁ A₂ : Finset (Samples ℓ)}

def screen (α : Stamp N M ≃ τ) (ℓ : Layout H) (s : Site L) :=
  (nearby 1 s).biUnion (D.key α H ℓ.B)

def screenCost (ℓ : Layout H) := vicinityVolume 1 * keyCost H ℓ.B

theorem screenCost_pos (ℓ : Layout H) : 0 ≤ screenCost ℓ := by
  unfold screenCost keyCost vicinityVolume
  positivity

theorem screen_size (α : Stamp N M ≃ τ) (ℓ : Layout H) (s : Site L) :
    ((D.screen α ℓ s).card : ℝ) ≤ screenCost ℓ := by
  refine (Cert.union_size (nearby 1 s) _ (D.key_size α H ℓ.B)).trans ?_
  exact mul_le_mul_of_nonneg_right (nearby_le _ _) (by unfold keyCost vicinityVolume; positivity)

omit [NeZero L] in
theorem record_same (hz : Disjoint Z (D.screen α ℓ s)) (U : Finset (Port p n m))
    (ht : separation s t ≤ 16) :
    D.record α ℓ t (U ∪ Z) = D.record α ℓ t U :=
  Cert.hidden hz (fun _ h => mem_biUnion.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,ht⟩,h⟩) U

theorem quality_same (hz : Disjoint Z (D.screen α ℓ s)) (U : Finset (Port p n m)) :
    D.quality α ℓ (U ∪ Z) s = D.quality α ℓ U s := by
  have he : D.Permit α ℓ (U ∪ Z) s ↔ D.Permit α ℓ U s := by
    constructor <;> intro h y hy t ht
    · have hr := h y hy t ht
      have := sep_triangle s y t
      rwa [D.record_same hz U (by omega : separation s y ≤ 16),
        D.record_same hz U (by omega : separation s t ≤ 16)] at hr
    have := sep_triangle s y t
    rw [D.record_same hz U (by omega : separation s y ≤ 16),
      D.record_same hz U (by omega : separation s t ≤ 16)]
    exact h y hy t ht
  simp [quality,he]

theorem coeff_same (hz : Disjoint Z (D.screen α ℓ s)) (U : Finset (Port p n m))
    (ht : separation s t ≤ 1) : D.coeff α ℓ s t (U ∪ Z) = D.coeff α ℓ s t U := by
  rw [coeff,coeff,D.record_same hz U (by simp : separation s s ≤ 16),
    D.record_same hz U (by omega : separation s t ≤ 16)]

theorem quality_rates (α : Stamp N M ≃ τ) (ℓ : Layout H) {C : ℝ} (hc : screenCost ℓ ≤ C) :
    Road.Rates (D.quality α ℓ) C := by
  intro s
  refine Probe.increasing_of_steps (fun _ _ h => Nat.cast_le.mpr (D.quality_mono h α ℓ s)) ?_
  intro f A _
  refine le_trans (Cert.hits f A (D.screen α ℓ s) _ (by norm_num : (0:ℝ) ≤ 1) ?_ ?_) ?_
  · intro Z
    change (D.quality α ℓ (Cert.merge A Z) s : ℝ) - _ ≤ _
    rw [Cert.merge_eq]
    exact (sub_le_self _ (Nat.cast_nonneg _)).trans (by exact_mod_cast D.quality_le α ℓ (A ∪ Z) s)
  · intro Z hz
    change (D.quality α ℓ (Cert.merge A Z) s : ℝ) - _ = _
    rw [Cert.merge_eq,D.quality_same hz A,sub_self]
  rw [mul_one]
  exact (D.screen_size α ℓ s).trans hc

end Signal
end Mott.Wind
