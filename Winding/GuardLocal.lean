module

public import Winding.BeltPower
public import Winding.CertHits
public import Winding.DetectSingle

/-! # Local monotonicity on all leaves of a small box -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Guard
set_option synthInstance.maxSize 512

open BoxGrid Atlas Plots Shell Probe
variable {H L b k m : ℕ} {ℓ : Layout H} {X Y x y : Point} {A E : Point → Prop}
  {U : Finset Point} {C : ℝ} {anchor : Prop}
variable {α : Type} [Fintype α] {K : Point → Finset α} {F : Finset α → Point → Prop}
  {T V : Finset α}

theorem ready_uses (hb : 0 < b) (h : ∀ y ∈ tiles (b^k) X, A y → E y) :
    ready b A k X → ready b E k X := by
  induction k generalizing X with
  | zero =>
    rw [ready,ready]
    exact h X ((mem_tiles (by simp : 0 < b^0)).mpr (by simp))
  | succ k ih =>
    intro ha
    by_contra hn
    obtain ⟨u,v,h₁,h₂,h₃⟩ := unready.mp hn
    have ht (w : Site b) (y) (hy : y ∈ tiles (b^k) (child b X w)) : A y → E y :=
      h y (by rw [pow_succ]; exact tiles_subset (pow_pos hb k) hb (child_tiles X w) hy)
    exact unready.mpr ⟨u,v,h₁,mt (ih (ht u)) h₂,mt (ih (ht v)) h₃⟩ ha

def localTest (K : Point → Finset α) (F : Finset α → Point → Prop) :=
  ∀ T V : Finset α, ∀ X, F T X → T ∩ K X ⊆ V → F V X

def visible (S : Finset α) (f : Finset α → Prop) :=
  ∀ T V : Finset α, f T → T ∩ S ⊆ V → f V

theorem cost_flag {S : Finset α} {f : Finset α → Prop}
    (he : visible S f) (hc : (S.card:ℝ) ≤ C) :
    Increasing (fun T => flag (f T)) C := by
  have hh {T V : Finset α} (h : T ⊆ V) := flag_mono (fun ht => he T V ht (inter_subset_left.trans h))
  refine increasing_of_steps (fun _ _ h => hh h) ?_
  intro g T _
  refine le_trans (Cert.hits g T S _ zero_le_one ?_ ?_) (by simpa using hc)
  · intro V
    exact (sub_le_self _ (flag_nonneg _)).trans (flag_unit _).2
  intro V hV
  have hs : (T ∪ V) ∩ S ⊆ T := by
    intro x hx
    exact (mem_union.mp (mem_inter.mp hx).1).resolve_right
      (fun hy => disjoint_left.mp hV hy (mem_inter.mp hx).2)
  exact sub_eq_zero.mpr (le_antisymm (flag_mono (fun h => he _ _ h hs)) (hh subset_union_left))

omit [Fintype α] in
theorem local_intro (h : ∀ T V X, F T X → (∀ i ∈ T, i ∈ K X → i ∈ V) → F V X) :
    localTest K F :=
  fun T V X hh hs => h T V X hh fun _ hi he => hs (mem_inter.mpr ⟨hi,he⟩)

theorem cost_low (hF : localTest K F) (hk : ∀ X, ((K X).card:ℝ) ≤ C)
    (hC : 0 ≤ C) (h : k ≤ m) (X : Point) :
    Increasing (fun T => flag (X ∈ ℓ.blocks ∧ ready ℓ.b (F T) k (parent (ℓ.b^k) X)))
      (((ℓ.b:ℝ)^m)^3*C) := by
  let I := tiles (ℓ.b^k) (parent (ℓ.b^k) X)
  refine cost_flag (S := I.biUnion K) ?_ ((Cert.union_size I K hk).trans ?_)
  · intro T V ht hs
    refine ⟨ht.1,ready_uses ℓ.base_pos ?_ ht.2⟩
    intro y hy hh
    refine hF T V y hh ?_
    intro i hi
    exact hs (mem_inter.mpr ⟨(mem_inter.mp hi).1,mem_biUnion.mpr ⟨y,hy,(mem_inter.mp hi).2⟩⟩)
  unfold I
  rw [tiles_card]
  refine mul_le_mul_of_nonneg_right ?_ hC
  exact_mod_cast Nat.pow_le_pow_left (Nat.pow_le_pow_right ℓ.base_pos h) 3

end Mott.Wind.Guard
