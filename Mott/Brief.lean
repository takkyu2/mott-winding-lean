module

-- Adapted from mott-cycles-3d-lean: count preimages at row boundaries only.

public import Mott.Remote
public import Mott.Short
public import Mott.Lap

/-! # Removing the starts whose short arc runs through a fixed reservoir -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

open BoxGrid Chime
open scoped Fin.NatCast
variable {ι : Type} [DecidableEq ι] {p N M H B R W a d b K S : ℕ}
  {x y X Z : Point} {z v : Port p N M} {i : Fin (M+1)}
  {T E₀ P : Finset (Port p N M)} {c : Toss ι} {Y : Survey (Port p N M)}

namespace Atlas
variable {F : Atlas ι p N M H} {A : Point → Prop}

variable {ℓ : Layout H} {G : ℕ → Point → Prop} {U : Finset Point}

variable {C : ℕ}

variable {ε q δ : ℝ}

variable {V : Finset Point}

variable {z₀ : Port p N M}

variable {θ : ℝ}

variable [Fintype ι]


def urgent (F : Atlas ι p N M H) (ℓ : Layout H) (A : Point → Prop) (t : ℕ)
    (z : Port p N M) (c : Toss ι) :=
  z ∈ shadow (F.machine.run c) t (F.largePins ℓ A)

theorem Season.brief (h : F.Season ℓ (ℓ.useful A) C S ε) (hc : Costs ℓ M C S ε)
    (hb : Bands ℓ k m) (hL : ℓ.zoned L) (hf : F.Fence (ℓ.useful A) (inner L))
    (hz : z.1.2 = 0) (hv : v.1.2 = 0)
    (hx : ℓ.clear k m A (F.loc z)) (hy : ¬Near (radius ℓ k m) (F.loc z) (F.loc v))
    (hm : 0 < m) (hδ : 0 ≤ δ) (hq : ℓ.cost*2 ≤ m*δ^2) (t : ℕ) :
    (fair ι).law.event (fun c => Short (F.machine.run c) t z v ∧ ¬F.urgent ℓ A t z c) ≤
      δ + ℓ.noise k m (ε^15) := by
  have hne : z ≠ v := by rintro rfl; exact hy (Near.refl _ _)
  by_cases he : z ∈ F.largePins ℓ A
  · rw [event_none (fun c h => h.2 (shadow_now he _ _))]
    exact add_nonneg hδ (ℓ.noise_nonneg _ _ (pow_nonneg hc.positive.le _))
  let R := insert z (insert v (F.largePins ℓ A))
  have hn : F.largePins ℓ A ⊆ R := fun _ h => mem_insert_of_mem (mem_insert_of_mem h)
  have ho : OnCuts R := by
    intro u hu
    rcases mem_insert.mp hu with rfl|hu
    · exact hz
    rcases mem_insert.mp hu with rfl|hu
    · exact hv
    exact cutoff _ hu
  refine (Weighted.event_mono _ ?_).trans (h.remote hc hb hL hf hn ho
    (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_self _ _)) he hx hy hm hδ hq)
  exact fun _ _ hs => hs.1.pin hne hs.2

theorem Season.quick (h : F.Season ℓ (ℓ.useful A) C S ε) (hc : Costs ℓ M C S ε)
    (hb : Bands ℓ k m) (hL : ℓ.zoned L) (hf : F.Fence (ℓ.useful A) (inner L))
    {τ : Toss ι → Wiring p}
    (hl : ∀ c a, (F.machine.run c ^ ((M+1)*(N+1))) (sectionAt (0,0) a) =
      sectionAt (0,0) (τ c a))
    (hm : 0 < m) (hδ : 0 ≤ δ) (hq : ℓ.cost*2 ≤ m*δ^2)
    (t : ℕ) (i j : Fin p)
    (hx : ℓ.clear k m A (F.home i))
    (hy : ¬Near (radius ℓ k m) (F.home i) (F.home j)) :
    (fair ι).law.event (fun c => Short (τ c) t i j) ≤
      δ + ℓ.noise k m (ε^15) +
      (fair ι).law.event (F.urgent ℓ A (t*((M+1)*(N+1))) (sectionAt (0,0) i)) := by
  have hh := h.brief hc hb hL hf (z := sectionAt (0,0) i) (v := sectionAt (0,0) j)
    rfl rfl hx hy hm hδ hq (t*((M+1)*(N+1)))
  refine (Weighted.event_mono _ ?_).trans (((fair ι).law.event_or _ _).trans
    (add_le_add_left hh _))
  intro c _ he
  exact or_iff_not_imp_right.mpr fun hn => ⟨he.map (hl c),hn⟩

theorem shadow_contact {α : Type} {f : Perm α} {v : α} {P : Finset α} {t : ℕ}
    (h : v ∈ shadow f t P) : ∃ j : ℕ, j ≤ t ∧ (f^j) v ∈ P := by
  obtain ⟨⟨j,w⟩,hh,hw⟩ := mem_image.mp h
  obtain ⟨hj,hw'⟩ := mem_product.mp hh
  refine ⟨j,Nat.le_of_lt_succ (mem_range.mp hj),?_⟩
  rw [← hw]
  exact (apply_symm_apply (f^j) w).symm ▸ hw'

omit [Fintype ι] in
theorem landing_step (F : Atlas ι p N M H) (c : Toss ι) {v : Port p N M}
    (hv : v.1.2 = 0) (m : ℕ) :
    ((F.machine.run c ^ m) v).1.2 = (m:Fin (N+1)) := by
  induction m with
  | zero => simpa only [pow_zero,Perm.one_apply,Nat.cast_zero] using hv
  | succ m ih =>
    rw [pow_succ',Perm.mul_apply,F.clock.phase]
    change finRotate (N+1) ((F.machine.run c ^ m) v).1.2 = _
    rw [finRotate_apply,ih,Nat.cast_succ]

omit [Fintype ι] in
theorem on_rows (F : Atlas ι p N M H) (ℓ : Layout H) (A : Point → Prop)
    (t : ℕ) (c : Toss ι) {v : Port p N M} (hv : v.1.2 = 0)
    (hs : F.urgent ℓ A (t*((M+1)*(N+1))) v c) :
    v ∈ shadow (F.machine.run c ^ (N+1)) (t*(M+1)) (F.largePins ℓ A) := by
  obtain ⟨j,hj',hw⟩ := shadow_contact hs
  have h₁ := F.landing_step c hv j
  rw [show ((F.machine.run c ^ j) v).1.2 = 0 from cutoff _ hw] at h₁
  have hd : (N+1) ∣ j := by
    have hx := congrArg Fin.val h₁.symm
    rw [Fin.val_zero,Fin.val_natCast] at hx
    exact Nat.dvd_of_mod_eq_zero hx
  obtain ⟨k,rfl⟩ := hd
  have hk : k ≤ t*(M+1) := by
    rw [← Nat.mul_assoc] at hj'
    exact Nat.le_of_mul_le_mul_left (hj'.trans_eq (Nat.mul_comm _ _)) (by omega)
  rw [pow_mul] at hw
  exact shadow_later hk hw

def rush (ℓ : Layout H) (_N M t : ℕ) :=
  (t*(M+1)+1)*((M+1)*H^3*(ℓ.b^ℓ.n)^3)

omit [Fintype ι] in
theorem rush_le (F : Atlas ι p N M H) (ℓ : Layout H) (A : Point → Prop)
    (t : ℕ) (c : Toss ι) :
    (shadow (F.machine.run c ^ (N+1)) (t*(M+1)) (F.largePins ℓ A)).card ≤
      rush ℓ N M t :=
  (shadow_size _ _ _).trans (Nat.mul_le_mul_left _ (F.large_size _ _))

end Atlas
end Mott
