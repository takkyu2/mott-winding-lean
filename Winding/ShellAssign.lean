module

public import Winding.ShellSlots

/-! # Assigning every gate a scale and keeping the root out of large tests -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Shell
set_option synthInstance.maxSize 512

open BoxGrid Atlas Plots
set_option exponentiation.threshold 4096
variable {H L g u z b k n r m a l d S R j t : ℕ} {ℓ : Layout H} {X Y Z x y p : Point}
  {U V W D I : Finset Point} {A E G : Point → Prop}
variable {F : ℕ → Point → Prop} {f e : Point → ℝ} {σ v w C : ℝ}
  {β : Type} {J : Finset β} {a₀ : β → Point}
open Mobile Probe Level Detect
variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  (P : Switches ι α) (q : α → ℝ) {a₁ : α} {c : Toss ι} {j₀ : ι}
  {T U₀ V₀ : Finset α} {w₀ : α → ℝ} {loc : α → Point}

def high (ℓ : Layout H) (A E : Point → Prop) (k : ℕ) (p : Point) :=
  lastMark ℓ.b 32 1 ℓ.blocks A ℓ.n k p ∨ lastMark ℓ.b 32 1 ℓ.blocks E ℓ.n k p

def assigned (ℓ : Layout H) (A E : Point → Prop) (m k : ℕ) (p : Point) :=
  m ≤ k ∧ k < ℓ.n ∧ beyond ℓ.b 32 1 ℓ.blocks A ℓ.n k p ∧
    beyond ℓ.b 32 1 ℓ.blocks E ℓ.n k p ∧ (m = k ∨ high ℓ A E k p)

theorem has_scale (ha : calm ℓ A) (he : calm ℓ E) (hm : m < ℓ.n) (p : Point) :
    ∃ k ∈ Ico m ℓ.n, assigned ℓ A E m k p := by
  let S := (Ico m ℓ.n).filter (fun i => m = i ∨ marked ℓ.b 32 1 ℓ.blocks A i p ∨
    marked ℓ.b 32 1 ℓ.blocks E i p)
  have hs : S.Nonempty := ⟨m,mem_filter.mpr ⟨mem_Ico.mpr ⟨le_rfl,hm⟩,.inl rfl⟩⟩
  let i := S.max' hs
  obtain ⟨hi,hw⟩ := mem_filter.mp (S.max'_mem hs)
  obtain ⟨hi₁,hi₂⟩ := mem_Ico.mp hi
  have h₀ (B : Point → Prop) (hB : calm ℓ B) (h : B = A ∨ B = E) :
      beyond ℓ.b 32 1 ℓ.blocks B ℓ.n i p := by
    intro j hj hj' hx
    rcases eq_or_lt_of_le hj' with rfl|hl
    · exact witness_clear hB _ hx
    refine hj.not_ge (le_max' S _ (mem_filter.mpr ⟨mem_Ico.mpr
      ⟨hi₁.trans hj.le,hl⟩,.inr ?_⟩))
    rcases h with rfl|rfl
    · exact .inl hx
    exact .inr hx
  have h₁ := h₀ A ha (.inl rfl)
  have h₂ := h₀ E he (.inr rfl)
  refine ⟨i,hi,hi₁,hi₂,h₁,h₂,?_⟩
  rcases hw with hx|hx|hx
  · exact .inl hx
  · exact .inr (.inl ⟨hx,h₁⟩)
  exact .inr (.inr ⟨hx,h₂⟩)

def central (ℓ : Layout H) (p : Point) :=
  ball (window ℓ.b 32 ℓ.n) p ⊆ ℓ.blocks

theorem room_of_scale (h : Climb ℓ g u z L) (ha : calm ℓ A) (he : calm ℓ E)
    (hm : 8192 ≤ m) (hp : central ℓ p) (hk : assigned ℓ A E m k p) :
    RoomAt ℓ A E p k := by
  have hh : window ℓ.b 32 k ≤ window ℓ.b 32 ℓ.n :=
    Nat.pow_le_pow_right ℓ.base_pos (Nat.mul_le_mul_left _ hk.2.1.le)
  exact ⟨large_base h,hm.trans hk.1,hk.2.1,fun _ hx => hp (mem_ball.mpr
    ((mem_ball.mp hx).mono hh)),ha,he,hk.2.2.1,hk.2.2.2.1⟩

def away (ℓ : Layout H) (A E : Point → Prop) (m : ℕ) (x : Point) :=
  beyond ℓ.b 500 1 ℓ.blocks A ℓ.n m x ∧ beyond ℓ.b 500 1 ℓ.blocks E ℓ.n m x

theorem distant_root (h : Climb ℓ g u z L) (hm : 8192 ≤ m) (hp : away ℓ A E m x)
    (hk : assigned ℓ A E m k p) (hn : m ≠ k) : ¬Near (ℓ.b^(460*k)) p x := by
  have hl := lt_of_le_of_ne hk.1 hn
  intro he
  have ht : ℓ.b^(460*k) + radius ℓ.b 32 k ≤ radius ℓ.b 500 k := by
    have hh := Nat.pow_le_pow_right ℓ.base_pos (show 32*k ≤ 460*k by omega)
    exact le_trans (b := 4*ℓ.b^(460*k)) (by unfold radius; omega)
      (boost (by have := h.radix.wide; omega) (by omega))
  rcases hk.2.2.2.2.resolve_left hn with ha|ha
  · exact hp.1 k hl hk.2.1.le (nearTree.move ha.1 he.symm ht)
  exact hp.2 k hl hk.2.1.le (nearTree.move ha.1 he.symm ht)

theorem high_count (h : Climb ℓ g u z L) (ha : calm ℓ A) (he : calm ℓ E)
    (hk : 8192 ≤ k) (hn : k ≤ ℓ.n) (hi : I ⊆ ball (window ℓ.b 32 k) p)
    (hl : ∀ x ∈ I, high ℓ A E k x) :
    I.card ≤ 2*ℓ.b^(100*k) := by
  let Z := lastMark ℓ.b 32 1 ℓ.blocks A ℓ.n k
  have hh := local_count (large_base h) (a := 32) (by decide) (by decide) hk hn
    (witness_clear ha) ((filter_subset Z I).trans hi) (fun _ hx => (mem_filter.mp hx).2)
  have ht := local_count (large_base h) (a := 32) (by decide) (by decide) hk hn
    (witness_clear he) ((filter_subset (fun x => ¬Z x) I).trans hi)
    (fun x hx => (hl _ (mem_filter.mp hx).1).resolve_left (mem_filter.mp hx).2)
  rw [← card_filter_add_card_filter_not (s := I) Z,two_mul]
  exact Nat.add_le_add hh ht

end Mott.Wind.Shell
