module

public import Mott.Stage

/-! # Collapsing disjoint launches onto a common trial -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

variable {ι τ γ : Type} {p : ℕ}


namespace Pairs
variable (D : Pairs ι E)

theorem inactive (c : Toss ι) (z : E)
    (hl : ∀ i, z = D.left i → c i = false) (hr : ∀ i, z = D.right i → c i = false) :
    D.flip c z = z := by
  by_cases h : ∃ i, z = D.left i
  · obtain ⟨i,hi⟩ := h
    rw [hi,D.flip_left,hl i hi]; rfl
  by_cases h' : ∃ i, z = D.right i
  · obtain ⟨i,hi⟩ := h'
    rw [hi,D.flip_right,hr i hi]; rfl
  exact D.flip_other c z (not_exists.mp h) (not_exists.mp h')

theorem local_map (D' : Pairs ι U) (g : E → U) (c c' : Toss ι) (z : E)
    (hl : ∀ i, g (D.left i) = D'.left i) (hr : ∀ i, g (D.right i) = D'.right i)
    (hc : ∀ i, z = D.left i ∨ z = D.right i → c' i = c i)
    (ha : ∀ i, c' i = true → ∀ a, (a = D.left i ∨ a = D.right i) → g z = g a → z = a) :
    g (D.flip c z) = D'.flip c' (g z) := by
  by_cases h : ∃ i, z = D.left i
  · obtain ⟨i,hi⟩ := h
    rw [hi,D.flip_left,hl,D'.flip_left,hc i (.inl hi)]
    split <;> simp [hl,hr]
  by_cases h' : ∃ i, z = D.right i
  · obtain ⟨i,hi⟩ := h'
    rw [hi,D.flip_right,hr,D'.flip_right,hc i (.inr hi)]
    split <;> simp [hl,hr]
  rw [D.flip_other c z (not_exists.mp h) (not_exists.mp h')]
  symm
  refine D'.inactive c' (g z) (fun i he => ?_) (fun i he => ?_)
  · exact Bool.eq_false_iff.mpr fun hi =>
      h ⟨i,ha i hi _ (.inl rfl) (he.trans (hl i).symm)⟩
  exact Bool.eq_false_iff.mpr fun hi =>
    h' ⟨i,ha i hi _ (.inr rfl) (he.trans (hr i).symm)⟩

end Pairs

def pulse (time : ι → Fin (n+1)) (c : Toss ι) (k : Fin (n+1)) : Toss ι :=
  fun i => if time i = k then c i else false

def prefixBits (time : ι → Fin (n+1)) (c : Toss ι) (k : ℕ) : Toss ι :=
  fun i => if (time i).val < k then c i else false

theorem prefix_succ (time : ι → Fin (n+1)) (c : Toss ι) (k : Fin (n+1)) :
    prefixBits time c (k.val+1) = xorBits (pulse time c k) (prefixBits time c k.val) := by
  funext i; unfold prefixBits xorBits pulse
  rcases lt_trichotomy (time i) k with h|h|h
  · have h₀ : (time i).val < k.val := h
    simp [h.ne,h₀,Nat.lt_succ_of_lt h₀]
  · simp [h]
  have h₀ : ¬(time i).val < k.val := not_lt.mpr h.le
  simp [h.ne',h₀,show ¬(time i).val < k.val+1 by omega]

namespace Stage
variable (D : Stage ι τ p) (time : ι → Fin (n+1)) (c : Toss ι)

theorem combine (t : τ) :
    cascade (fun k => D.stepAt (pulse time c k) t) = D.stepAt c t := by
  let π := fun k => D.stepAt (pulse time c k) t
  have he (k : Fin (n+1)) : lead π k.val = D.stepAt (prefixBits time c k.val) t := by
    induction k using Fin.induction with
    | zero =>
      rw [Fin.val_zero,lead_zero]
      ext a : 1
      have h := D.inactive (prefixBits time c 0) (t,a) (fun _ _ => by simp [prefixBits])
        (fun _ _ => by simp [prefixBits])
      exact congrArg Prod.snd h.symm
    | succ k ih =>
      rw [lead_succ,ih,show k.succ.val = k.castSucc.val+1 from rfl,prefix_succ]
      ext a : 1
      rw [D.step_xor]; rfl
  change cascade π = _
  have hf : prefixBits time c ((Fin.last n).val + 1) = c := by
    funext i
    exact ite_eq_left (time i).isLt
  rw [← lead_last,he]
  conv_rhs => rw [← hf,prefix_succ]
  ext a : 1
  rw [D.step_xor]; rfl

end Stage
end Mott
