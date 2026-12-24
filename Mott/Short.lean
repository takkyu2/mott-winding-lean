module

public import Mott.Exit

/-! # Short forward arcs and the preimages of the reservoir -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

variable {α γ : Type} {f : Perm α} {g : Perm γ} {i j : α} {t r : ℕ} {P : Finset α}


def Short (f : Perm α) (t : ℕ) (i j : α) := ∃ r : ℕ, r ≤ t ∧ (f^r) i = j

theorem Short.mono (h : Short f t i j) (ht : t ≤ n) : Short f n i j :=
  h.imp fun _ he => ⟨he.1.trans ht,he.2⟩

theorem Short.first (h : Short f t i j) :
    ∃ r : ℕ, r ≤ t ∧ (f^r) i = j ∧ ∀ a : ℕ, a < r → (f^a) i ≠ j := by
  unfold Short at h
  obtain ⟨le,he⟩ := Nat.find_spec h
  exact ⟨_,le,he,fun a ha hh => Nat.find_min h ha ⟨ha.le.trans le,hh⟩⟩

theorem Short.same (h : Short f t i j) : f.SameCycle i j := by
  obtain ⟨r,_,rfl⟩ := h
  exact ⟨r,by rw [zpow_natCast]⟩

theorem Short.map {u : α → γ} (h : Short f t i j)
    (he : ∀ a, (g^n) (u a) = u (f a)) : Short g (t*n) (u i) (u j) := by
  obtain ⟨r,hr,rfl⟩ := h
  refine ⟨r*n,Nat.mul_le_mul_right _ hr,?_⟩
  clear hr
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.succ_mul,Nat.add_comm,pow_add,Perm.mul_apply,ih,he,pow_succ',Perm.mul_apply]

def shadow (f : Perm α) (t : ℕ) (P : Finset α) : Finset α :=
  (range (t+1) ×ˢ P).image fun z => (f^z.1).symm z.2

theorem shadow_size (f : Perm α) (t : ℕ) (P : Finset α) :
    (shadow f t P).card ≤ (t+1)*P.card :=
  card_image_le.trans_eq (by rw [card_product,card_range])

theorem shadow_now (hi : i ∈ P) (f : Perm α) (t : ℕ) : i ∈ shadow f t P :=
  mem_image.mpr ⟨(0,i),mem_product.mpr
    ⟨mem_range.mpr (Nat.succ_pos _),hi⟩,by simp; rfl⟩

theorem shadow_later (hr : r ≤ t) (he : (f^r) i ∈ P) : i ∈ shadow f t P :=
  mem_image.mpr ⟨(r,(f^r) i),mem_product.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le hr),he⟩,symm_apply_apply _ _⟩

theorem Short.pin [Finite α] [DecidableEq α] (h : Short f t i j) (hn : i ≠ j)
    (he : i ∉ shadow f t P) :
    nextPin f (insert i (insert j P)) i = j := by
  obtain ⟨r,hr,ht,hf⟩ := h.first
  cases r with
  | zero => exact (hn ht).elim
  | succ r =>
    apply (hitsExit_iff (mem_insert_self i (insert j P)) f (fun a => a = j)).mp
    refine ⟨r,by rw [ht]; simp,ht,?_⟩
    intro a ha hh
    rcases mem_insert.mp hh with h|h
    · apply hf (r-a) (by omega)
      calc
        (f^(r-a)) i = (f^(r-a)) ((f^(a+1)) i) := congrArg _ h.symm
        _ = j := by rw [← Perm.mul_apply,← pow_add,show r-a+(a+1)=r+1 by omega,ht]
    rcases mem_insert.mp h with h|h
    · exact hf _ (by omega) h
    exact he (shadow_later (by omega) h)

end Mott
