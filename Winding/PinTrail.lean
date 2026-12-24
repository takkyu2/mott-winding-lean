module

public import Winding.LevelLong

/-! # Charge up to the next pin and the sum over marked arcs -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Pinned
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] {f g : Perm α} {x y z : α} {P B : Finset α} (q : α → ℝ)

def covered (f : Perm α) (P : Finset α) := ∀ x, Live f P x

def reached (f : Perm α) (P : Finset α) (x : α) := ∃ n : ℕ, (f ^ n) x ∈ P

def steps (f : Perm α) (P : Finset α) (x : α) :=
  if h : reached f P x then Nat.find h else 0

def rest (f : Perm α) (P : Finset α) (x : α) :=
  ∑ k ∈ range (steps f P x), q ((f ^ k) x)

def trail (f : Perm α) (P : Finset α) (x : α) := q x + rest q f P (f x)

theorem covered.reaches (h : covered f P) (z : α) : reached f P z := by
  obtain ⟨p,hp,h⟩ := h z
  obtain ⟨n,hn⟩ := h.symm.exists_nat_pow_eq
  exact ⟨n,hn.symm ▸ hp⟩

omit [Fintype α] in
theorem rest_pin (hx : x ∈ P) (f : Perm α) : rest q f P x = 0 := by
  have hz : (f ^ (0:ℕ)) x ∈ P := by simpa using hx
  have hr : reached f P x := ⟨0,hz⟩
  have hn : Nat.find hr = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' hr hz)
  simp [rest,steps,hr,hn]

theorem steps_pass (h : covered f P) (hx : x ∉ P) :
    steps f P x = steps f P (f x) + 1 := by
  have h₁ := h.reaches x
  have h₂ := h.reaches (f x)
  rw [steps,steps,dite_eq_left h₁,dite_eq_left h₂]
  refine le_antisymm (Nat.find_min' h₁ ?_) ?_
  · rw [pow_succ,Perm.mul_apply]
    exact Nat.find_spec h₂
  have he := Nat.find_spec h₁
  cases hn : Nat.find h₁ with
  | zero => rw [hn] at he; exact (hx (by simpa using he)).elim
  | succ n =>
    rw [hn,pow_succ,Perm.mul_apply] at he
    exact Nat.succ_le_succ (Nat.find_min' h₂ he)

theorem rest_off (h : covered f P) (hx : x ∉ P) :
    rest q f P x = trail q f P x := by
  unfold trail rest
  rw [steps_pass h hx,sum_range_succ']
  simp [pow_succ,add_comm]

theorem trail_square (h : covered f P) :
    ∑ z ∈ P, trail q f P z ^ 2 = ∑ z, (q z ^ 2 + 2*q z * rest q f P (f z)) := by
  have hi (z : α) : (if z ∈ P then trail q f P z ^ 2 else 0) =
      trail q f P z ^ 2 - rest q f P z ^ 2 := by
    by_cases hz : z ∈ P
    · simp [hz,rest_pin q hz]
    rw [ite_eq_right hz,rest_off q h hz,sub_self]
  have he (z : α) :
      trail q f P z ^ 2 = q z ^ 2 + 2*q z * rest q f P (f z) + rest q f P (f z) ^ 2 := by
    rw [trail]
    ring
  have hs : P = univ.filter (· ∈ P) := by ext; simp
  conv_lhs => arg 1; rw [hs]
  rw [sum_filter]
  simp_rw [hi,he]
  rw [sum_sub_distrib,sum_add_distrib,Equiv.sum_comp f (fun z => rest q f P z ^ 2),
    add_sub_cancel_right]

end Mott.Wind.Pinned
