module

public import Winding.ProbeContact

/-! # Two flips and the orthogonality of functions constant on their cycles -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind.Probe
set_option synthInstance.maxSize 512

variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  {f g : Perm α} {e x : α} {A B T : Finset α} {U : Finset (Finset α)}


variable (D : Switches ι α) {a : Toss ι} {i j : ι}
  {k : Perm α} {y u v : α}

def turn (i : ι) (a : Toss ι) : Toss ι := Function.update a i (!a i)

omit [Fintype ι] in
@[simp] theorem turn_twice (i : ι) (a : Toss ι) : turn i (turn i a) = a := by
  simp [turn]

omit [Fintype ι] in
theorem turn_comm (i j : ι) (a : Toss ι) : turn i (turn j a) = turn j (turn i a) := by
  by_cases hi : i = j
  · rw [hi]
  funext x
  by_cases hx : x = i
  · simp [turn,hx,hi]
  by_cases hy : x = j
  · simp [turn,hy,Ne.symm hi]
  simp [turn,hx,hy]

theorem turn_avg (i : ι) (F : Toss ι → ℝ) :
    (fair ι).law.eval (fun a => F (turn i a)) = (fair ι).law.eval F := by
  let e : Perm (Toss ι) := ⟨turn i,turn i,turn_twice i,turn_twice i⟩
  exact Equiv.sum_comp e (fun x => (fair ι).law.w x * F x)

theorem turns_avg (i j : ι) (F : Toss ι → ℝ) :
    (fair ι).law.eval (fun a => F (turn i (turn j a))) = (fair ι).law.eval F :=
  (turn_avg j (fun a => F (turn i a))).trans (turn_avg i F)

omit [Fintype ι] [Fintype α] in
theorem turn_at (i : ι) (a : Toss ι) :
    FlipAt (D.run a) (D.run (turn i a)) (D.left i) (D.right i) := by
  apply D.toggle
  · intro j hj
    rw [mem_singleton] at hj
    exact (Function.update_of_ne hj _ _).symm
  simp [turn]

def difference (p : α → ℝ) (i : ι) := p (D.left i) - p (D.right i)

theorem flip_sum (p q : α → ℝ) (hf : FlipAt f g x y)
    (hp : ∀ z, p (g z) = p z) :
    (∑ z, (p (f z) - p z) * q z) = -(p x - p y) * (q x - q y) := by
  have h (z : α) : p (f z) - p z =
      (if x = z then p y - p x else 0) + (if y = z then p x - p y else 0) := by
    by_cases hx : x = z
    · subst z
      rw [← hf.second,hp]
      split_ifs <;> simp_all
    by_cases hy : y = z
    · rw [← hy,← hf.first,hp]
      simp [show x ≠ y by rw [hy]; exact hx]
    rw [← hf.other z (Ne.symm hx) (Ne.symm hy),hp,ite_eq_right hx,ite_eq_right hy]
    ring
  simp only [h,add_mul,ite_mul,zero_mul,sum_add_distrib,sum_ite_eq,mem_univ,ite_true]
  ring

omit [Fintype ι] in
/-- Conservation of the mixed scalar product under the original permutation.
The identity uses no cyclic ordering of the four inputs. -/
theorem complementary_differences (hb : D.Built) (hij : i ≠ j) (p q : α → ℝ)
    (hp : ∀ z, p (D.run (turn i a) z) = p z)
    (hq : ∀ z, q (D.run (turn j a) z) = q z) :
    difference D p i * difference D q i + difference D p j * difference D q j = 0 := by
  have hu := flip_sum p q (turn_at D i a) hp
  have hv := flip_sum q p (turn_at D j a) hq
  have h (z : α) :
      (p (D.run a z) - p z) * q z + (q (D.run a z) - q z) * p z =
      p (D.run a z) * q (D.run a z) - p z * q z := by
    by_cases hn : p (D.run a z) = p z
    · rw [hn]; ring
    have hs : q (D.run a z) = q z := by
      have hi : z = D.left i ∨ z = D.right i := by
        by_contra! hh
        exact hn (by rw [← (turn_at D i a).other z hh.1 hh.2,hp])
      have hl : z ≠ D.left j := hi.elim (fun h => h.symm ▸ (hb.first.ne hij))
        (fun h => h.symm ▸ (hb.separate j i).symm)
      have hr : z ≠ D.right j := hi.elim (fun h => h.symm ▸ hb.separate i j)
        (fun h => h.symm ▸ hb.second.ne hij)
      rw [← (turn_at D j a).other z hl hr,hq]
    rw [hs]; ring
  have he := sum_congr (s₁ := univ) rfl (fun z _ => h z)
  rw [sum_add_distrib,hu,hv,sum_sub_distrib,
    Equiv.sum_comp (D.run a) (fun z => p z * q z),sub_self] at he
  unfold difference
  linarith only [he]

end Mott.Wind.Probe
