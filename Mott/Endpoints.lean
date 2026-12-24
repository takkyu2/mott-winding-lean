module

public import Mott.Carry

/-! # Both choices at a two-hop contact act on the real labelled particles -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

set_option synthInstance.maxSize 512
variable {τ : Type} {p d K : ℕ} [NeZero K]

namespace Book
variable (B : Book τ L K n m p d) {x y : Site L} {t u : Stamp n m}
  {l : Fin (m+1)} {π : Reel p n m}

variable [NeZero p] {i j : B.Mark} {s : Port p n m}


def exitAt (π : Reel p n m) (i : B.Mark) (s : Port p n m) :=
  B.chart.dest (carry π s (B.path i).b)

omit [NeZero p] in
theorem last_inside (i : B.Mark) : (B.path i).inside (B.path i).b :=
  ⟨B.later i,le_rfl⟩

theorem exit_rule (hπ : B.chart.Follows π) (hi : B.Input i s) :
    B.rank (carry π s (B.path i).b) < 2 ∧
    B.exitAt π i s =
      if B.rank (carry π s (B.path i).b) = (B.path i).k then (B.path i).x else (B.path i).y := by
  have ht := B.between hπ hi (B.last_inside i)
  have hv := B.covers_of_serial i (B.valid i).order le_rfl (Or.inr rfl)
  obtain ⟨h₁,h₂⟩ := B.column ht hv
  have he := (B.valid i).diff
  simp only [carry_time,Trip.count,B.last_inside,ite_true,he,ite_false] at h₁
  refine ⟨h₁,?_⟩
  simp only [exitAt,h₂,Trip.sendTo,carry_time,he.symm,false_and,and_false,ite_false,true_and]

theorem exchange_dichotomy (hπ : B.chart.Follows π) (i : B.Mark) :
    (B.exitAt π i (B.left i) = (B.path i).x ∧ B.exitAt π i (B.right i) = (B.path i).y) ∨
    (B.exitAt π i (B.left i) = (B.path i).y ∧ B.exitAt π i (B.right i) = (B.path i).x) := by
  have hu : B.Input i (B.left i) := .inl rfl
  have hv : B.Input i (B.right i) := .inr rfl
  have hn : B.rank (carry π (B.left i) (B.path i).b) ≠ B.rank (carry π (B.right i) (B.path i).b) := by
    intro he
    have heq := B.rank_unique (v := carry π (B.right i) (B.path i).b) (s := carry π (B.left i) (B.path i).b) rfl ((B.between hπ hu (B.last_inside i)).trans
      (B.between hπ hv (B.last_inside i)).symm) he
    exact B.input_ne i (carry_inj rfl heq)
  obtain ⟨hl,h₁⟩ := B.exit_rule hπ hu
  obtain ⟨hr,h₂⟩ := B.exit_rule hπ hv
  have hk := (B.valid i).slot.trans_le (Trip.count_le _ _ _)
  rw [h₁,h₂]
  split <;> split <;> first | omega | simp

theorem flip_input (c : Toss B.Mark) (hi : B.Input i s) :
    B.Input i (B.contacts.flip c s) := by
  rcases hi with rfl|rfl
  · change B.Input i (B.contacts.flip c (B.contacts.left i))
    rw [Pairs.flip_left]; split
    · exact .inr rfl
    exact .inl rfl
  change B.Input i (B.contacts.flip c (B.contacts.right i))
  rw [Pairs.flip_right]; split
  · exact .inl rfl
  exact .inr rfl

theorem carry_flip (hπ : B.chart.Follows π) (c : Toss B.Mark) (hi : B.Input i s)
    (ht : (B.path i).inside t) :
    carry (B.contacts.replace c π) s t = carry π (B.contacts.flip c s) t := by
  have h₀ := serial_bound (B.later i)
  have ha := (B.input_iff.mp hi).1
  have hf := (B.input_iff.mp (B.flip_input c hi)).1
  refine interval_induction (t := tick n m (B.path i).a) (u := t)
    (A := fun v => carry (B.contacts.replace c π) s v = carry π (B.contacts.flip c s) v)
    (by rw [serial_tick h₀]; exact ht.1) ?_ ?_
  · have hl (σ : Reel p n m) (q : Port p n m) (h : q.1 = (B.path i).a) :
        carry σ q (B.path i).a = q := by rw [← h,carry_start]
    rw [carry_step _ _ h₀,carry_step _ _ h₀,hl _ s ha,hl _ _ hf,
      Contacts.change_dial,Perm.mul_apply,Pairs.swapSet_apply]
  intro v h₁ h₂ ih
  rw [serial_tick h₀] at h₁
  have hv : (B.path i).inside v := ⟨h₁,(lt_of_lt_of_le h₂ ht.2).le⟩
  have hn := B.unique_inside hv (carry_time _ _ _) (B.between hπ (B.flip_input c hi) hv)
  rw [carry_step _ _ (serial_bound h₂),carry_step _ _ (serial_bound h₂),ih,
    Contacts.change_dial,Perm.mul_apply,Pairs.swapSet_apply,
    Pairs.flip_other _ _ _ (fun j e => hn j (.inl e)) (fun j e => hn j (.inr e))]

theorem exit_flip (hπ : B.chart.Follows π) (c : Toss B.Mark) (hi : B.Input i s) :
    B.exitAt (B.contacts.replace c π) i s = B.exitAt π i (B.contacts.flip c s) := by
  rw [exitAt,exitAt,B.carry_flip hπ c hi (B.last_inside i)]

end Book
end Mott
