module

public import Winding.ShellGate

/-! # A unit bound for the cost of a tour edge and zero on an idle edge -/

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

def ticket (x : α) := flag (∃ j, x = P.left j ∨ x = P.right j)

omit [Fintype α] [Fintype ι] in
theorem ticket_pos (x : α) : 0 ≤ ticket P x := flag_nonneg _

omit [Fintype α] in
theorem cut_sq (x y : α) (A : Finset α) :
    cutTest x y A = (flag (x ∈ A) - flag (y ∈ A))^2 := by
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> norm_num [cutTest,flag,hx,hy]

theorem resistance_step (hb : P.Built) (hc : loop (P.run c) a₁ = T)
    {x : α} (hx : x ∈ T) : Probe.resistance P T a₁ x (P.run c x) ≤ ticket P x := by
  rw [Probe.resistance,div_le_iff₀ (chance_pos P hc)]
  by_cases hh : ∃ j, x = P.left j ∨ x = P.right j
  · rw [ticket,flag_one hh,one_mul]
    obtain ⟨j,hj⟩ := hh
    let u := fun i => if j = i then (1:ℝ) else 0
    have hi := Probe.isometry P hb hc u
    have he : ∑ i ∈ gates P T, u i ^ 2 ≤ 1 := by
      simp only [u,ite_pow,one_pow,zero_pow (by decide : 2 ≠ 0),sum_ite_eq]
      split <;> simp
    refine le_trans (twins_mono P (G := fun A => flow P T u A ^ 2) ?_)
      (hi.trans_le (mul_le_of_le_one_right (Weighted.event_nonneg _ _) he))
    intro a ha
    let V := off P T a₁ a
    have h₁ (x : α) : P.run a x ∈ V ↔ x ∈ V := loop_closed ha.2 x
    have hf (y : α) (hy : P.run c x = P.run a y) :
        (P.run c x ∈ V ↔ y ∈ V) ∧ y ∈ T := by
      have hf : P.run c x ∈ T := (loop_closed (hc ▸ listed _ _) _).mpr hx
      have ht : P.run a y ∈ T := hy ▸ hf
      exact ⟨by rw [hy,h₁],(ha.closed y).mp ht⟩
    have hv : flow P T u V = if j ∈ gates P T then
        flag (P.left j ∈ V) - flag (P.right j ∈ V) else 0 := by
      simp [flow,u,mul_ite,signAt]
    rw [cut_sq,hv]
    rcases inputs P hb j c a with h|h
    · have h₀ : P.run c x ∈ V ↔ x ∈ V := (hf x (hj.elim
        (fun h' => by rw [h',h.1]) (fun h' => by rw [h',h.2]))).1
      rw [h₀,sub_self,zero_pow (by decide : 2 ≠ 0)]
      exact sq_nonneg _
    rcases hj with rfl|rfl
    · obtain ⟨h₂,h₃⟩ := hf _ h.1
      rw [h₂,ite_eq_left ((mem_gates P).mpr ⟨hx,h₃⟩)]
    obtain ⟨h₂,h₃⟩ := hf _ h.2
    rw [h₂,ite_eq_left ((mem_gates P).mpr ⟨h₃,hx⟩),← neg_sq,neg_sub]
  rw [ticket,flag_zero hh,zero_mul]
  unfold twins
  apply Weighted.eval_upper _ (fair ι).total
  intro a _
  split
  next ha =>
    have he := hb.other x (fun i h => hh ⟨i,.inl h⟩) (fun i h => hh ⟨i,.inr h⟩) c a
    rw [cut_sq,he,show P.run a x ∈ off P T a₁ a ↔ x ∈ off P T a₁ a from loop_closed ha.2 x,sub_self]
    simp
  exact le_rfl

end Mott.Wind.Shell
