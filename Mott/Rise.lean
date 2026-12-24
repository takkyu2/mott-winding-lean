module

public import Mott.FluxEnergy

/-! # A maximum principle for a conditioned circuit -/

@[expose] public section
noncomputable section
open Classical Equiv Finset
namespace Mott

variable {ι : Type} [DecidableEq ι]

variable {α : Type} [Finite α] {x y : Toss ι} {P E T : Finset α}


namespace Switches
variable {Γ : Type} {D : Switches ι α} {H : Toss ι → Γ} {F : Finset ι}
  {i : ι} {a b : α}


def Leads (D : Switches ι α) (a b : α) := ∃ y, D.run y a = b

omit [Finite α] in
theorem Gate.leads (h : D.Gate i a b) :
    (D.Leads (D.left i) a ∧ D.Leads (D.right i) a) ∧
    (D.Leads (D.left i) b ∧ D.Leads (D.right i) b) := by
  exact ⟨⟨⟨fun _ => false,by simp [h.left]⟩,⟨fun _ => true,by simp [h.right]⟩⟩,
    ⟨⟨fun _ => true,by simp [h.left]⟩,⟨fun _ => false,by simp [h.right]⟩⟩⟩

variable [Fintype ι] (C : Coins ι)

omit [Fintype ι] [DecidableEq ι] in
theorem strict_average {u v d : ℝ} (i : ι) (he : d = u - C.p i true * (u-v))
    (hu : u ≠ d ∨ v ≠ d) : d < u ∨ d < v := by
  have hp := C.pos i true
  have hn : C.p i true < 1 := by linarith [C.pos i false,C.prob_pair i]
  rcases lt_trichotomy u v with h|h|h
  · exact .inr (by nlinarith [mul_pos (sub_pos.mpr hn) (sub_pos.mpr h)])
  · have hh : d = u := by rw [he,h,sub_self,mul_zero,sub_zero]
    exact (hu.elim (fun t => t hh.symm) (fun t => t (h.symm.trans hh.symm))).elim
  exact .inl (by nlinarith [mul_pos hp (sub_pos.mpr h)])

theorem Snapshot.rise_gate (hs : D.Snapshot H P x F) (h : D.Gate i a b) (hi : i ∉ F)
    (T : Finset α) {z : α} (hz : z = a ∨ z = b) :
    let u := D.feed C H P T x
    let d := D.drain C H P T x z
    (u (D.left i) = d ∧ u (D.right i) = d) ∨ ∃ v, D.Leads v z ∧ d < u v := by
  dsimp only
  by_cases he : D.feed C H P T x (D.left i) = D.drain C H P T x z ∧
      D.feed C H P T x (D.right i) = D.drain C H P T x z
  · exact .inl he
  right
  have hh := not_and_or.mp he
  obtain ⟨hu,hv⟩ := hs.average C hi h T
  rcases hz with rfl|rfl
  · exact (strict_average C i hu hh).elim
      (fun h' => ⟨_,h.leads.1.1,h'⟩) (fun h' => ⟨_,h.leads.1.2,h'⟩)
  rw [show ∀ u v p : ℝ, v+p*(u-v) = v-p*(v-u) by intros; ring] at hv
  exact (strict_average C i hv hh.symm).elim
    (fun h' => ⟨_,h.leads.2.2,h'⟩) (fun h' => ⟨_,h.leads.2.1,h'⟩)

theorem Snapshot.rise (hs : D.Snapshot H P x F) (hb : D.Built) (T : Finset α) (z : α) :
    D.feed C H P T x z = D.drain C H P T x (D.run x z) ∨
    ∃ v, D.Leads v (D.run x z) ∧ D.drain C H P T x (D.run x z) < D.feed C H P T x v := by
  by_cases hl : ∃ i, z = D.left i
  · obtain ⟨i,rfl⟩ := hl
    obtain ⟨a,b,h⟩ := hb.pair i
    by_cases hi : i ∈ F
    · exact .inl (hs.fixed C hi h T).1.symm
    have he : D.run x (D.left i) = a ∨ D.run x (D.left i) = b := by rw [h.left]; split <;> simp
    exact Or.imp_left And.left (hs.rise_gate C h hi T he)
  by_cases hr : ∃ i, z = D.right i
  · obtain ⟨i,rfl⟩ := hr
    obtain ⟨a,b,h⟩ := hb.pair i
    by_cases hi : i ∈ F
    · exact .inl (hs.fixed C hi h T).2.symm
    have he : D.run x (D.right i) = a ∨ D.run x (D.right i) = b := by rw [h.right]; split <;> simp
    exact Or.imp_left And.right (hs.rise_gate C h hi T he)
  exact .inl (drain_fixed C (H := H) (x := x)
    (fun y _ => hb.other z (not_exists.mp hl) (not_exists.mp hr) y x) P T).symm

omit [Finite α] in
theorem Snapshot.feed_live (hs : D.Snapshot H P x F) (h : 0 < D.feed C H P T x a) :
    Live (D.run x) P a := by
  by_contra hn
  have hh : D.feed C H P T x a = 0 := by
    refine Weighted.eval_fixed _ (C.total_given _ _) fun y hy => sent_dead ?_ _
    exact fun h => hn ((((hs.exact y).mp ((C.law.mem_given H).mp hy).2).1 a).mp h)
  exact h.ne' hh

end Switches
end Mott
