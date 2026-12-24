module

public import Mott.Survey
public import Mott.Bootstrap

/-! # Conditional currents after the backward inspections -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

variable {ι τ γ : Type} {p : ℕ}

variable {N M R b a j k₀ : ℕ}

variable {α : Type} {g f : Perm α} {z u : α} {C S : ℕ}

variable [DecidableEq ι] {D : Switches ι α} {c y : Toss ι}

variable [Fintype ι] [Fintype α] {R : Survey α} {P : Finset α}


structure Current (R : Survey α) (D : Switches ι α) (P : Finset α) (c : Toss ι) where
  outflow : α → ℝ
  inflow : α → ℝ
  cost : ι → ℝ
  out_unit : ∀ z, outflow z ∈ Set.Icc (0:ℝ) 1
  in_unit : ∀ z, inflow z ∈ Set.Icc (0:ℝ) 1
  positive : ∀ i, 0 ≤ cost i
  total : ∑ i, cost i ≤ (R.starts.card:ℝ)
  pin : ∀ {z}, z ∈ P → outflow z = flag (z ∈ R.starts)
  relay : ∀ {z}, z ∉ P → inflow z = outflow z
  occupied : ∀ {z}, 0 < outflow z → Live (D.run c) P z
  line : ∀ {z}, R.locked (D.run c) z → inflow (D.run c z) = outflow z
  climb : ∀ z, outflow z = inflow (D.run c z) ∨
    ∃ v, D.Leads v (D.run c z) ∧ ¬R.locked (D.run c) v ∧ inflow (D.run c z) < outflow v
  idle : ∀ z, (∀ i, ¬InputOf D i z) → inflow (D.run c z) = outflow z
  change : ∀ i z, InputOf D i z → (outflow z - inflow (D.run c z))^2 ≤ 2*cost i
  gap : ∀ i, (∀ z, InputOf D i z → Live (D.run c) P z ∧ ¬R.locked (D.run c) z) →
    (outflow (D.left i) - outflow (D.right i))^2 ≤ 2*cost i

namespace Survey
variable (R : Survey α)

def sentAt (D : Switches ι α) (P : Finset α) (c : Toss ι) :=
  D.feed (fair _) (D.expose P (R.asked D)) P R.starts c

def got (D : Switches ι α) (P : Finset α) (c : Toss ι) :=
  D.drain (fair _) (D.expose P (R.asked D)) P R.starts c

def loss (D : Switches ι α) (P : Finset α) (c : Toss ι) :=
  D.loss (fair _) (D.expose P (R.asked D)) P R.starts c (D.seen P (R.asked D) c)

theorem movement (hb : D.Built) (P : Finset α) (c : Toss ι)
    (i : ι) (z : α) (hi : InputOf D i z) :
    (R.sentAt D P c z - R.got D P c (D.run c z))^2 ≤ 2*R.loss D P c i := by
  obtain ⟨a,b,h⟩ := hb.pair i
  have hs := R.exposure hb P c
  unfold sentAt got loss Switches.loss
  split
  next hf =>
    obtain ⟨h₁,h₂⟩ := hs.fixed (fair _) hf h R.starts
    rcases hi with rfl|rfl <;> simp only [h₁,h₂] <;> simp
  next hf =>
    obtain ⟨h₁,h₂⟩ := hs.average (fair _) hf h R.starts
    have hp : (fair ι).p i true = 1/2 := rfl
    have hn : (fair ι).p i false = 1/2 := rfl
    have hh := sq_nonneg (R.sentAt D P c (D.left i) - R.sentAt D P c (D.right i))
    unfold sentAt at hh
    rcases hi with rfl|rfl <;> first | rw [h.left] | rw [h.right]
    all_goals split <;> rw [hp,hn] <;> (first | rw [h₁,hp] | rw [h₂,hp]) <;> nlinarith only [hh]

omit [Fintype α] in
theorem locked_alternative (hb : D.Built) (P : Finset α)
    {v w : α} (hl : D.Leads v (D.run c w)) (hv : R.locked (D.run c) v) :
    R.sentAt D P c w = R.got D P c (D.run c w) := by
  have hs := R.exposure hb P c
  obtain ⟨y,hy⟩ := hl
  by_cases hi : ∃ i, InputOf D i v
  · obtain ⟨i,hi⟩ := hi
    have hf : i ∈ D.seen P (R.asked D) c := by
      refine mem_union_left _ (mem_filter.mpr ⟨mem_univ _,?_⟩)
      rcases hi with rfl|rfl
      · exact .inl hv
      exact .inr hv
    obtain ⟨a,b,h⟩ := hb.pair i
    have hw : w = D.left i ∨ w = D.right i := by
      have h' : D.run c w = a ∨ D.run c w = b := by
        rw [← hy]
        rcases hi with rfl|rfl
        · rw [h.left]; split <;> simp
        rw [h.right]; split <;> simp
      rw [← (D.run c).injective.eq_iff,← (D.run c).injective.eq_iff (a := w) (b := D.right i),
        h.left,h.right]
      split; exact h'.symm; exact h'
    obtain ⟨h₁,h₂⟩ := hs.fixed (fair _) hf h R.starts
    rcases hw with rfl|rfl
    · exact h₁.symm
    exact h₂.symm
  have he : v = w := (D.run c).injective
    ((hb.determined (y := c) (c := y) (fun i hh => (hi ⟨i,hh⟩).elim)).trans hy)
  subst w
  exact (Switches.drain_fixed (fair _) (H := D.expose P (R.asked D)) (x := c)
    (fun _ he => R.reading hb he hv) P R.starts).symm

def current (hb : D.Built) (hp : R.starts ⊆ P) (c : Toss ι) : Current R D P c where
  outflow := R.sentAt D P c
  inflow := R.got D P c
  cost := R.loss D P c
  out_unit := D.feed_unit _ _ _ _ _
  in_unit := D.drain_unit _ _ _ _ _
  positive := D.loss_nonneg _ _ _ _ _ _
  total := (R.exposure hb P c).energy _ hb hp
  pin hz := Switches.feed_pin _ hz _ _ _ _
  relay hz := Switches.drain_feed _ hz _ _ _ _
  occupied hz := (R.exposure hb P c).feed_live _ hz
  line hz := Switches.drain_fixed _ (fun _ he => R.reading hb he hz) _ _
  climb z := by
    by_cases h : R.sentAt D P c z = R.got D P c (D.run c z)
    · exact .inl h
    obtain ⟨v,hl,hv⟩ := ((R.exposure hb P c).rise (fair _) hb R.starts z).resolve_left h
    exact .inr ⟨v,hl,fun hu => h (R.locked_alternative hb P hl hu),hv⟩
  idle z h := Switches.drain_fixed _ (fun y _ => hb.determined (fun i hi => (h i hi).elim)) _ _
  change := R.movement hb P c
  gap i h := by
    rw [loss,Switches.loss,ite_eq_right (R.unbound h)]
    simp only [sentAt,fair]
    exact le_of_eq (by ring)

end Survey
end Mott
