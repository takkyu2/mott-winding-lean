module

public import Winding.ProbeSectors

/-! # A fourth moment estimate at a circuit split -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind.Probe
set_option synthInstance.maxSize 512

variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  {f g : Perm α} {e x : α} {A B T : Finset α} {U : Finset (Finset α)}


variable (D : Switches ι α) (h : ι → ℝ)
  {C₀ E : Finset α}

variable {c : Toss ι}

theorem pair_integral (hb : D.Built) (hc : loop (D.run c) e = univ) :
    twins D univ e (pairTerm D h) =
      (-1/12) * twins D univ e (fun B => flow D univ h B ^ 4) +
      halfNorm D h univ / 2 * (chance D univ e * halfNorm D h univ) +
      twins D univ e (mixed D h) + (-2)*(chance D univ e * (quartic h/3)) := by
  have hh : ∑ j ∈ gates D univ, h j * cubic h j = quartic h/3 := by
    rw [gates_all,quartic,sum_div]
    exact sum_congr rfl fun _ _ => by unfold cubic; ring
  have hx (B : Finset α) : pairTerm D h B =
      (-1/12) * flow D univ h B ^ 4 + halfNorm D h univ / 2 * flow D univ h B ^ 2 +
      mixed D h B + (-2) * (flow D univ h B * flow D univ (cubic h) B) := by
    unfold pairTerm
    ring
  rw [funext hx,twins_add,twins_add,twins_add,twins_mul,twins_mul,twins_mul,
    polarized D hb hc h (cubic h),hh,isometry D hb hc h]
  rfl

/-- The fourth power is controlled by a quadratic contact test at a split.
The two nonnegative remainders in the three- and four-cycle sectors
are discarded. No bound on the number of unmarked small cycles is used. -/
theorem fourth_charge (hb : D.Built) (hc : loop (D.run c) e = univ) :
    twins D univ e (fun B => flow D univ h B ^ 4) / 12 +
      chance D univ e * quartic h / 6 ≤ twins D univ e (mixed D h) := by
  let _ : Nonempty α := ⟨e⟩
  have hle := (fair ι).law.eval_mono fun a _ => point_bound D h hb (D.run a) e
  have hre : (fair ι).law.eval (fun a => offset D h (loops (D.run a))) = 0 :=
    replace_mean D h _ hb
  rw [avg_coeff_zero D hb h 4,Weighted.eval_add,hre,add_zero,Weighted.eval_add,
    Weighted.eval_mul,← Weighted.event_flag] at hle
  change 0 ≤ bulkTerm D h * chance D univ e + twins D univ e (pairTerm D h) at hle
  rw [bulkTerm,pair_integral D h hb hc] at hle
  linarith only [hle]

theorem fourth_le (hb : D.Built) (hc : loop (D.run c) e = univ) :
    twins D univ e (fun B => flow D univ h B ^ 4) ≤
      12 * twins D univ e (mixed D h) := by
  have hh : 0 ≤ quartic h := sum_nonneg fun _ _ => by positivity
  linarith only [fourth_charge D h hb hc,mul_nonneg (chance_pos D hc).le hh]

end Mott.Wind.Probe
