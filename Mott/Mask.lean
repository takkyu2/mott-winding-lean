module

public import Mott.Programme
public import Mott.TimeChoice

/-! # Filling in unobserved edges on an auxiliary finite torus -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

variable {ρ : ℝ}

open Chime
variable {τ : Type} {J R k₀ b a j : ℕ} {θ q : ℝ} {P : PM (Chime L)}

set_option synthInstance.maxSize 512
open Calendar
variable {T Q V d : ℕ} {s r w h : ℝ} {X : Finset (Site L)}


def selectEdge (e : E ↪ U) (x : Option U) : Option E :=
  if h : ∃ y, x = some (e y) then some h.choose else none

theorem select_some (e : E ↪ U) (x : Option U) (y : E) :
    selectEdge e x = some y ↔ x = some (e y) := by
  unfold selectEdge
  split
  next h =>
    rw [Option.some.injEq]
    conv_rhs => rw [h.choose_spec,Option.some.injEq,e.injective.eq_iff]
  next h =>
    exact iff_of_false (by simp) (fun hy => h ⟨y,hy⟩)

theorem PM.same_some [Fintype E] {P Q : PM (Option E)}
    (h : ∀ y, P.p (some y) = Q.p (some y)) : P = Q := by
  refine PM.equal (fun x => ?_)
  cases x with
  | some y => exact h y
  | none =>
    have hp := P.mass
    have hq := Q.mass
    rw [Fintype.sum_option] at hp hq
    simp_rw [h] at hp
    exact add_right_cancel (hp.trans hq.symm)

theorem lottery_select [Fintype E] [Fintype U] (e : E ↪ U) {a : ℝ} (ha : 0 ≤ a)
    (P : PM (Option U)) (hp : ∀ z, P.p (some z) = a / (1 + load E a)) :
    P.observe (selectEdge e) = lottery E ha := by
  refine PM.same_some fun y => ?_
  simp only [PM.observe,lottery,offer]
  rw [sum_eq_single_of_mem (some (e y)) (mem_univ _),
    flag_one ((select_some _ _ _).mpr rfl),mul_one,hp]
  intro z _ hn
  rw [flag_zero (fun he => hn ((select_some _ _ _).mp he)),mul_zero]

theorem full_exists (ht : Pace b ρ) (hb : 12*L^3 ≤ b) : ∃ P : PM (Chime L), Full P ρ := by
  have he : Fintype.card (Edge L)*ρ ≤ 1 := by
    rw [edge_card]
    have h : 2 * (↑(6 * L^3 : ℕ):ℝ) ≤ b := by exact_mod_cast (show 2*(6*L^3) ≤ b by omega)
    linarith only [mul_le_mul_of_nonneg_right h ht.nonneg,ht.maximum]
  let p : Chime L → ℝ := fun x =>
    match x with
    | none => 1 - Fintype.card (Edge L)*ρ
    | some _ => ρ
  have hn (x) : 0 ≤ p x := by cases x; exact sub_nonneg.mpr he; exact ht.nonneg
  have hm : ∑ x, p x = 1 := by simp [Fintype.sum_option,p,nsmul_eq_mul]
  exact ⟨⟨p,hn,hm⟩,fun _ => rfl⟩

namespace Programme
variable (G : Programme τ J R b k₀ j)

def passes (e : ↥(touches X) ↪ Edge T) (k a : ℕ) (θ : ℝ) (z : Clock τ X) :=
  ∃ x : τ → Chime T, G.Test k a θ x ∧ (∀ i, selectEdge e (x i) = z i)

theorem passes_bound [Fintype τ] [DecidableEq τ] [NeZero T] {v : ℝ}
    (hv : 0 ≤ v) (hp : Pace b (Timing.chance X v))
    (hb : 16 ≤ b) (ht : 12*T^3 ≤ b)
    (hc : Regime T R k₀ j k a θ)
    (hε : Real.exp (2*q) * error T J R k₀ j k a θ ≤ 1/2)
    (e : ↥(touches X) ↪ Edge T) : TrialBound hv q (G.passes e k a θ) := by
  obtain ⟨P,hP⟩ := full_exists hp ht
  unfold TrialBound
  rw [← lottery_select e hv P hP,Weighted.event_flag,PM.rows_observe]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le) hε
  refine (Weighted.event_mono _ ?_).trans (G.test_bound hp hP hb hc)
  intro x _ hn hh
  exact hn ⟨x,hh,fun _ => rfl⟩

end Programme

namespace Timing
variable {K : ℕ} [NeZero K] {ι : Type} {I : Finset ι}
  {W : ι → Finset (Site L)} {D : ℕ}

theorem clock_bound [NeZero T] (H : Timing s r q V Q b d m w)
    (G : Programme (Fin Q × Fin b) J R b k₀ j) (hk : 2 ≤ K) (hL : 3 ≤ L) (hh : |h| ≤ 3/8)
    (hn : 2048 ≤ n+1) (hn' : m ≤ n)
    (hb : 16 ≤ b) (ht : 12*T^3 ≤ b)
    (hc : Programme.Regime T R k₀ j k a θ)
    (hε : Real.exp (2*q) * Programme.error T J R k₀ j k a θ ≤ 1/2)
    (hsep : spaced D I W) (hr : 1 ≤ D) (hs : 0 ≤ q) (hs' : 2*q ≤ D)
    (hw : ∀ i ∈ I, (W i).card ≤ V) (e : ∀ i, ↥(touches (W i)) ↪ Edge T) :
    (particles L K n m).massOn (localRate r w h) univ (fun A =>
      flag (∀ i ∈ I, ¬ H.blocks.calendar.pass hk hL (W i) (G.passes (e i) k a θ) A)) ≤
      2 * Real.exp (I.card * (2-q)) * (particles L K n m).partition (localRate r w h) univ := by
  refine H.simultaneous hk hL hh hn hn' hsep hr hs hs' hw _ (fun i hi =>
    G.passes_bound (H.rate hn) ?_ hb ht hc hε (e i))
  have he := H.frequency (hw i hi) hn
  exact ⟨div_nonneg (H.rate hn)
    (add_nonneg zero_le_one (load_nonneg _ (H.rate hn))),he.1,he.2⟩

end Timing
end Mott
