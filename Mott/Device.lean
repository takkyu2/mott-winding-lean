module

public import Mott.StationaryTest

/-! # Disjoint reversible insertions with a normalized choice of path -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

variable {ι Γ ρ : Type} {P : Weighted Ω} {x : Ω → Γ} {f : Γ → Γ}
  {H : ℝ}

structure Device (Ω ρ : Type) where
  menu : Finset ρ
  mass : ρ → ℝ
  put : ρ → Ω → Ω
  input : Ω → Prop
  rate : Ω → ℝ

namespace Device

variable (D : Device Ω ρ)

def take (u : Ω) := flag (D.input u)
def give (u : Ω) := ∑ e ∈ D.menu, flag (D.input (D.put e u)) * D.rate u

structure Correct (P : Weighted Ω) (x : Ω → Γ) (f : Γ → Γ) (H : ℝ) : Prop where
  norm : ∑ d ∈ D.menu, D.mass d = 1
  rev : ∀ d ∈ D.menu, Function.Involutive (D.put d)
  show_act : ∀ d ∈ D.menu, ∀ u, D.input u → x (D.put d u) = f (x u)
  change : ∀ d ∈ D.menu, ∀ u, D.input u →
    P.w (D.put d u)*D.rate (D.put d u) = D.mass d*P.w u
  bound : ∀ d ∈ D.menu, ∀ u, D.input u → |D.rate (D.put d u)| ≤ H
  unique : ∀ d ∈ D.menu, ∀ e ∈ D.menu, ∀ u,
    D.input (D.put d u) → D.input (D.put e u) → d = e

structure Apart (B : Device Ω ρ) : Prop where
  commute : ∀ d ∈ D.menu, ∀ e ∈ B.menu, Function.Commute (D.put d) (B.put e)
  input : ∀ d ∈ D.menu, ∀ u, B.input (D.put d u) ↔ B.input u
  rate : ∀ d ∈ D.menu, ∀ u, B.rate (D.put d u) = B.rate u

variable {D B : Device Ω ρ}

theorem Apart.take (h : D.Apart B) (d : ρ) (hd : d ∈ D.menu) (u : Ω) :
    B.take (D.put d u) = B.take u := by
  rw [Device.take,h.input d hd,Device.take]

theorem Apart.give (h : D.Apart B) (d : ρ) (hd : d ∈ D.menu) (u : Ω) :
    B.give (D.put d u) = B.give u := by
  unfold Device.give
  refine sum_congr rfl fun e he => ?_
  rw [← h.commute d hd e he u,h.input d hd,h.rate d hd]

theorem Correct.give (h : D.Correct P x f H) (hp : 0 ≤ H) (u : Ω) :
    |D.give u| ≤ H := by
  unfold Device.give
  by_cases he : ∃ e ∈ D.menu, D.input (D.put e u)
  · obtain ⟨e,he,hu⟩ := he
    rw [sum_eq_single_of_mem e he,flag_one hu,one_mul]
    · simpa only [h.rev e he u] using h.bound e he _ hu
    intro d hd hn
    rw [flag_zero (fun hc => hn (h.unique d hd e he u hc hu)),zero_mul]
  rw [sum_eq_zero (fun d hd => by
    rw [flag_zero (fun hc => he ⟨d,hd,hc⟩),zero_mul]),abs_zero]
  exact hp

variable [Fintype Ω]

theorem Correct.transfer (h : D.Correct P x f H) (hp : P.dom = univ)
    {q : Ω → ℝ} (hq : ∀ d ∈ D.menu, ∀ u, q (D.put d u) = q u) :
    Transfer P x f D.take D.give q := by
  intro F
  simp only [Device.give,sum_mul,P.eval_sum]
  let v := fun u => D.take u * q u * F (f (x u))
  suffices he : ∀ d ∈ D.menu, P.eval (fun u =>
      flag (D.input (D.put d u)) * D.rate u * q u * F (x u)) = D.mass d * P.eval v by
    rw [sum_congr rfl he,← sum_mul,h.norm,one_mul]
  intro d hd
  let g := fun u => P.w u * (flag (D.input (D.put d u)) * D.rate u * q u * F (x u))
  rw [Weighted.eval,hp,← Equiv.sum_comp (h.rev d hd).toPerm g,← P.eval_mul,Weighted.eval,hp]
  refine sum_congr rfl fun u _ => ?_
  change g (D.put d u) = _
  unfold g v take
  rw [h.rev d hd u,hq d hd]
  by_cases hu : D.input u
  · rw [flag_one hu,h.show_act d hd u hu]
    linear_combination q u * F (f (x u)) * h.change d hd u hu
  rw [flag_zero hu]; ring

theorem operations {D : ι → Device Ω ρ} {F : ι → Γ → Γ}
    (hp : P.dom = univ) (hh : 0 ≤ H)
    (hc : ∀ i, (D i).Correct P x (F i) H)
    (ha : ∀ i j, i ≠ j → (D i).Apart (D j))
    (hi : ∀ i, Function.Involutive (F i))
    (hf : ∀ i j, i ≠ j → Function.Commute (F i) (F j)) :
    Operations P x F (fun i => (D i).take) (fun i => (D i).give) H where
  before i u := by unfold take flag; split <;> norm_num
  after i := (hc i).give hh
  invol := hi
  commute := hf
  solo i := (hc i).transfer hp (fun _ _ _ => rfl)
  other_in i j h := (hc i).transfer hp (ha i j h).take
  other_out i j h := (hc i).transfer hp (ha i j h).give

end Device
end Mott
