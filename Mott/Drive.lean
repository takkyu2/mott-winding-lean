module

public import Mott.RadiusLaw
public import Mott.Concentration

/-! # A schedule test uniform in both the starting point and all eight inward directions -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

variable {ρ : ℝ}
namespace Chime
variable {P : PM (Chime L)} {c : Chime L} {x y z : Site L}
  {u v w : List (Chime L)} {i j : ℕ}

variable [NeZero L]
open Circle
variable {f g : Site L → ℝ}


def lengthFrom (x y : Site L) : ℝ := separation x y

omit [NeZero L] in
theorem gentle_length (x : Site L) : Gentle (lengthFrom x) := by
  intro y i
  obtain ⟨h₁,h₂⟩ := ahead_sep x y i
  have hh : lengthFrom x y ≤ lengthFrom x (ahead y i) + 1 := by
    unfold lengthFrom; exact_mod_cast h₁
  have hg : lengthFrom x (ahead y i) ≤ lengthFrom x y + 1 := by
    unfold lengthFrom; exact_mod_cast h₂
  rw [abs_le]
  constructor <;> linarith

theorem Zoom.mean_length (h : Zoom ρ L n k) (hp : Full P ρ) (x : Site L) :
    walk P n (lengthFrom x) x ≤ 3*2^16 * k := by
  let o : Sign := fun _ => false
  have he : lengthFrom x = (fun y => ∑ i, radius (front o x y i)) := by
    funext y
    simp only [radius,front,o,Bool.false_eq_true,ite_false,← dist_difference]
    simp only [lengthFrom,separation,Nat.cast_sum,ringSep]
  rw [he,walk_front hp o x x (fun z => ∑ i, radius (z i)),front_same,← finish_eval,
    Weighted.eval_sum _ (univ : Finset Axis) (fun i (z : Site L) => radius (z i))]
  refine (sum_le_sum (fun i _ => h.first hp i)).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin,Nat.cast_ofNat]; ring

def Drive (k : ℕ) (w : List (Chime L)) : Prop :=
  ∀ x, through w (lengthFrom x) x ≤ 2^18*k ∧
    ∀ o, k/32 ≤ through w (fun y => score k (front o x y)) x

theorem Zoom.drive (h : Zoom ρ L n k) (hp : Full P ρ) :
    (P.words n).event (fun w => ¬Drive k w) ≤
      9*((L^3:ℕ):ℝ)*Real.exp (1/4 - k/64) := by
  let r := Real.exp (1/4 - k/64)
  have ha (x : Site L) : (P.words n).event (fun w =>
      ¬through w (lengthFrom x) x ≤ 2^18*k) ≤ r := by
    refine (Weighted.event_mono _ ?_).trans ((upper_tail hp (gentle_length x) n x (k/32)).trans ?_)
    · intro w _ hw; linarith [h.mean_length hp x,Nat.cast_nonneg (α := ℝ) k]
    exact Real.exp_le_exp.mpr (by ring_nf; exact le_rfl)
  let low := fun x o (w : List (Chime L)) =>
    ¬ k/32 ≤ through w (fun y => score k (front o x y)) x
  have hb (x : Site L) (o : Sign) : (P.words n).event (low x o) ≤ r := by
    refine (Weighted.event_mono _ ?_).trans
      ((lower_tail hp ((score_gentle h.big).front o x) n x (k/32)).trans ?_)
    · intro w _ hw; unfold low at hw; linarith [h.mean_score hp x o]
    exact Real.exp_le_exp.mpr (by ring_nf; exact le_rfl)
  let fail := fun (x : Site L) (w : List (Chime L)) => ¬through w (lengthFrom x) x ≤ 2^18*k ∨ ∃ o, low x o w
  have hf (x : Site L) : (P.words n).event (fail x) ≤ 9*r := by
    have he : (P.words n).event (fun w => ∃ o, low x o w) ≤ 8*r := by
      refine (Weighted.event_union _ univ (low x) (fun w _ hh => by
        obtain ⟨o,ho⟩ := hh; exact ⟨o,mem_univ _,ho⟩)).trans ?_
      refine (sum_le_sum (fun o _ => hb x o)).trans_eq ?_
      rw [sum_const,nsmul_eq_mul,card_univ,eight_signs,Nat.cast_ofNat]
    refine (Weighted.event_or _ _ _).trans ((add_le_add (ha x) he).trans_eq ?_)
    ring
  refine (Weighted.event_union _ univ fail ?_).trans ?_
  · intro w _ hw
    obtain ⟨x,hx⟩ := not_forall.mp hw
    exact ⟨x,mem_univ _,(not_and_or.mp hx).imp_right not_forall.mp⟩
  refine (sum_le_sum (fun x _ => hf x)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_univ,site_card]
  unfold r; ring

end Chime
end Mott
