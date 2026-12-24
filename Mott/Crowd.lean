module

public import Mott.Relative

/-! # A simultaneous separation in an observed stretch, after repeated waits -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

variable {ρ : ℝ}

namespace Chime
variable {P : PM (Chime L)} {a b d j r : ℕ} {u v w : List (Ringing L)}
  {X : Fin k → Site L}


theorem erase_eval (P : PM (Chime L)) (n : ℕ) (f : List (Chime L) → ℝ) :
    ((ringing P).words n).eval (fun w => f (w.map Prod.fst)) = (P.words n).eval f := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [PM.words_cons,ringing_eval,PM.words_cons]
    exact P.law.eval_congr fun c _ => by
      simp only [List.map_cons,add_self_div_two]
      exact ih (fun w => f (c::w))

def disperse (r : ℕ) (X : Fin k → Site L) (w : List (Ringing L)) : Prop :=
  ∀ i j, X i ≠ X j → ∀ l : Axis, r < ringSep (ride w (X i) l) (ride w (X j) l)

theorem disperse_bound [NeZero L] (hp : Full P ρ) (hl : Circle.Lazy (2*ρ))
    {δ : ℝ} (hd : 0 < δ) (hr : r < L) (hm : 0 < m) (hL : m ≤ L)
    (h₁ : 8*((r+1:ℕ):ℝ) ≤ m*δ)
    (h₂ : 16*((r+1:ℕ):ℝ)*(m:ℝ)^2 ≤ n*ρ*δ^2) (X : Fin k → Site L) :
    ((ringing P).words n).event (fun w => ¬disperse r X w) ≤ (k:ℝ)^2*3 * (4*δ) := by
  let I := (univ : Finset ((Fin k × Fin k) × Axis)).filter fun ij => X ij.1.1 ≠ X ij.1.2
  refine ((ringing P).words n |>.event_union I (fun ij w =>
    ringSep (ride w (X ij.1.1) ij.2) (ride w (X ij.1.2) ij.2) ≤ r) ?_).trans ?_
  · intro w _ h
    unfold disperse at h
    push Not at h
    obtain ⟨i,j,hij,l,he⟩ := h
    exact ⟨((i,j),l),mem_filter.mpr ⟨mem_univ _,hij⟩,he⟩
  refine (sum_le_sum (fun ij hij =>
    close_bound hp hl (mem_filter.mp hij).2 hd hr hm hL h₁ h₂ ij.2)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have hI : I.card ≤ k^2*3 := (card_le_univ I).trans_eq (by simp [sq,Axis])
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hI) (by positivity)

def Ready (a r : ℕ) (X : Fin k → Site L) (w : List (Ringing L)) : Prop :=
  ∃ u v z, w = u ++ v ++ z ∧ disperse r X u ∧ Inspected a (v.map Prod.fst)

theorem Ready.after (h : Ready a r (ride u ∘ X) w) : Ready a r X (u++w) := by
  obtain ⟨l,v,z,rfl,hd,hi⟩ := h
  refine ⟨u++l,v,z,by simp,?_,hi⟩
  intro i j hij
  simp only [ride_append,Perm.mul_apply]
  exact hd i j ((ride u).injective.ne hij)

theorem Ready.before (h : Ready a r X u) (w : List (Ringing L)) : Ready a r X (u++w) := by
  obtain ⟨l,v,z,rfl,hd,hi⟩ := h
  exact ⟨l,v,z++w,by simp,hd,hi⟩

def Every (L k a r : ℕ) (w : List (Ringing L)) := ∀ X : Fin k → Site L, Ready a r X w

theorem one_try (ht : Pace b ρ) (hp : Full P ρ)
    (ho : 7*((L^3:ℕ):ℝ) * Real.exp (-(a:ℝ)/32) ≤ 1/4)
    (hw : ((ringing P).words n).event (fun w => ¬disperse r X w) ≤ 1/4) :
    ((ringing P).words (n+a*b)).event (fun w => ¬Ready a r X w) ≤ 1/2 := by
  have hi := (observed ht hp a).trans ho
  rw [Weighted.event_flag,PM.words_append]
  have he := add_le_add hw hi
  rw [show (1:ℝ)/2 = 1/4 + 1/4 by norm_num]
  refine le_trans ?_ he
  rw [Weighted.event_flag,Weighted.event_flag,← erase_eval P,
    ← ((ringing P).words n).const_eval (PM.words_total _ _)
      (((ringing P).words (a*b)).eval _),← Weighted.eval_add]
  refine Weighted.eval_mono _ fun u _ => ?_
  rw [← ((ringing P).words (a*b)).const_eval (PM.words_total _ _) (flag _),← Weighted.eval_add]
  refine Weighted.eval_mono _ fun v _ => ?_
  by_cases h : Ready a r X (u++v)
  · rw [flag_zero (not_not.mpr h)]; exact add_nonneg (flag_nonneg _) (flag_nonneg _)
  rw [flag_one h]
  by_cases hd : disperse r X u
  · have hn : ¬Inspected a (v.map Prod.fst) :=
      fun g => h ⟨u,v,[],by simp,hd,g⟩
    rw [flag_one hn]; exact le_add_of_nonneg_left (flag_nonneg _)
  rw [flag_one hd]; exact le_add_of_nonneg_right (flag_nonneg _)

theorem many_tries (h : ∀ X : Fin k → Site L,
    ((ringing P).words d).event (fun w => ¬Ready a r X w) ≤ 1/2)
    (j : ℕ) (X : Fin k → Site L) :
    ((ringing P).words (j*d)).event (fun w => ¬Ready a r X w) ≤ (1/2:ℝ)^j := by
  induction j generalizing X with
  | zero => rw [pow_zero]; exact (Weighted.event_le _ _).trans_eq (PM.words_total _ _)
  | succ j ih =>
    rw [Nat.succ_mul,Nat.add_comm,Weighted.event_flag,PM.words_append,pow_succ']
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (h X) (by positivity))
    rw [Weighted.event_flag,← Weighted.eval_right]
    refine Weighted.eval_mono _ fun u _ => ?_
    by_cases hh : Ready a r X u
    · rw [flag_zero (not_not.mpr hh),zero_mul]
      exact Weighted.eval_upper _ (PM.words_total _ _) fun v _ =>
        (flag_zero (not_not.mpr (hh.before v))).le
    rw [flag_one hh,one_mul]
    exact (Weighted.event_mono _ (fun v _ h₀ h₁ => h₀ (Ready.after h₁))).trans (ih (ride u ∘ X))

theorem every_bound (h : ∀ X : Fin k → Site L,
    ((ringing P).words d).event (fun w => ¬Ready a r X w) ≤ 1/2)
    (hl : j*d ≤ n) :
    ((ringing P).words n).event (fun w => ¬Every L k a r w) ≤
      ((L^3:ℕ):ℝ)^k * (1/2:ℝ)^j := by
  refine (Weighted.event_union _ univ (fun (X : Fin k → Site L) w => ¬Ready a r X w)
    (fun w _ hh => by obtain ⟨X,hX⟩ := not_forall.mp hh; exact ⟨X,mem_univ _,hX⟩)).trans ?_
  have he (X : Fin k → Site L) :
      ((ringing P).words n).event (fun w => ¬Ready a r X w) ≤ (1/2:ℝ)^j := by
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hl
    rw [Weighted.event_flag,PM.words_append]
    refine le_trans ?_ (many_tries h j X)
    refine Weighted.eval_mono _ fun u _ => Weighted.eval_upper _ (PM.words_total _ _) ?_
    intro v _
    exact flag_mono fun hh g => hh (Ready.before g v)
  refine (sum_le_sum (fun X _ => he X)).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,site_card,Fintype.card_fin,Nat.cast_pow]

end Chime
end Mott
