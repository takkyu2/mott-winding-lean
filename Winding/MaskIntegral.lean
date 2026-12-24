module

public import Winding.GateMask
public import Mott.Sample

/-! # Independent re-sampling of all free switches in one closed set -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind.Probe
set_option synthInstance.maxSize 512

variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  {f g : Perm α} {e x : α} {A B T : Finset α} {U : Finset (Finset α)}

def boxed (T : Finset α) (F : Finset (Finset α) → ℝ) (f : Perm α) :=
  if sealed f T then F (inside f T) else 0

theorem sealed_sum (f : Perm α) (F : Finset (Finset α) → Finset (Finset α) → ℝ) :
    (∑ T : Finset α, if sealed f T then F (inside f T) (outside f T) else 0) =
      ∑ U ∈ (loops f).powerset, F U (loops f \ U) := by
  rw [← sum_filter]
  symm
  refine sum_bij' (fun U _ => joinSet U) (fun T _ => inside f T)
    (fun _ hu => mem_filter.mpr ⟨mem_univ _,sealed_join (mem_powerset.mp hu)⟩)
    (fun _ _ => mem_powerset.mpr (filter_subset _ _))
    (fun _ hu => inside_join (mem_powerset.mp hu))
    (fun _ ht => (mem_filter.mp ht).2.join) ?_
  intro U hu
  rw [inside_join (mem_powerset.mp hu),outside_join (mem_powerset.mp hu)]

variable (D : Switches ι α) (T : Finset α) (F G : Finset (Finset α) → ℝ)

theorem avg_sealed (hb : D.Built) {a : Toss ι} (ha : sealed (D.run a) T) (b : Toss ι) :
    (fair ι).avg (gates D T) (fun c => boxed T F (D.run c)) b =
      (fair ι).avg (gates D T) (fun c => boxed T F (D.run c)) a *
        flag (sealed (D.run b) T) := by
  unfold Coins.avg
  rw [← Weighted.eval_right]
  refine Weighted.eval_congr _ fun v _ => ?_
  have h₁ := (mask_sealed D hb (mix_apart (gates D T) a v)).mp ha
  have h₂ := mask_sealed D hb (mix_apart (gates D T) b v)
  dsimp only [boxed]
  by_cases hh : sealed (D.run b) T
  · rw [ite_eq_left h₁,ite_eq_left (h₂.mp hh),flag_one hh,mul_one,
      inside_fixed D hb hh ha]
  rw [ite_eq_right (mt h₂.mpr hh),flag_zero hh,mul_zero]

theorem local_zero (hb : D.Built)
    (he : (fair ι).law.eval (fun a => boxed T F (D.run a)) = 0) (a : Toss ι) :
    (fair ι).avg (gates D T) (fun c => boxed T F (D.run c)) a = 0 := by
  by_cases ha : sealed (D.run a) T
  · let P := (fair ι).law
    have hh := he
    rw [← Coins.avg_integral _ (gates D T)] at hh
    have hv (v : Toss ι) (_ : v ∈ P.dom) := avg_sealed D T F hb ha v
    rw [Weighted.eval_congr _ hv,Weighted.eval_mul] at hh
    have ht : 0 < P.eval (fun b => flag (sealed (D.run b) T)) :=
      (fair ι).eval_pos (fun _ => flag_nonneg _) (x := a) (by rw [flag_one ha]; norm_num)
    exact (mul_eq_zero.mp hh).resolve_right ht.ne'
  unfold Coins.avg
  refine (Weighted.eval_congr _ (g := fun _ => 0) ?_).trans (by rw [Weighted.eval_const,zero_mul])
  intro v _
  exact ite_eq_right (mt (mask_sealed D hb (mix_apart (gates D T) a v)).mpr ha)

theorem external_zero (hb : D.Built)
    (he : (fair ι).law.eval (fun a => boxed T F (D.run a)) = 0) :
    (fair ι).law.eval (fun a => boxed T F (D.run a) * G (outside (D.run a) T)) = 0 := by
  have hi : Ignores (gates D T) (fun a => G (outside (D.run a) T)) :=
    fun _ _ h => congrArg G (outer_fixed D hb h)
  rw [← Coins.avg_test _ _ _ hi]
  simp only [local_zero D T F hb he,zero_mul,Weighted.eval_const]

end Mott.Wind.Probe
