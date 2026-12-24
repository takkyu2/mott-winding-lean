module

public import Winding.InsideVariation
public import Winding.ProbeResistance

/-! # Extending the daughter voltage variation by zero across every missing switch -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind.Probe
set_option synthInstance.maxSize 512

variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  {f g : Perm α} {e x : α} {A B T : Finset α} {U : Finset (Finset α)}


variable (D : Switches ι α) (d : α → ℝ)
  {a c : Toss ι} {C₀ : Finset α}

def extend (A : Finset α) (h : ι → ℝ) (j : ι) := if j ∈ gates D A then h j else 0

def voltageGap (e : α) (T : Finset α) := extend D T (rooted D d e T)

def norm2 (h : ι → ℝ) := ∑ j, h j ^ 2

def exposure (e : α) (T : Finset α) (h : ι → ℝ) :=
  ∑ j ∈ gates D T, h j ^ 2 * (resistance D T e e (D.left j) + resistance D T e e (D.right j))

omit [Fintype α] [DecidableEq ι] in
theorem norm2_pos (h : ι → ℝ) : 0 ≤ norm2 h := sum_nonneg fun _ _ => sq_nonneg _

omit [Fintype α] in
theorem extend_norm (T : Finset α) (h : ι → ℝ) :
    norm2 (extend D T h) = halfNorm D h T := by
  simp [norm2,extend,halfNorm,gates,← sum_filter]

theorem entry_cost {a b t u : Prop} [Decidable a] [Decidable b] [Decidable t] [Decidable u]
    (ha : a → t) (hb : b → u) (x y : ℝ) :
    ((if (t ∧ ¬a) ∧ u ∧ ¬b then x else 0) - (if t ∧ u then y else 0)) ^ 2 +
      2 * (if a ∧ b then y ^ 2 else 0) ≤
      (if (t ∧ ¬a) ∧ u ∧ ¬b then (x-y)^2 else 0) +
      2 * (if t ∧ u then y ^ 2 * (flag a + flag b) else 0) := by
  rcases Classical.em a with ha'|ha' <;> rcases Classical.em b with hb'|hb'
  · simp [ha',hb',ha ha',hb hb',flag]; nlinarith [sq_nonneg y]
  · simp [ha',hb',ha ha',flag]; split <;> simp_all; nlinarith [sq_nonneg y]
  · simp [ha',hb',hb hb',flag]; split <;> simp_all; nlinarith [sq_nonneg y]
  simp [ha',hb',flag]; split <;> simp

theorem variation_split (he : e ∉ B) (hs : B ⊆ T) :
    norm2 (voltageGap D d e (T \ B) - voltageGap D d e T) +
      2 * halfNorm D (rooted D d e T) B ≤
    halfNorm D (rooted D d e (T \ B) - rooted D d e T) (T \ B) +
      2 * ∑ j ∈ gates D T, rooted D d e T j ^ 2 *
        (cutTest e (D.left j) B + cutTest e (D.right j) B) := by
  simp only [norm2,voltageGap,extend,halfNorm,mem_sdiff,Pi.sub_apply,
    gates,sum_filter,mul_sum,← sum_add_distrib,cutTest,he,false_and,flag_zero (not_false),
    not_false_eq_true,and_true,zero_add,mem_filter,mem_univ,true_and]
  exact sum_le_sum fun j _ => entry_cost (fun h => hs h) (fun h => hs h) _ _

theorem exposure_split (hc : loop (D.run c) e = T) (h : ι → ℝ) :
    twins D T e (fun B => ∑ j ∈ gates D T, h j ^ 2 *
        (cutTest e (D.left j) B + cutTest e (D.right j) B)) =
      chance D T e * exposure D e T h := by
  rw [twins_sum D T e (gates D T) (fun j B => h j ^ 2 *
        (cutTest e (D.left j) B + cutTest e (D.right j) B)),exposure,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [twins_mul,twins_add,resistance,resistance,← add_div]
  have hp := (chance_pos D hc).ne'
  field_simp

theorem voltage_variation (hb : D.Built) (hc : loop (D.run c) e = T) :
    twins D T e (fun B => norm2 (voltageGap D d e (T \ B) - voltageGap D d e T)) ≤
    2 * (chance D T e * exposure D e T (rooted D d e T)) := by
  have hi := twins_mono D (T := T) (e := e)
    (F := fun B => norm2 (voltageGap D d e (T \ B) - voltageGap D d e T) +
      2 * halfNorm D (rooted D d e T) B)
    (G := fun B => halfNorm D (rooted D d e (T \ B) - rooted D d e T) (T \ B) +
      2 * ∑ j ∈ gates D T, rooted D d e T j ^ 2 *
        (cutTest e (D.left j) B + cutTest e (D.right j) B))
    (fun _ _ => variation_split D d (fun h => (mem_sdiff.mp h).2 (own _ _)) sdiff_subset)
  rw [twins_add,twins_add,twins_mul,twins_mul,exposure_split D hc] at hi
  linarith only [hi,inside_variation D d hb hc]

end Mott.Wind.Probe
