module

public import Winding.MarkedReplace

/-! # Restriction of rooted voltages to a daughter support -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind.Probe
set_option synthInstance.maxSize 512

variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  {f g : Perm α} {e x : α} {A B T : Finset α} {U : Finset (Finset α)}


variable (D : Switches ι α) (d : α → ℝ)
  {a c : Toss ι} {C₀ : Finset α}

def rooted (e : α) (T : Finset α) := gap D T e (centered T e d)

def variation (e : α) (T A : Finset α) : ι → ℝ :=
  if A ∈ possible D e then rooted D d e A - rooted D d e T else 0

theorem variation_zero (ha : e ∉ A) : variation D d e T A = 0 := by
  refine ite_eq_right fun h => ha ?_
  obtain ⟨x,_,rfl⟩ := mem_image.mp h
  exact own _ _

omit [Fintype α] in
theorem flow_sub (h g : ι → ℝ) (T A : Finset α) :
    flow D T (h - g) A = flow D T h A - flow D T g A := by
  simp only [flow,Pi.sub_apply,mul_sub,sum_sub_distrib]

omit [Fintype α] in
theorem bridge_zero (A B : Finset α) : bridge D 0 A B = 0 := by simp [bridge]

omit [Fintype α] in
theorem flow_cut (h : ι → ℝ) (A : Finset α) (hd : Disjoint A C₀)
    (hbc : Disjoint B C₀) :
    flow D (A ∪ B ∪ C₀) h B = flow D (A ∪ B) h B + bridge D h B C₀ := by
  simp only [flow,gates,sum_filter,bridge,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  have hl : D.left j ∈ A → D.left j ∉ C₀ := fun x => disjoint_left.mp hd x
  have hr : D.right j ∈ A → D.right j ∉ C₀ := fun x => disjoint_left.mp hd x
  by_cases hx : D.left j ∈ B <;> by_cases hy : D.right j ∈ B
  · simp [signAt,flag,hx,hy,disjoint_left.mp hbc hx,disjoint_left.mp hbc hy]
  · by_cases hu : D.right j ∈ A
    · simp [signAt,flag,hx,hy,hu,hr hu]
    simp [signAt,flag,hx,hy,hu]
  · by_cases hu : D.left j ∈ A
    · simp [signAt,flag,hx,hy,hu,hl hu]
    simp [signAt,flag,hx,hy,hu]; split <;> simp
  simp [signAt,flag,hx,hy]

theorem rooted_closed (hb : D.Built) (hc : loop (D.run c) e = T)
    (hm : B ∈ loops (D.run a)) (hs : B ⊆ T) (hn : e ∉ B) :
    flow D T (rooted D d e T) B = ∑ x ∈ B, d x := by
  have he : e ∈ T := hc ▸ own _ _
  rw [rooted,closed_charge D hb hc (centered_sum he d) hm hs,centered_off hn]

theorem daughter_bound (hb : D.Built) (hc : loop (D.run c) e = T)
    (ht : T = A ∪ B ∪ C₀)
    (hm : B ∈ loops (D.run a)) (hn : e ∉ B)
    (dab : Disjoint A B) (dac : Disjoint A C₀) (dbc : Disjoint B C₀) :
    bridge D (variation D d e T (A ∪ B)) A B ^ 2 ≤
      bridge D (rooted D d e T) B C₀ ^ 2 := by
  rw [variation]
  split
  next hp =>
    obtain ⟨x,_,hx⟩ := mem_image.mp hp
    have hs : B ⊆ T := by rw [ht]; exact subset_union_right.trans subset_union_left
    have he := rooted_closed D d hb hc hm hs hn
    rw [ht,flow_cut D _ A dac dbc] at he
    rw [bridge_swap D _ B A,← bridge_flow D _ dab.symm,union_comm B A,
      flow_sub,rooted_closed D d hb hx hm subset_union_right hn,← he,ht]
    exact le_of_eq (by ring)
  rw [bridge_zero,zero_pow (by decide : 2 ≠ 0)]
  exact sq_nonneg _

end Mott.Wind.Probe
