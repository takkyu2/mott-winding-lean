module

public import Winding.Adjoint
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Solution of the forward equation on each realizable loop -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind

variable {α : Type} [Fintype α] {f g : Perm α} {x y z e u v : α}
  {A B S : Finset α} {q d : α → ℝ}
variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : Switches ι α)
  {i : ι} {c : Toss ι}

def anchored (B : Finset α) : (α → ℝ) →ₗ[ℝ] (α → ℝ) where
  toFun p x := p x - kernelAverage D B p x + ∑ z ∈ B, p z
  map_add' p r := by
    funext x
    simp only [Pi.add_apply,kernelAverage,mul_add,sum_add_distrib]
    ring
  map_smul' u p := by
    funext x
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,kernelAverage,
      mul_left_comm _ u,← mul_sum]
    ring

omit [Fintype α] in
theorem anchored_sum (hc : closes D B c) (p : α → ℝ) :
    ∑ x ∈ B, anchored D B p x = B.card * ∑ x ∈ B, p x := by
  change ∑ x ∈ B, (p x - kernelAverage D B p x + ∑ z ∈ B, p z) = _
  rw [sum_add_distrib,sum_sub_distrib,kernelAverage_sum D hc,sub_self,zero_add,sum_const,nsmul_eq_mul]

theorem anchored_center (hc : loop (D.run c) e = B)
    (hq : ∑ z ∈ B, q z = 0) {p : α → ℝ} (hp : anchored D B p = q) :
    ∑ z ∈ B, p z = 0 ∧ ∀ x, p x - kernelAverage D B p x = q x := by
  have hi : B ∈ loops (D.run c) := hc ▸ listed _ _
  have ht : closes D B c := fun x hx => (loop_closed hi x).mpr hx
  have hn : 0 < (B.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨e,hc ▸ own _ _⟩)
  have hs : ∑ x ∈ B, p x = 0 := by
    apply (mul_eq_zero.mp _).resolve_left hn.ne'
    rw [← anchored_sum D ht,hp,hq]
  refine ⟨hs,fun x => ?_⟩
  have hh : p x - kernelAverage D B p x + ∑ z ∈ B, p z = q x := congrFun hp x
  rwa [hs,add_zero] at hh

theorem harmonic_zero (hb : D.Built) (hc : loop (D.run c) e = B)
    {p : α → ℝ} (hp : ∑ x ∈ B, p x = 0)
    (hh : ∀ x ∈ B, p x - kernelAverage D B p x = 0) : ∀ x ∈ B, p x = 0 := by
  have h : ∑ x ∈ B, p x * p x = 0 := by
    rw [← adjoint_identity D hb hc hp p]
    exact sum_eq_zero fun x hx => by rw [hh x hx,mul_zero]
  intro x hx
  have ht := (sum_eq_zero_iff_of_nonneg (fun z _ => mul_self_nonneg (p z))).mp h x hx
  exact mul_self_eq_zero.mp ht

theorem forward_solution (hb : D.Built) (hc : loop (D.run c) e = B)
    (hq : ∑ z ∈ B, q z = 0) :
    ∃ p : α → ℝ, (∑ x ∈ B, p x = 0) ∧ ∀ x ∈ B, p x - kernelAverage D B p x = q x := by
  have hinj : Function.Injective (anchored D B) := by
    refine (injective_iff_map_eq_zero _).mpr fun p hp => ?_
    obtain ⟨hs,he⟩ := anchored_center D hc (q := 0) (by simp) hp
    have hz := harmonic_zero D hb hc hs (fun x _ => he x)
    funext x
    have h : kernelAverage D B p x = 0 := sum_eq_zero fun y hy => by rw [hz y hy,mul_zero]
    simpa only [h,sub_zero] using he x
  obtain ⟨p,hp⟩ := LinearMap.injective_iff_surjective.mp hinj q
  obtain ⟨hs,he⟩ := anchored_center D hc hq hp
  exact ⟨p,hs,fun x _ => he x⟩

/-- Uniqueness on B up to a constant, without an aperiodicity hypothesis. -/
theorem forward_unique (hb : D.Built) (hc : loop (D.run c) e = B)
    {p r : α → ℝ} (hp : ∀ x ∈ B, p x - kernelAverage D B p x = q x)
    (hr : ∀ x ∈ B, r x - kernelAverage D B r x = q x) :
    ∃ k : ℝ, ∀ x ∈ B, p x - r x = k := by
  have hi : B ∈ loops (D.run c) := hc ▸ listed _ _
  have ht : closes D B c := fun x hx => (loop_closed hi x).mpr hx
  have hn : 0 < (B.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨e,hc ▸ own _ _⟩)
  let k := (∑ z ∈ B, (p z - r z)) / B.card
  let v := fun z => p z - r z - k
  have hs : ∑ x ∈ B, v x = 0 := by
    unfold v
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
    unfold k
    rw [mul_div_cancel₀ _ hn.ne',sub_self]
  have he : ∀ x ∈ B, v x - kernelAverage D B v x = 0 := by
    intro x hx
    have hh : kernelAverage D B v x = kernelAverage D B p x - kernelAverage D B r x - k := by
      simp only [kernelAverage,v,mul_sub,sum_sub_distrib]
      rw [← sum_mul,(conditional_kernel D ht).2.1 x hx,one_mul]
    rw [hh]
    unfold v
    linarith only [hp x hx,hr x hx]
  exact ⟨k,fun x hx => sub_eq_zero.mp (harmonic_zero D hb hc hs he x hx)⟩

end Mott.Wind
