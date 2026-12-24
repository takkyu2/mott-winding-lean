module

public import Mott.TripFilm
public import Mott.Thin
public import Mathlib.Order.Interval.Finset.Nat

/-! # The exact action of a single out-and-back hop -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {S : Type} [Fintype S] [DecidableEq S] {K n m : ℕ} {z : Film S K n m}

variable {L : ℕ}

theorem edge_step_unique (hL : 3 ≤ L) {e f : Edge L} (hs : src e = src f)
    (ht : dst e = dst f) (i : Axis) : step e i = step f i := by
  have he := edge_lift e i
  have hf := edge_lift f i
  rw [hs,ht] at he
  have ha : (L:ℤ) * (across e i - across f i) = step e i - step f i := by
    rw [mul_sub]; omega
  have hb (g : Edge L) : -1 ≤ step g i ∧ step g i ≤ 1 := by
    unfold step; split_ifs <;> decide
  have h₀ := hb e
  have h₁ := hb f
  rcases lt_trichotomy (across e i - across f i) 0 with h|h|h
  · have hh := mul_le_mul_of_nonneg_left (show across e i - across f i ≤ -1 by omega)
      (Nat.cast_nonneg (α := ℤ) L)
    rw [ha,mul_neg_one] at hh; omega
  · rw [h,mul_zero] at ha; omega
  · have hh := mul_le_mul_of_nonneg_left (show 1 ≤ across e i - across f i by omega)
      (Nat.cast_nonneg (α := ℤ) L)
    rw [ha,mul_one] at hh; omega

theorem edge_unique (hL : 3 ≤ L) {e f : Edge L} (hs : src e = src f)
    (ht : dst e = dst f) : e = f := by
  have he := edge_step_unique hL hs ht e.2.1
  apply src_dir hs
  apply Prod.ext
  · by_contra hn
    simp only [step,Ne.symm hn,ite_true,ite_false] at he
    split at he <;> contradiction
  · unfold step at he
    split_ifs at he <;> grind

theorem edge_rate (hL : 3 ≤ L) (r : ℝ) (e : Edge L) :
    cubicRates L r (src e) (dst e) = r := by
  simp only [cubicRates,traffic,Matrix.sum_apply,Matrix.single_apply]
  rw [sum_eq_single_of_mem e (mem_univ _),ite_eq_left ⟨rfl,rfl⟩]
  exact fun f _ hn => ite_eq_right fun h => hn (edge_unique hL h.1 h.2)

namespace Trip
variable {P : Trip S n m}

def duration (P : Trip S n m) := serial P.b - serial P.a

omit [Fintype S] [DecidableEq S] in
theorem duration_eq (P : Trip S n m) :
    (univ.filter P.inside).card = P.duration := by
  have he : (univ.filter P.inside).image serial = Ioc (serial P.a) (serial P.b) := by
    ext k
    rw [mem_image,mem_Ioc]
    constructor
    · rintro ⟨a,ha,rfl⟩; exact (mem_filter.mp ha).2
    intro hk
    have hl : k < (m+1)*(n+1) := hk.2.trans_lt (finProdFinEquiv P.b).isLt
    obtain ⟨t,ht⟩ := finProdFinEquiv.surjective (⟨k,hl⟩ : Fin ((m+1)*(n+1)))
    have ht' : serial t = k := congrArg Fin.val ht
    exact ⟨t,mem_filter.mpr ⟨mem_univ _,by unfold inside; rw [ht']; exact hk⟩,ht'⟩
  rw [← card_image_of_injective _ serial_injective,he,Nat.card_Ioc]; rfl

theorem atom_cost (hd : P.x ≠ P.y) (t : Stamp n m) (h : ℝ) :
    ∑ v, atom h (P.count t v) = if P.inside t then 1 else 0 := by
  by_cases ht : P.inside t
  · have hs : ({P.x,P.y} : Finset S) ⊆ univ := subset_univ _
    rw [← sum_subset hs (fun v _ hv => ?_),sum_pair hd]
    · simp [count,ht,hd,atom]
      ring
    simp only [mem_insert,mem_singleton,not_or] at hv
    simp [count,ht,Ne.symm hv.1,Ne.symm hv.2]
  simp [count,ht]

theorem Fits.energy (hz : P.Fits z) (hp : P.Valid) (h : ℝ) :
    inputEnergy h z = P.duration := by
  simp only [inputEnergy,hz.input_at hp.diff hp.order,atom_cost hp.diff]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,duration_eq]

theorem Fits.action (hz : P.Fits z) (hp : P.Valid) {B : Matrix S S ℝ}
    (hb : ∀ x, B x x = 0) (h t : ℝ) :
    closedW B h t z = Real.exp (-t * P.duration) *
      (t * B P.x P.y * (t * B P.y P.x)) := by
  rw [scheduled_weight hb _ _ hz.1,hz.energy hp,hz.2.2,marks,prod_pair (first_ne hp.diff)]
  rfl

variable {R : Trip (Site L) n m} {u : Film (Site L) K n m}

theorem Fits.neighbor (hu : R.Fits u) (hp : R.Valid) (hL : 3 ≤ L)
    {r w h : ℝ} (he : localRate r w h u ≠ 0) :
    ∃ e : Edge L, src e = R.x ∧ dst e = R.y := by
  have hr : cubicRates L r R.x R.y ≠ 0 := by
    intro hn
    apply he
    rw [localRate,hu.action (B := cubicRates L r) hp (traffic_diag (by omega) _) _ _,hn]
    ring
  have hg := supported_traffic (L := L) (fun _ => r) R.x R.y hr
  obtain ⟨e,h₀,h₁⟩ := mem_image.mp ((mem_insert.mp hg).resolve_left hp.diff.symm)
  exact ⟨e,(mem_filter.mp h₀).2,h₁⟩

def price (r t : ℝ) (d : ℕ) := Real.exp (-t * d) * (t*r)^2

theorem Fits.cubic_price (hu : R.Fits u) (hp : R.Valid) (hL : 3 ≤ L)
    {e : Edge L} (hs : src e = R.x) (ht : dst e = R.y) (r h t : ℝ) :
    closedW (cubicRates L r) h t u = price r t R.duration := by
  have he : cubicRates L r R.x R.y = r := by rw [← hs,← ht,edge_rate hL]
  have hf : cubicRates L r R.y R.x = r := by
    rw [← hs,← ht,← (reverse_edge e 0).1,← (reverse_edge e 0).2.1,edge_rate hL]
  rw [hu.action (B := cubicRates L r) hp (traffic_diag (by omega) _) _ _,he,hf,price,sq]

end Trip
end Mott
