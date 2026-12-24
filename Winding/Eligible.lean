module

public import Winding.Coordinate

/-! # A common merging box for a cover by a bounded number of cycles -/

@[expose] public section
noncomputable section
open Classical Equiv Finset
namespace Mott.Wind
set_option synthInstance.maxSize 512

variable {S ι : Type} [Fintype S] {p : ℕ} [NeZero p] {E : Finset (Fin p)}
  {q : Tip S p} {k m : ℕ} {x y : S} {Z η α τ δ : ℝ}
  {Q : Weighted (Tip S p × ι)} {A B C : ι → Weighted S}
  {G : ℕ} {Y : Site G → ι → Weighted S}

def eligible (E : Finset (Fin p)) (q : Tip S p) (τ : ℝ) (U : Weighted S) :=
  E.filter fun a => τ ≤ U.eval (touched {a} q)

def deficit (q : Tip S p) (k : ℕ) (τ : ℝ) (U : Weighted S) (a : Fin p) :=
  if τ ≤ U.eval (touched {a} q) then (0:ℝ) else q.density k U

theorem deficit_unit (q : Tip S p) (k : ℕ) (τ : ℝ) {U : Weighted S} (hu : U.total = 1)
    (a : Fin p) : deficit q k τ U a ∈ Set.Icc (0:ℝ) 1 := by
  unfold deficit
  split
  · exact ⟨le_rfl,zero_le_one⟩
  exact ⟨q.density_pos _ _,q.density_le _ hu⟩

theorem entry_pos (q : Tip S p) (k : ℕ) (x : S) (a : Finset (Fin p)) :
    0 ≤ q.entry k x a := mul_nonneg (flag_nonneg _) (flag_nonneg _)

theorem singleton_entry (q : Tip S p) (k : ℕ) (x : S) (a : Fin p) :
    q.entry k x (orbit q.2 a) ≤ touched {a} q x := by
  by_cases he : orbit q.2 (resident q.1 x) = orbit q.2 a
  · have hs : q.2.SameCycle a (resident q.1 x) :=
      mem_orbit.mp (he ▸ orbit_self _ _)
    rw [Tip.entry,cycleAt,flag_one he,mul_one]
    exact flag_mono fun h => ⟨h.1,a,mem_singleton_self _,hs⟩
  rw [Tip.entry,cycleAt,flag_zero he,mul_zero]
  exact flag_nonneg _

theorem local_deficit (q : Tip S p) (hp : m ≤ k) (hz : 1 ≤ Z) (ht : 0 ≤ τ)
    (U : Weighted S) (a : Fin p) :
    deficit q k τ U a * q.vector k m Z U (orbit q.2 a) ≤ τ := by
  unfold deficit
  split
  · simpa only [zero_mul] using ht
  next hh =>
    rw [Tip.vector,← mul_assoc,mul_comm (q.density k U)]
    exact (mul_le_of_le_one_left (U.eval_nonneg (fun x _ => entry_pos _ _ _ _))
      (q.fraction_le hp (zero_lt_one.trans_le hz) U)).trans
      ((U.eval_mono fun x _ => singleton_entry q k x a).trans (le_of_not_ge hh))

theorem missed_charge (q : Tip S p) (k : ℕ) (τ : ℝ) {U : Weighted S} (hu : U.total = 1)
    (x : S) (E : Finset (Fin p)) :
    touched E q x - touched (eligible E q τ U) q x ≤
      (1 - q.density k U) + (1 - q.member k x) +
        ∑ a ∈ E, deficit q k τ U a * q.entry k x (orbit q.2 a) := by
  have hn (a : Fin p) : 0 ≤ deficit q k τ U a * q.entry k x (orbit q.2 a) :=
    mul_nonneg (deficit_unit q k τ hu a).1 (entry_pos _ _ _ _)
  have hd := q.density_le k hu
  have he := sum_nonneg (s := E) fun a _ => hn a
  have hm : q.member k x ≤ 1 := (flag_unit _).2
  by_cases hx : q.Seen x ∧ Live q.2 E (resident q.1 x)
  · rw [touched,flag_one hx]
    obtain ⟨a,ha,hs⟩ := hx.2
    by_cases hi : τ ≤ U.eval (touched {a} q)
    · have hy : q.Seen x ∧ Live q.2 (eligible E q τ U) (resident q.1 x) :=
        ⟨hx.1,a,mem_filter.mpr ⟨ha,hi⟩,hs⟩
      rw [touched,flag_one hy]
      linarith
    have hb := single_le_sum (f := fun a => deficit q k τ U a * q.entry k x (orbit q.2 a))
      (fun a _ => hn a) ha
    rw [deficit,ite_eq_right hi,Tip.entry,cycleAt,flag_one (orbit_eq hs).symm,mul_one] at hb
    have ht : 0 ≤ touched (eligible E q τ U) q x := flag_nonneg _
    nlinarith only [hb,ht,mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hm)]
  rw [touched,flag_zero hx]
  have ht : 0 ≤ touched (eligible E q τ U) q x := flag_nonneg _
  linarith

theorem missing_mass (q : Tip S p) (k m : ℕ) (hz : 1 ≤ Z) (τ : ℝ)
    {U V : Weighted S} (hu : U.total = 1) (hv : V.total = 1) (E : Finset (Fin p)) :
    V.eval (touched E q) - V.eval (touched (eligible E q τ U) q) ≤
      (1 - q.density k U) + (1 - q.density k V) +
        ∑ a ∈ E, deficit q k τ U a * q.vector k m Z V (orbit q.2 a) := by
  have hh := V.eval_mono fun x _ => missed_charge q k τ hu x E
  rw [V.eval_sub,V.eval_add,V.eval_add,V.const_eval hv,V.eval_sub,
    V.const_eval hv,V.eval_sum] at hh
  refine hh.trans (add_le_add le_rfl (sum_le_sum fun a _ => ?_))
  rw [V.eval_mul,Tip.vector]
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left
    (V.eval_nonneg fun _ _ => entry_pos _ _ _ _)
    ((one_le_inv₀ (q.denom_pos m (zero_lt_one.trans_le hz) V)).mpr (q.denom_le m hz hv)))
    (deficit_unit q k τ hu a).1

end Mott.Wind
