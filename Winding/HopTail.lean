module

public import Winding.Direct
public import Winding.SmallTraffic
public import Mott.Charge

/-! # An exponential moment for real hops on the continuous-time probability space

Counting every letter of a uniformized word would charge its diagonal
letters even at r close to zero. Only real hops change the rate here.
-/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
open scoped Topology
namespace Mott.Wind
open Spec
set_option synthInstance.maxSize 512

variable {N L n : ℕ} {r B β U t a d s C K b q : ℝ}

theorem weight_hop_scale (q r B : ℝ) (x : Named L) (w : Word L n) :
    weight (q*r) B x w = weight r B x w * q^hops w := by
  induction n generalizing x with
  | zero => simp [hops]
  | succ n ih =>
    obtain ⟨⟨e,v⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (n+1) => Event L)).surjective w
    simp only [Fin.consEquiv_apply,weight_cons,ih]
    cases e with
    | none =>
      simp only [hops,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,Option.isSome_none,
        Bool.false_eq_true,↓reduceIte,zero_add,rate,Option.elim_none,mul_assoc]
    | some p =>
      simp only [hops,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,Option.isSome_some,
        ↓reduceIte,pow_add,pow_one,rate,Option.elim_some]
      split <;> ring

theorem hop_generating (L : ℕ) (hr : 0 ≤ r) (hb : 0 ≤ B) (hq : 0 ≤ q) :
    HasSum (fun z : Sample L => density r B z * q^hops z.2.2.2)
      (Z L (q*r) B / Z L r B) := by
  have hd := Z_pos L (mul_nonneg hq hr) hb
  have he : (fun z : Sample L => density r B z * q^hops z.2.2.2) =
      fun z : Sample L => density (q*r) B z * (Z L (q*r) B / Z L r B) := by
    funext z
    rw [density,density,mass,mass,raw,raw,weight_hop_scale]
    split
    · rw [← div_div,← div_div]
      field_simp
    simp
  rw [he]
  simpa only [one_mul] using
    (probability L (mul_nonneg hq hr) hb).mul_right (Z L (q*r) B / Z L r B)

open Economy

theorem unit_floor (hl : 3 ≤ L) (hr : 0 ≤ r) (hb : 0 ≤ B) : 1 ≤ Z L r B := by
  have hm := mesh_partition (by omega : 0 < L) 1 r 0 B
  rw [Nat.cast_one,one_mul] at hm
  apply ge_of_tendsto hm
  filter_upwards with n
  rw [cubicMesh,mesh,pow_one]
  exact slot_floor (site_card L).symm (cubic_positive hr) (by positivity) 0 _

theorem partition_ceiling (hl : 3 ≤ L) (hr : 0 < r) (hs : 512*r ≤ 1) (hb : 0 < B) :
    Z L (speed r) B ≤ Real.exp (2*((L^3:ℕ):ℝ)+B*driftCap L r) := by
  have hm := mesh_partition (by omega : 0 < L) 1 (speed r) 0 B
  rw [Nat.cast_one,one_mul] at hm
  have ht : Tendsto (fun n : ℕ => 2*B/n) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop,?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact Set.mem_Ioi.mpr (by positivity)
  apply le_of_tendsto hm
  filter_upwards [eventually_gt_atTop 0,ht.eventually (light_right (by omega : 2 ≤ L) hr hs)]
    with n hn ht'
  have hu := tilted_trace (by positivity) hr ht' n
  rw [show 2*B/n/2 = B/n by ring,
    show (n:ℝ) * (2*B/n*driftCap L r/2) = B*driftCap L r by field_simp] at hu
  rw [cubicMesh,mesh,pow_one]
  exact hu

def hopRate (s : ℝ) := 2+10000*s

theorem hop_moment (hl : 3 ≤ L) (hr : 0 < r) (hs : 512*r ≤ 1) (ht : 0 < s) :
    ∃ F : ℝ, HasSum (fun z : Sample L => density r (beta s r) z *
      (2*Real.exp 1)^hops z.2.2.2) F ∧ F ≤ Real.exp (hopRate s * L^3) := by
  have hb := beta_pos ht hr
  refine ⟨_,hop_generating L hr.le hb.le (by positivity),?_⟩
  refine (div_le_self (Z_pos L (by positivity) hb.le).le (unit_floor hl hr.le hb.le)).trans ?_
  have hu := partition_ceiling hl hr hs hb
  refine hu.trans_eq (congrArg Real.exp ?_)
  unfold hopRate driftCap beta
  push_cast
  field_simp
  ring

end Mott.Wind
