module

public import Winding.PinQuantile

/-! # A single switch producing a cycle above two thresholds -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Pinned
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] {f g : Perm α} {x y z : α} {P B : Finset α} (q : α → ℝ)
open Probe
variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : Switches ι α) (h : ι → ℝ)
variable {i : ι} {c : Toss ι}
variable {K u H v z δ : ℝ} {ρ : α → ℝ}

def simultaneous (ρ q : α → ℝ) (δ v : ℝ) (f : Perm α) :=
  ∃ A ∈ loops f, δ ≤ netCharge ρ A ∧ v ≤ netCharge q A ^ 2

theorem large_daughter (ht : Twin f univ x)
    (hρ : 2*δ ≤ netCharge ρ univ) (hq : netCharge q univ ^ 2 < v)
    (hy : 4*v ≤ netCharge q (univ \ loop f x) ^ 2) :
    simultaneous ρ q δ v f := by
  have hm := net_union ρ (A := loop f x) (B := univ \ loop f x) disjoint_sdiff_self_right
  have hg := net_union q (A := loop f x) (B := univ \ loop f x) disjoint_sdiff_self_right
  rw [union_sdiff_of_subset ht.1] at hm hg
  rw [hg] at hq
  by_cases hb : δ ≤ netCharge ρ (univ \ loop f x)
  · exact ⟨_,ht.2,hb,by linarith only [hq,hy,sq_nonneg (netCharge q (univ \ loop f x))]⟩
  refine ⟨loop f x,listed _ _,by linarith only [hm,hρ,hb],?_⟩
  linarith only [hq,hy,sq_nonneg (2*netCharge q (loop f x) + netCharge q (univ \ loop f x))]

theorem spike_le (hb : D.Built) (hc : loop (D.run c) (D.left i) = univ)
    (hρ : 2*δ ≤ netCharge ρ univ) (hq : netCharge q univ ^ 2 < v) (hv : 4*v ≤ u*H) :
    twins D univ (D.left i) (spike (signed D univ (rooted D q (D.left i) univ))
      (D.right i) u H) ≤
    (fair ι).law.event (fun a => simultaneous ρ q δ v (D.run a)) := by
  rw [twins,Weighted.event_flag]
  refine Weighted.eval_mono _ fun a _ => ?_
  split
  next ht =>
    rw [spike,cutFlag]
    by_cases hx : D.right i ∈ off D univ (D.left i) a
    · rw [flag_one hx,one_mul,netCharge,signed_sum,off,
        rooted_closed D q hb hc ht.2 sdiff_subset (fun he => (mem_sdiff.mp he).2 (own _ _))]
      exact flag_mono fun hh => large_daughter q ht hρ hq (hv.trans hh)
    rw [flag_zero hx,zero_mul]
    exact flag_nonneg _
  exact flag_nonneg _

theorem gate_probability (hb : D.Built) (hc : loop (D.run c) (D.left i) = univ)
    (hK : 0 < K) (hk : ∀ x y, resistance D univ (D.left i) x y ≤ K)
    (ht : halfNorm D (rooted D q (D.left i) univ) univ = H) (hH : 0 < H) (hu : 0 < u)
    (hl : 4*u*H * chance D univ (D.left i) ≤ exposed D (rooted D q (D.left i) univ) i)
    (hρ : 2*δ ≤ netCharge ρ univ) (hδ : 0 ≤ δ) (hv : 4*v ≤ u*H) :
    min 1 (u^2/(6*K)) * chance D univ (D.left i) ≤
      (fair ι).law.event (fun a => simultaneous ρ q δ v (D.run a)) := by
  by_cases hq : netCharge q univ ^ 2 < v
  · have he := spike_mass D _ hb hc hK (fun x y _ _ => hk x y) ht hH hu hl
    refine le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (chance_pos D hc).le)
      (le_trans ?_ (spike_le q D hb hc hρ hq hv))
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm _ (6*K)]
    exact he
  refine le_trans (mul_le_of_le_one_left (chance_pos D hc).le (min_le_left _ _)) ?_
  rw [chance,Weighted.event_flag,Weighted.event_flag]
  exact Weighted.eval_mono _ fun a _ => flag_mono fun h =>
    ⟨univ,h ▸ listed _ _,by linarith only [hρ,hδ],le_of_not_gt hq⟩

end Mott.Wind.Pinned
