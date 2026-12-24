module

public import Mott.Poor
public import Mott.Fast

/-! # Conditional density estimate at any specified relative subcube -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

open BoxGrid Chime
open scoped Fin.NatCast
variable {ι : Type} [DecidableEq ι] {p N M H B R W a d b K S : ℕ}
  {x y X Z : Point} {z v : Port p N M} {i : Fin (M+1)}
  {T E₀ P : Finset (Port p N M)} {c : Toss ι} {Y : Survey (Port p N M)}

namespace Atlas
variable {F : Atlas ι p N M H} {A : Point → Prop}

variable {ℓ : Layout H} [Fintype ι] [NeZero L] [NeZero p]
  {ε : ℝ} {C : ℕ} {u : Occ (Site L) p} {σ : Toss ι → Wiring p} {s : Site L}
variable {l t j : ℕ}

theorem Layout.zoned.missed (hz : ℓ.zoned L) (hl : l ≤ ℓ.d) (hk : k ≤ l)
    (v : ℓ.Offset l k) (A : Point → Prop) :
    (unif (ℓ.Index l)).eval (fun i => flag (¬ℓ.held A k (ℓ.sub l k i v))) ≤
      ℓ.factor l k * ℓ.vacancy A k := by
  rw [vacancy,← hz.parent_eval (hk.trans hl)]
  refine le_trans ?_ (amplify L hl hk v (fun _ => flag_nonneg _))
  refine (unif _).eval_mono fun i _ => le_of_eq ?_
  rw [small,boxLaw,Weighted.push_eval,← (unif (Site (ℓ.sideAt k))).const_eval
    (unif_total _) (flag (¬ℓ.held A k (ℓ.sub l k i v)))]
  refine (unif _).eval_congr fun w _ => ?_
  rw [inside,hz.unwrap (root_plot hl i (sub_mem hk i v w)),parent_child]

theorem Realization.poorly (h : F.Realization ℓ A u σ C S ε)
    (hl : l ≤ ℓ.d) (hk : k ≤ l) (hn : k ≤ ℓ.n)
    {Z : ℝ} (hz : 0 < Z) (hu : 2*((H:ℝ)^3*2^k) ≤ Z)
    (v : ℓ.Offset l k) (t : ℕ) :
    (fair ι).law.eval (fun c => (unif (ℓ.Index l)).eval fun i =>
      Tip.poor (u,σ c) t Z (ℓ.small L l k v i)) ≤
      ℓ.factor l k * ℓ.vacancy A k + ((ℓ.b:ℝ)^6*ε)^(2^k) +
      Z * (ℓ.factor l k * (rush ℓ N M t / ℓ.space)) := by
  rw [Weighted.eval_swap]
  refine ((unif (ℓ.Index l)).eval_mono fun i _ =>
    h.poor_mean hn hz hu (ℓ.sub l k i v) t).trans ?_
  rw [Weighted.eval_add,Weighted.eval_add,Weighted.const_eval _ (unif_total _),
    Weighted.eval_mul,Weighted.eval_swap (unif (ℓ.Index l)) (fair ι).law]
  refine add_le_add (add_le_add_left (h.zone.missed hl hk v A) _) ?_
  exact mul_le_mul_of_nonneg_left ((fair ι).law.eval_upper (fair ι).total
    (fun c _ => F.toll_small h.zone A u t c hl hk v)) hz.le

end Atlas
end Mott
