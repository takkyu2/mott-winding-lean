module

public import Mott.PoorAverage

/-! # Disintegrating an observable of the real cut law into the common fair circuit -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

set_option synthInstance.maxSize 512
variable {τ : Type} {p d K : ℕ} [NeZero K]

open BoxGrid Chime
variable {H N M R b a k₀ j C S : ℕ} {θ ε : ℝ}
variable [NeZero L] [NeZero (3*H)] [NeZero p] [DecidableEq τ]

open Atlas
variable {r h w : ℝ} {ℓ : Layout H}

namespace Atlas

def Applies (ℓ : Layout H) (N M C S : ℕ) (ε : ℝ) (f : Tip (Site L) p → ℝ)
    (g : (Point → Prop) → ℝ) (A : Point → Prop) :=
  ∀ {ι : Type} [DecidableEq ι] [Fintype ι] {F : Atlas ι p N M H}
    {u : Occ (Site L) p} {σ : Toss ι → Wiring p},
    F.Realization ℓ A u σ C S ε → (fair ι).law.eval (fun c => f (u,σ c)) ≤ g A

end Atlas

open Atlas
variable {f : Tip (Site L) p → ℝ} {g : (Point → Prop) → ℝ} {A : Point → Prop}
variable {α : Stamp N M ≃ τ} [Fintype τ]

namespace Book

omit [NeZero L] [NeZero p] [DecidableEq τ] [Fintype τ] in
theorem observable (B : Book τ L K n m p d) (f : Tip (Site L) p → ℝ) (π : Reel p n m) :
    expandTip f (initial B.z) (turn π) = f (B.chart.profile (0,0),turn π) := by
  have he : initial B.z = (B.chart.profile (0,0)).val := B.chart.source (0,0)
  rw [he,expandTip,dite_eq_left (B.chart.profile (0,0)).2]
  rfl

theorem conditional (B : Book τ L K n m p d) (garden : Garden H L)
    (ho : StrictMono (fun i => B.cal.layer (α (finProdFinEquiv.symm i))))
    (hu : Sheet ℓ N M R b k₀ j C S θ ε)
    (hz : ℓ.zoned L) (hc : Costs ℓ M C S ε)
    (hA : A = ℓ.tested garden B.cal B.two B.large (hu.plan.run α) θ B.bag)
    (ha : Applies ℓ N M C S ε f g A) :
    (spool B.slots B.z).eval (fun π => expandTip f (initial B.z) (turn π)) ≤ g A := by
  rw [← B.align_law,← Weighted.positive_eval]
  refine Weighted.eval_upper _ (by rw [Weighted.positive_total,spool_total]) ?_
  intro π hπ
  have ht := B.aligned (B.chart.follows_of_ne (mem_filter.mp hπ).2)
  obtain ⟨F,hF⟩ := B.realization garden α ht ho hu hz hc hA
  simp only [B.observable]
  exact ha hF

end Book

def registerFilm (cal : Calendar τ m d) (hk : 2 ≤ K) (hL : 3 ≤ L) (hp : p ≤ K)
    {z : Film (Site L) K n m} {t : ℝ}
    (hz : canonW p (cubicRates L r) h t z ≠ 0) : Book τ L K n m p d :=
  let hc := canon_of_ne hz
  have hw : closedW (cubicRates L r) h t z ≠ 0 := by
    rw [canonW,ite_eq_left hc.1] at hz
    exact hz
  ⟨hL,hk,hp,z,hc.2,film_routed (supported_traffic _) hw,
    (decompose (supported_traffic _) (traffic_diag (by omega) _) hw (subset_univ _)).1,
    hc.2.chart hp hc.1,cal⟩

namespace MeshLaw

variable (P : MeshLaw p ((n+1)*(m+1)) (cubicRates L r) h (w/((n+1:ℕ):ℝ)))

def histories (K : ℕ) := (fixedLaw K n m p h P.rate P.positive.le).unit

omit [NeZero K] [NeZero L] [NeZero p] in
theorem law_eval (hp : p ≤ K) (f : Tip (Site L) p → ℝ) :
    P.law.eval f = (P.histories K).eval (fun z =>
      (spool hp z).eval fun π => expandTip f (initial z) (turn π)) := by
  have hn : ∀ x y, 0 ≤ mesh p (m+1) (n+1) h w (cubicRates L r) x y := by
    rw [mesh,← pow_mul]; exact P.pos _
  have he := actual_tips hp n m h w P.rate P.positive.le hn f
  rw [actual,Weighted.joint_eval] at he
  simp only [Weighted.positive_eval,mesh,← pow_mul] at he
  exact he.symm

theorem conditional (cal : Calendar τ m d) (hk : 2 ≤ K) (hL : 3 ≤ L) (hp : p ≤ K)
    (garden : Garden H L)
    (ho : StrictMono (fun i => cal.layer (α (finProdFinEquiv.symm i))))
    (hu : Sheet ℓ N M R b k₀ j C S θ ε)
    (hz : ℓ.zoned L) (hc : Costs ℓ M C S ε)
    (ha : ∀ A, Applies ℓ N M C S ε f g A) :
    P.law.eval f ≤ (P.histories K).eval (fun z =>
      g (ℓ.tested garden cal hk hL (hu.plan.run α) θ (pieces (cubicGraph L) z))) := by
  rw [P.law_eval hp]
  refine (P.histories K).eval_mono fun z hz' => ?_
  have hw : canonW p (cubicRates L r) h (w/((n+1:ℕ):ℝ)) z ≠ 0 := (mem_filter.mp hz').2
  exact (registerFilm cal hk hL hp hw).conditional garden (α := α) ho hu hz hc rfl (ha _)

end MeshLaw
end Mott
