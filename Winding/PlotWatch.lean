module

public import Winding.PlotRelay
public import Winding.CertQuality

/-! # Tests on the same physical support in all periodic charts -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Plots
set_option synthInstance.maxSize 512

open BoxGrid Chime Atlas
variable {L H K p d n m N M R b a k₀ j C S : ℕ} {θ ε : ℝ}
variable {τ : Type} [NeZero L] {X Z x : Point} {i : Axis} {g : Garden H L}
  {s t δ : Site L} {ℓ : Layout H} {A : Point → Prop}

variable [NeZero K] [NeZero (3*H)] [NeZero p] [DecidableEq τ] [Fintype τ]
variable (B : Book τ L K n m p d) (garden : Garden H L) (off : Site L) (α : Stamp N M ≃ τ)
  {π : Reel p n m} (ha : B.Aligned π) (w : Point → τ → Chime (3*H))

variable {ζ : ℝ} {u₀ g₀ z₀ m₀ t₀ : ℕ} {rates loss : ℕ → ℝ} {copies : ℕ → ℕ}
  {v : ℕ → Point → τ → Chime (3*H)} {A₀ : ℕ → Point → Prop}



def openSite (ℓ : Layout H) (A E : Point → Prop) (X : Point) :=
  X ∈ ℓ.blocks ∧ ℓ.useful A X ∧ E X

def Watched (ℓ : Layout H) (i : Axis) (q : Site L → ℕ) :=
  ∀ a ≤ chartCount ℓ.b, ∃ A E, Tame ℓ A ∧ Tame ℓ E ∧ ∀ s,
    Safe H (12*ℓ.B) (openSite ℓ A E) (coords (s-sh L ℓ i a)) → q s = 1

def suppliedCharts (ℓ : Layout H) (i : Axis) (A₀ : ℕ → Point → Prop) :=
  allStocked ℓ i A₀ ∧ ∀ a ≤ chartCount ℓ.b, Tame ℓ (A₀ a)

theorem watch_chain (ho : Ordered B α) (hz : ℓ.zoned L)
    (hw : verified B garden α ℓ i R b k₀ j θ v A₀)
    (hs : suppliedCharts ℓ i A₀) (r : Fin p) {c : Toss B.Mark}
    (hc : verifiedRoot (tour B garden α ha ℓ i v) ℓ A₀ (rootPort N M r) (chartCount ℓ.b) c) :
    let D : Signal B := ⟨π,c,i,r,ha⟩
    Watched ℓ i (D.quality α ℓ D.wire) := by
  intro D a ha'
  let F := tour B garden α ha ℓ i v a
  let E := F.fitTest ℓ (ℓ.useful (A₀ a)) {rootPort N M r} c
  refine ⟨A₀ a,E,hs.2 a ha',hc a ha',fun s h => ?_⟩
  have hp : Signal.Checks B garden (sh L ℓ i a) α ha (v a) ℓ r c
      (fun X => ℓ.useful (A₀ a) X ∧ E X) :=
    ⟨fun X h => h.2.2 h.2.1 0,fun X h => (hw a X h.2.1).2⟩
  exact D.quality_one ho hz hp h

def surveyBand (ℓ : Layout H) (i : Axis) (r : Fin p) (c : Toss B.Mark) :=
  let D : Signal B := ⟨π,c,i,r,ha⟩
  Watched ℓ i (D.quality α ℓ D.wire)

def charge (ℓ : Layout H) (i : Axis) (u z : ℕ) (A₀ : ℕ → Point → Prop) :=
  2*lacks ℓ (212*u) (Wind.fine u) (A₀ 0) + ((chartCount ℓ.b:ℝ)+2)/z +
    flag (¬suppliedCharts ℓ i A₀)

theorem conditional_watch (h : Climb ℓ g₀ u₀ z₀ L)
    (e : Itinerary ℓ M C S t₀ m₀ u₀ ε ζ rates loss copies)
    (hu : Sheet ℓ N M R b k₀ j C S θ ε) (hz : ℓ.zoned L)
    (ho : StrictMono (fun i => B.cal.layer (α (finProdFinEquiv.symm i))))
    (i : Axis) (r : Fin p) (T : Toss B.Mark → Prop) :
    (fair B.Mark).law.eval (fun c => if T c then oneBox ζ (ℓ.area L (212*u₀)) r
      (B.chart.profile (0,0),Mott.turn (B.contacts.replace c π)) else 0) ≤
        (fair B.Mark).law.event (fun c => surveyBand B α ha ℓ i r c ∧ T c) +
        charge ℓ i u₀ z₀ (atFilm B garden α ℓ i hu) := by
  let E := atFilm B garden α ℓ i hu
  by_cases hs : suppliedCharts ℓ i E
  · have hx (a : ℕ) := screenAt B garden (sh L ℓ i a) α hu (A := E a) rfl
    choose v hv using hx
    have hw : verified B garden α ℓ i R b k₀ j θ v E := hv
    have hd := make_chain B garden α ha h e hu hz hw hs.1
    have hc := density_seed h hd (start_chain B garden α ha e hu hz ho hw) e.amount r T
    have hh := (fair B.Mark).law.event_mono (fun c _ =>
      And.imp_left (c := T c) (watch_chain B garden α ha ho hz hw hs r (c := c)))
    rw [charge,flag_zero (not_not.mpr hs),add_zero,← add_assoc]
    exact hc.trans (add_le_add (add_le_add hh le_rfl) le_rfl)
  rw [charge,flag_one hs]
  have ht : 0 ≤ lacks ℓ (212*u₀) (fine u₀) (E 0) := Weighted.event_nonneg _ _
  have hi : 0 ≤ ((chartCount ℓ.b:ℝ)+2)/z₀ := by positivity
  refine le_add_of_nonneg_of_le (Weighted.event_nonneg _ _) ?_
  refine le_trans ?_ (le_add_of_nonneg_left (add_nonneg (mul_nonneg zero_le_two ht) hi))
  refine Weighted.eval_upper _ (fair _).total fun c _ => ?_
  split
  · exact (Weighted.event_le _ _).trans_eq (unif_total _)
  exact zero_le_one

end Mott.Wind.Plots
