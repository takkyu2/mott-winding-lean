module

public import Winding.ClassCycle
public import Winding.RootAverage
public import Winding.Projected

/-! # The fair circuit estimate on the physical canonical histories -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
open scoped Topology
namespace Mott.Wind
set_option synthInstance.maxSize 512

variable {τ : Type} {L K n m p d : ℕ} {s r h w : ℝ}

theorem class_shift (g : Wiring (L^3) → ℝ) (hp : L^3 ≤ K) (n m : ℕ) (h k : ℝ) (hr : 0 ≤ r) (hw : 0 ≤ w)
    (i : Axis) :
    classMesh L K g hp n m h hr hw i = classMesh L K g hp n m k hr hw i := by
  have hs : ∀ z : Film (Site L) K n m,
      canonW (L^3) (cubicRates L r) h (w/((n+1:ℕ):ℝ)) z =
      canonW (L^3) (cubicRates L r) k (w/((n+1:ℕ):ℝ)) z :=
    canon_shift (site_card L).symm _ _ _ _
  simp only [classMesh,actual_eval]
  simp only [Weighted.eval,Weighted.total,fixedLaw,hs]

theorem meshI_shift (hp : L^3 ≤ K) (n m : ℕ) (h k : ℝ) (hr : 0 ≤ r) (hw : 0 ≤ w)
    (i : Axis) :
    meshI L K hp n m h hr hw i = meshI L K hp n m k hr hw i := by
  simpa only [classMesh,meshI,one_mul] using
    class_shift (fun _ => 1) hp n m h k hr hw i

variable [NeZero K] (B : Book τ L K n m p d)

theorem filmD_site (δ : Site L → Site L → ℝ) (x : Port p n m) :
    filmD B.slots δ B.z x = δ (B.chart.site x) (B.chart.dest x) := by
  rw [filmD,← B.chart.showDraw x.1,legValue_seat]
  rfl

variable [NeZero p] [Fintype τ] [DecidableEq τ]

def current (i : Axis) (e : Port p n m) (π : Reel p n m) (c : Toss B.Mark) :=
  markedEnergy (B.contacts.circuit π) (filmD B.slots (seam i) B.z) e c

theorem circuit_bound (i : Axis) (e : Port p n m) (π : Reel p n m) :
    (fair B.Mark).law.eval (current B i e π) ≤
      2 * (fair B.Mark).law.eval (fun c =>
        self (filmD B.slots (seam i) B.z) (dial (B.contacts.replace c π))) := by
  have hd : (B.contacts.circuit π).Built := B.contacts.built _
  unfold current
  simp_rw [← B.contacts.circuit_run]
  exact marked_bound (B.contacts.circuit π) hd e (filmD B.slots (seam i) B.z)

theorem giant_circuit {ξ : ℝ} (hx : 0 ≤ ξ) (i : Axis) (a : Fin p) (π : Reel p n m) :
    (fair B.Mark).law.eval (fun c =>
      if 2*ξ*p < ((orbit (Mott.turn (B.contacts.replace c π)) a).card:ℝ)
      then current B i (sectionAt (0,0) a) π c else 0) ≤
      2 * (fair B.Mark).law.eval (fun c =>
        giantFlag ξ (Mott.turn (B.contacts.replace c π)) *
          self (filmD B.slots (seam i) B.z) (dial (B.contacts.replace c π))) := by
  simp_rw [← B.contacts.circuit_run]
  exact section_energy (B.contacts.circuit π) (B.contacts.built _) a
    (filmD B.slots (seam i) B.z) (fun c => Mott.turn (B.contacts.replace c π))
    (fun c => B.contacts.at_section c π) hx

def conditionalCurrent (i : Axis) (e : Port p n m) :=
  (spool B.slots B.z).eval (fun π =>
    (fair B.Mark).law.eval (current B i e (B.straight π)))

theorem current_bound (i : Axis) (e : Port p n m) :
    conditionalCurrent B i e ≤ 2 * (spool B.slots B.z).eval
      (fun π => self (filmD B.slots (seam i) B.z) (dial π)) := by
  rw [← B.align_law,← Weighted.eval_mul]
  exact Weighted.eval_mono _ fun π _ => circuit_bound B i e _

variable [NeZero L]

def meshCurrent (cal : Calendar τ m d) (hL : 3 ≤ L) (hk : 2 ≤ K) (hp : L^3 ≤ K)
    (P : MeshLaw (L^3) ((n+1)*(m+1)) (cubicRates L r) h (w/((n+1:ℕ):ℝ)))
    (i : Axis) (e : Port (L^3) n m) :=
  (P.histories K).eval fun z =>
    if hz : canonW (L^3) (cubicRates L r) h (w/((n+1:ℕ):ℝ)) z ≠ 0 then
      conditionalCurrent (registerFilm cal hk hL hp hz) i e
    else 0

theorem mesh_current_le (cal : Calendar τ m d) (hL : 3 ≤ L) (hk : 2 ≤ K) (hp : L^3 ≤ K)
    (P : MeshLaw (L^3) ((n+1)*(m+1)) (cubicRates L r) h (w/((n+1:ℕ):ℝ)))
    (hr : 0 ≤ r) (hw : 0 ≤ w) (i : Axis) (e : Port (L^3) n m) :
    meshCurrent cal hL hk hp P i e ≤ 2 * meshI L K hp n m 0 hr hw i := by
  rw [meshI_shift hp n m 0 h,meshI,actual,Weighted.joint_eval,← Weighted.eval_mul]
  refine (P.histories K).eval_mono fun z hz => ?_
  have ht : canonW (L^3) (cubicRates L r) h (w/((n+1:ℕ):ℝ)) z ≠ 0 := (mem_filter.mp hz).2
  rw [dite_eq_left ht,Weighted.positive_eval]
  exact current_bound (registerFilm cal hk hL hp ht) i e

/-- No dependence of the desired bound on the refinement parameter,
the artificial chemical potential, or the chosen circuit calendar. -/
theorem current_lower (T : MeshSize s r w m) (hL : 3 ≤ L) (i : Axis) (b : ℝ)
    (ha : ∀ᶠ n : ℕ in atTop, ∀ h : ℝ,
      ∀ P : MeshLaw (L^3) ((n+1)*(m+1)) (cubicRates L r) h (w/((n+1:ℕ):ℝ)),
      P.Projected (L^3) (price L) →
      ∃ N M d : ℕ, ∃ cal : Calendar (Stamp N M) m d, ∃ e : Port (L^3) n m,
      ∃ hk : 2 ≤ L^3, 2 * b ≤ meshCurrent cal hL hk le_rfl P i e) :
    b ≤ I L r (beta s r) i := by
  have hw : 0 ≤ w := by linarith [T.lower]
  rw [T.length]
  refine ge_of_tendsto (meshI_limit hL le_rfl m 0 T.pos.le hw i) ?_
  filter_upwards [ha] with n hn
  obtain ⟨h,P,hp⟩ := project_uniform T hL n
  obtain ⟨N,M,d,cal,e,hk,he⟩ := hn h P hp
  exact le_of_mul_le_mul_left (he.trans (mesh_current_le cal hL hk le_rfl P T.pos.le hw i e))
    zero_lt_two

end Mott.Wind
