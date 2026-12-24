module

public import Winding.Eligible

/-! # A single offset suffices for the subsequent merges -/

@[expose] public section
noncomputable section
open Classical Equiv Finset
namespace Mott.Wind
set_option synthInstance.maxSize 512

variable {S ι : Type} [Fintype S] {p : ℕ} [NeZero p] {E : Finset (Fin p)}
  {q : Tip S p} {k m : ℕ} {x y : S} {Z η α τ δ : ℝ}
  {Q : Weighted (Tip S p × ι)} {A B C : ι → Weighted S}
  {G : ℕ} {Y : Site G → ι → Weighted S}

def Ready (E : Finset (Fin p)) (δ τ : ℝ) (j : ℕ) (q : Tip S p) (X U : Weighted S) : Prop :=
  ∃ F : Finset (Fin p), F ⊆ E ∧ F.card ≤ j ∧ 1-δ ≤ X.eval (touched F q) ∧
    ∀ a ∈ F, τ ≤ U.eval (touched {a} q)

def share [Fintype ι] (E : Finset (Fin p)) (δ τ : ℝ) (j : ℕ) (A B : ι → Weighted S)
    (q : Tip S p) :=
  (unif ι).event fun i => Ready E δ τ j q (A i) (B i)

theorem ready_markov (q : Tip S p) (hδ : 0 ≤ δ) (τ : ℝ) {j : ℕ} (hj : E.card ≤ j)
    {X : Weighted S} (hx : X.total = 1) (U : Weighted S) :
    δ * (1 - flag (Ready E δ τ j q X U)) ≤ 1 - X.eval (touched (eligible E q τ U) q) := by
  by_cases hh : 1-δ ≤ X.eval (touched (eligible E q τ U) q)
  · have hi : Ready E δ τ j q X U := ⟨eligible E q τ U,filter_subset _ _,
      (card_filter_le _ _).trans hj,hh,fun _ h => (mem_filter.mp h).2⟩
    rw [flag_one hi,sub_self,mul_zero]
    exact sub_nonneg.mpr (X.eval_upper hx fun _ _ => (flag_unit _).2)
  exact (mul_le_of_le_one_right hδ (sub_le_self _ (flag_nonneg _))).trans (by linarith)

theorem heavy_coord [NeZero G] (h : Neighbors Q k m Z η Y) (hp : m ≤ k)
    (hz : 1 ≤ Z) (hq : Q.total = 1) (hg : 3 ≤ G)
    (hα : 0 ≤ α) (he : 12*Z^2*η ≤ α^2) (ht : 0 ≤ τ) (u : Site G) (a : Fin p) :
    (unif (Site G)).eval (fun v => Q.eval
      (fun z => deficit z.1 k τ (Y u z.2) a * z.1.vector k m Z (Y v z.2) (orbit z.1.2 a))) ≤
      τ + 16*G*α := by
  let w := fun z : Tip S p × ι => deficit z.1 k τ (Y u z.2) a
  have hw (z) : w z ∈ Set.Icc (0:ℝ) 1 := deficit_unit _ _ _ ((h.settled u).total _) a
  have hl : coord Q k m Z w a (Y u) ≤ τ :=
    Q.eval_upper hq fun _ _ => local_deficit _ hp hz ht _ a
  refine Weighted.eval_upper _ (unif_total _) fun v _ => ?_
  have hd := (abs_le.mp (coordinate_path h hp hz hq hg hα he hw a v u)).2
  exact (sub_le_iff_le_add'.mp hd).trans (add_le_add_left hl _)

theorem missed_mean [NeZero G] (h : Neighbors Q k m Z η Y) (hp : m ≤ k)
    (hz : 1 ≤ Z) (hq : Q.total = 1) (hg : 3 ≤ G)
    (hα : 0 ≤ α) (he : 12*Z^2*η ≤ α^2) (ht : 0 ≤ τ)
    (hs : Mosaic Y A) (u : Site G) (E : Finset (Fin p)) :
    Q.eval (fun z => (A z.2).eval (touched E z.1) -
      (A z.2).eval (touched (eligible E z.1 τ (Y u z.2)) z.1)) ≤
      scarcity Q k (Y u) + scarcity Q k A + E.card * (τ + 16*G*α) := by
  have hh := (unif (Site G)).eval_mono fun v _ => Q.eval_mono fun z _ =>
    missing_mass z.1 k m hz τ ((h.settled u).total z.2) ((h.settled v).total z.2) E
  simp only [Weighted.eval_add,Weighted.eval_sum,Weighted.const_eval _ (unif_total _)] at hh
  have heq (W : Tip S p × ι → Finset (Fin p)) :
      (unif (Site G)).eval (fun v => Q.eval fun z => (Y v z.2).eval (touched (W z) z.1)) =
        Q.eval (fun z => (A z.2).eval (touched (W z) z.1)) := by
    rw [Weighted.eval_swap]
    exact Q.eval_congr fun z _ => (hs z.2 _).symm
  rw [Q.eval_sub]
  simp only [Q.eval_sub,Weighted.eval_sub,Weighted.const_eval _ (unif_total _)] at hh
  have hm := hs.scarcity_avg Q k
  unfold scarcity at *
  simp only [Q.eval_sub,Weighted.eval_sub,Weighted.const_eval _ (unif_total _)] at hm
  rw [heq (fun _ => E),heq (fun z => eligible E z.1 τ (Y u z.2)),hm] at hh
  refine hh.trans (add_le_add (by rw [Q.eval_sub,Q.eval_sub]) ?_)
  simpa only [sum_const,nsmul_eq_mul] using
    sum_le_sum (s := E) fun a _ => heavy_coord h hp hz hq hg hα he ht u a

theorem first_share [NeZero G] [Fintype ι] [Nonempty ι] {P : Weighted (Tip S p)}
    (h : Neighbors (P.paired (unif ι)) k m Z η Y) (hp : m ≤ k)
    (hz : 1 ≤ Z) (hq : P.total = 1) (hg : 3 ≤ G)
    (hα : 0 ≤ α) (he : 12*Z^2*η ≤ α^2) (ht : 0 ≤ τ)
    (hs : Mosaic Y A) (ha : ∀ i, (A i).total = 1)
    (hδ : 0 ≤ δ) {n : ℕ} (hn : E.card ≤ n) :
    ∃ u, δ * (1-P.eval (share E δ τ n A (Y u))) ≤
      1-P.eval (covered E A) + 2*scarcity (P.paired (unif ι)) k A +
        n * (τ + 16*G*α) := by
  let Q := P.paired (unif ι)
  have hQ := P.paired_total hq (unif_total ι)
  obtain ⟨u,_,hu⟩ := exists_min_image univ (fun u => scarcity Q k (Y u)) univ_nonempty
  have hv : scarcity Q k (Y u) ≤ scarcity Q k A := by
    rw [← hs.scarcity_avg]
    exact Weighted.eval_lower _ (unif_total _) hu
  refine ⟨u,?_⟩
  have h₁ := missed_mean h hp hz hQ hg hα he ht hs u E
  have h₂ := Q.eval_mono fun z _ => ready_markov z.1 hδ τ hn (ha z.2) (Y u z.2)
  rw [Q.eval_mul,Q.eval_sub,Q.const_eval hQ,Q.eval_sub,Q.const_eval hQ] at h₂
  have h₃ := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hn)
    (show 0 ≤ τ + 16*G*α by positivity)
  rw [Weighted.eval_sub] at h₁
  unfold Q at h₂ hv
  rw [Weighted.paired_eval] at h₁ h₂
  unfold share covered
  simp only [Weighted.event_flag]
  linarith only [hv,h₁,h₂,h₃]

end Mott.Wind
