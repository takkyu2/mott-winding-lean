module

public import Winding.Tests
public import Mott.Coarse

/-! # Testing at two cutoffs for either insertion

Adapted from Mott/LocalBalance.lean and Mott/Coarse.lean to the common drift conclusion.
-/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind
open Bench
variable {S : Type} [Fintype S] [DecidableEq S] {p J T : ℕ}
  {B : Matrix S S ℝ} {h t : ℝ}
variable [NeZero p] {ι : Type} [Fintype ι] {W : ι → Tip S p → ℝ}
  {k m a c : ℕ} {K H δ r : ℝ} {D : Parcel S}
variable [Nonempty ι] {V : Type} [Fintype V] [Nonempty V] {M : ℕ}
variable {Z : ℝ} {P : MeshLaw p J B h t} {R : Bench ι V S}
variable {G : ℕ} {η ξ α : ℝ} {Y : Site G → ι → Weighted S}
  {Q : Weighted (Tip S p × ι)} {u v : Site G}


def TwoCuts (P : MeshLaw p J B h t) (ι : Type) [Fintype ι] (a M k m : ℕ)
    (r Z ξ δ η : ℝ) :=
  m ≤ k ∧ 1 ≤ Z ∧ 0 ≤ ξ ∧ 2*δ + 8*Z^2*ξ ≤ η ∧
  TestBound P ι a M k 0 r 1 δ ∧ TestBound P ι a M m 0 r 1 δ ∧
  TestBound P ι a M k (2*m) r (Z^2) δ

section
omit [Nonempty ι]
namespace TwoCuts
variable (hs : TwoCuts P ι a M k m r Z ξ δ η)
include hs
theorem mono : m ≤ k := hs.1
theorem scale : 1 ≤ Z := hs.2.1
theorem positive : 0 ≤ ξ := hs.2.2.1
theorem fits : 2*δ + 8*Z^2*ξ ≤ η := hs.2.2.2.1
theorem upper : TestBound P ι a M k 0 r 1 δ := hs.2.2.2.2.1
theorem lower : TestBound P ι a M m 0 r 1 δ := hs.2.2.2.2.2.1
theorem scaled : TestBound P ι a M k (2*m) r (Z^2) δ := hs.2.2.2.2.2.2
end TwoCuts

theorem ordinary_cuts (P : MeshLaw p J B h t)
    (hs : Comparison (Fintype.card ι) p J a M k m t r Z ξ δ η) :
    TwoCuts P ι a M k m r Z ξ δ η :=
  ⟨hs.mono,hs.scale,hs.positive,hs.fits,ordinary_test P hs.upper,ordinary_test P hs.lower,
    ordinary_test P hs.scaled⟩
end

theorem test_estimate (P : MeshLaw p J B h t) (hg : R.Good B r a M)
    (ht : TestBound P ι a M k m r K δ)
    (hK : 0 ≤ K) (hw : ∀ i q, |W i q| ≤ K)
    (hs : ∀ u v, Sway (fun i => (R.test u v i).act) W K m) :
    |(P.draw ι).eval (fun z => W z.2 z.1 * z.1.gap k (R.lhs z.2) (R.rhs z.2))| ≤
      2*δ + 2*K*(P.draw ι).eval (fun z => z.1.budget k (R.lhs z.2) (R.rhs z.2)) := by
  let N := fun q : Tip S p => numberLong k q.2
  have hN (q : Tip S p) : |N q| ≤ (p:ℝ)/k := by
    have hk := ht.1
    rw [abs_of_nonneg (numberLong_nonneg _ _),le_div_iff₀ (by positivity),mul_comm]
    exact numberLong_le _ _
  exact R.estimate P.law hK hw fun u v => ht.2.2 (R.test u v) W N R.apart (hg.2 u v)
    hg.1 (hs u v) (fun D q => D.delta_le k q) hN

theorem test_plain (P : MeshLaw p J B h t) (hg : R.Good B r a M)
    (ht : TestBound P ι a M k 0 r 1 δ) :
    |(P.draw ι).eval (fun z => z.1.gap k (R.lhs z.2) (R.rhs z.2))| ≤
      2*δ + 2*(P.draw ι).eval (fun z => z.1.budget k (R.lhs z.2) (R.rhs z.2)) := by
  simpa only [one_mul,mul_one] using test_estimate P hg ht (W := fun _ _ => 1)
    zero_le_one (fun _ _ => by simp) (fun _ _ => constant_sway _)

theorem test_scaled (P : MeshLaw p J B h t) (hg : R.Good B r a M)
    (ht : TestBound P ι a M k (2*m) r (Z^2) δ) (hz : 0 < Z) :
    |(P.draw ι).eval (fun z => z.1.normGap k m Z (R.lhs z.2) (R.rhs z.2))| ≤
      2*δ + 2*Z^2*(P.draw ι).eval (fun z => z.1.budget k (R.lhs z.2) (R.rhs z.2)) := by
  have hw (i : ι) (q : Tip S p) : |R.normWeight m Z i q| ≤ Z^2 := by
    rw [normWeight,abs_of_pos (mul_pos (q.scale_pos _ hz _) (q.scale_pos _ hz _)),sq]
    exact mul_le_mul (q.scale_le _ hz _) (q.scale_le _ hz _) (q.scale_pos _ hz _).le hz.le
  simp only [Tip.normGap_eq]
  exact test_estimate P hg ht (sq_nonneg _) hw
    fun u v => (R.normWeight_uses m Z u v).sway (sq_nonneg _) hw R.apart

theorem linked_tests (P : MeshLaw p J B h t)
    (hx : LinkedBoxes V B r a M Y) (hy : Checks (P.draw ι) k m Z ξ Y)
    (hs : TwoCuts P ι a M k m r Z ξ δ η) :
    Neighbors (P.draw ι) k m Z η Y := by
  have hz := hs.scale
  have hn := hs.positive
  have hh : 2*δ+8*ξ ≤ η := by
    have h₂ := mul_le_mul_of_nonneg_right (one_le_pow₀ hz (n := 2)) hn
    linarith only [h₂,hs.fits]
  have he (x y : Site G) (hu : SideBySide x y) : gapOK (P.draw ι) k m Z η (Y x) (Y y) := by
    obtain ⟨R,hg,hl,hr⟩ := hx.2 _ _ hu
    have hg' := test_scaled P hg hs.scaled (zero_lt_one.trans_le hz)
    rw [hl,hr] at hg'
    refine hg'.trans ?_
    linarith only [hs.fits,mul_le_mul_of_nonneg_left (hy.budget hs.mono (.inl rfl) hu)
      (sq_nonneg Z)]
  refine ⟨fun u => ?_,fun _ _ _ e => he _ _ e.beside⟩
  obtain ⟨R,hg,hl,hr⟩ := hx.2 _ _ (beside_self u)
  refine ⟨hx.1 u,(hy.poor u).trans (by linarith only [hh,hn,hs.upper.2.1]),
    (hy.arcs u u (beside_self u)).trans (by linarith only [hh,hn,hs.upper.2.1]),
    ?_,?_,he _ _ (beside_self u)⟩
  · have hg' := test_plain P hg hs.upper
    rw [hl,hr] at hg'
    exact hg'.trans (by linarith only [hh,hy.budget hs.mono (.inl rfl) (beside_self u)])
  have hg' := test_plain P hg hs.lower
  rw [hl,hr] at hg'
  exact hg'.trans (by linarith only [hh,hy.budget hs.mono (.inr rfl) (beside_self u)])

end Mott.Wind
