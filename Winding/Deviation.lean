module

public import Mott.Avoidance

/-! # Comparing samples with the common level in a row, before choosing the anchors -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind
open BoxGrid Chime
open scoped Fin.NatCast
set_option synthInstance.maxSize 512

variable {E : Type} {ι : Type} [DecidableEq ι] {p N M H B R W a d b K S : ℕ}
  {x y X Z : Point} {z v : Port p N M} {i : Fin (M+1)}
  {T E₀ P : Finset (Port p N M)} {c : Toss ι} {Y : Survey (Port p N M)}

open Atlas
variable {F : Atlas ι p N M H} {A : Point → Prop}
  {ℓ : Layout H} {G : ℕ → Point → Prop} {U : Finset Point}
  {C : ℕ} {ε q δ : ℝ}


section Terrain
variable {o : Point} {r : Point → Prop} {w e : Point → ℝ} {J s D : ℝ}
  {h : ℕ} {V : Finset E} {f : E → Point}

def rowCenter (ℓ : Layout H) (G : ℕ → Point → Prop) (r : Point → Prop) (w : Point → ℝ) :=
  levels ℓ.b (refined ℓ.b ℓ.h G) (patched H ℓ.B r w) (ℓ.h+ℓ.d) ℓ.o

theorem difference (D₀ : Terrain H ℓ.B (G 0) r w e J) (hl : Layered ℓ.b ℓ.d G)
    (hK : 0 ≤ D) (ha : ℓ.light D V (parent H ∘ f))
    (hf : ∀ i ∈ V, ℓ.trace G (parent H (f i)) ∧ Safe H (32*ℓ.B) (G 0) (f i) ∧ r (f i))
    {Z : ℝ} (he : ∀ V : Finset Point, ∑ z ∈ V, e z ≤ Z) :
    ∑ i ∈ V, (w (f i) - rowCenter ℓ G r w)^2 ≤
      spatialCost ℓ.b ℓ.σ ℓ.B J * D * Z := by
  let f' := patched H ℓ.B r w
  let e' := paid ℓ.B J e
  let a := rowCenter ℓ G r w
  have H' := D₀.land ℓ.side ℓ.scale hl
  have ha' : Sparse ℓ.b (ℓ.h+ℓ.d) ℓ.σ D V f := by
    have he' : parent H = parent (ℓ.b^ℓ.h) := congrArg parent ℓ.side
    unfold Layout.light at ha
    rw [he'] at ha
    exact ha.refine ℓ.growth
  have hh (i) (hi : i ∈ V) : Inside ℓ.b (ℓ.h+ℓ.d) ℓ.o (refined ℓ.b ℓ.h G) (f i) := by
    apply Inside.refine H'.pos
    rw [← ℓ.side]; exact (hf i hi).1
  have ht := H'.trace ha' hK hh
  have hm := ha'.energy H'.pos (fun i hi => (hh i hi).1) H'.positive (Nat.zero_le _)
  simp only [pow_zero,one_mul,parent_one,expense_zero] at hm
  have hi (i) (h' : i ∈ V) :
      (w (f i) - a)^2 ≤ 2*e' (f i) + 2*(f' (f i) - a)^2 := by
    have hp : (w (f i)-f' (f i))^2 ≤ e' (f i) :=
      D₀.point (hf i h').2.1 (hf i h').2.2
    linarith only [hp,sq_nonneg (w (f i) - 2*f' (f i) + a)]
  have hp := price_nonneg ℓ.b ℓ.σ
  have hn : 0 ≤ expense ℓ.b e' (ℓ.h+ℓ.d) ℓ.o :=
    expense_nonneg H'.positive _ _ _
  have hw : 0 ≤ BoxGrid.price ℓ.b ℓ.σ * D * expense ℓ.b e' (ℓ.h+ℓ.d) ℓ.o := by positivity
  refine (sum_le_sum hi).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_left (D₀.budget (tiles (ℓ.b^(ℓ.h+ℓ.d)) ℓ.o) he)
    (by positivity : 0 ≤ (2+12*BoxGrid.price ℓ.b ℓ.σ)*D)) (by unfold spatialCost; exact le_of_eq (by ring)))
  unfold a f' e' rowCenter at *
  unfold expense at hm ht hw
  linarith only [hm,ht,hw]

end Terrain

structure Frame (F : Atlas ι p N M H) (ℓ : Layout H) (Y : Survey (Port p N M))
    (P : Finset (Port p N M)) (c : Toss ι) (G : ℕ → Point → Prop) : Prop where
  inspect : F.Inspects ℓ.B ℓ.K Y
  range : Y.limit*ℓ.B+8*ℓ.B ≤ H
  cuts : OnCuts P
  layers : Layered ℓ.b ℓ.d G
  fit : ∀ i X, G 0 X → F.FitRow ℓ.B ℓ.K ℓ.a P c i X

theorem Frame.place (h : Frame F ℓ Y P c G) : Atlas.Room H ℓ.B ℓ.K Y :=
  ⟨ℓ.speed,ℓ.room,ℓ.gap,h.range⟩

variable [Fintype ι] (I : Current Y F.machine P c)

def levelAt (ℓ : Layout H) (G : ℕ → Point → Prop) (i : Fin (M+1)) :=
  rowCenter ℓ G (F.stays Y P c i) (F.value I i)

theorem Frame.deviation (h : Frame F ℓ Y P c G) {V : Finset E} {f : E → Point}
    {D : ℝ} (hd : 0 ≤ D) (hs : ℓ.light D V (parent H ∘ f))
    (hf : ∀ v ∈ V, F.sampleAt ℓ Y P c G i (f v)) :
    ∑ v ∈ V, (F.value I i (f v) - levelAt I ℓ G i)^2 ≤ ℓ.cost * D * rowDebit I i :=
  difference (h.inspect.terrain h.place (h.fit i) I h.cuts) h.layers hd hs hf (bill_sum I i)

theorem one_row (i : Fin (M+1)) : rowDebit I i ≤ 2*(Y.starts.card:ℝ) :=
  (single_le_sum (f := rowDebit I) (fun _ _ => sum_nonneg fun _ _ => I.debit_nonneg _)
    (mem_univ i)).trans (total_rows I)

end Mott.Wind
