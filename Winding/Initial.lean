module

public import Winding.LevelStep

/-! # From pins only on the initial cut to a bound on every row -/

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

variable {f : Point → Point} {V : Finset Point}

def posts (F : Atlas ι p N M H) (B : ℕ) (U : Finset Point) (f : Point → Point) :=
  (U.biUnion fun X => cluster B (f X)).image (F.mark 0)

theorem posts_on : OnCuts (posts F B U f) := by
  intro z hz
  obtain ⟨w,_,rfl⟩ := mem_image.mp hz
  rfl

theorem posts_mono (hs : V ⊆ U) : posts F B V f ⊆ posts F B U f :=
  image_mono _ (biUnion_subset_biUnion_of_subset_left _ hs)

theorem posts_size (F : Atlas ι p N M H) (B : ℕ) (U : Finset Point) (f : Point → Point) :
    (posts F B U f).card ≤ U.card * (B+1) :=
  card_image_le.trans (card_biUnion_le.trans_eq
    (by simp only [cluster_card,sum_const,smul_eq_mul]))

variable [Fintype ι] (I : Current Y F.machine P c)

theorem Frame.start (h : Frame F ℓ Y P c G) (hh : ℓ.trace G X)
    (hx : Deep H (36*ℓ.B) X x)
    (hp : ∀ y ∈ cluster ℓ.B x, F.mark 0 y ∈ P ∧ F.mark 0 y ∉ Y.starts) :
    ∃ y, parent H y = X ∧ F.sampleAt ℓ Y P c G 0 y ∧ F.value I 0 y = 0 := by
  have hn : ¬ cluster ℓ.B x ⊆ F.lost Y P c 0 ℓ.B x := by
    intro hs
    have hh := (card_le_card hs).trans (h.usable 0 hh hx)
    rw [cluster_card] at hh
    have := ℓ.room; omega
  obtain ⟨y,hy,he⟩ := not_subset.mp hn
  have hv := cluster_near hy
  have hd := hx.shift hv (d := 32*ℓ.B) (by omega)
  have hk : F.stays Y P c 0 y := by_contra fun ht => he
    (mem_filter.mpr ⟨mem_ball.mpr (hv.mono (by omega)),ht⟩)
  refine ⟨y,hd.owner,⟨by rwa [hd.owner],hd.safe hh.bottom,hk⟩,?_⟩
  rw [Atlas.value,I.pin (hp y hy).1,flag_zero (hp y hy).2]

theorem Frame.initial (h : Frame F ℓ Y P c G) (hs : ℓ.light 1 U id)
    (hu : ∀ X ∈ U, ℓ.trace G X) (hf : ∀ X ∈ U, Deep H (36*ℓ.B) X (f X))
    (hp : posts F ℓ.B U f ⊆ P) (ht : Disjoint Y.starts (posts F ℓ.B U f))
    (hq : 0 ≤ q) (hd : 2*ℓ.cost*Y.starts.card < U.card*q^2) :
    levelAt I ℓ G 0 ≤ q := by
  have hh (X) (hX : X ∈ U) (y) (hy : y ∈ cluster ℓ.B (f X)) :
      F.mark 0 y ∈ P ∧ F.mark 0 y ∉ Y.starts := by
    have hi : F.mark 0 y ∈ posts F ℓ.B U f :=
      mem_image_of_mem _ (mem_biUnion.mpr ⟨X,hX,hy⟩)
    exact ⟨hp hi,disjoint_right.mp ht hi⟩
  choose! g hg using fun X hX => h.start I (hu X hX) (hf X hX) (hh X hX)
  have hi : ℓ.light 1 U (parent H ∘ g) := Sparse.congr hs fun X hX => (hg X hX).1
  have he := h.deviation I zero_le_one hi fun X hX => (hg X hX).2.1
  have he' (X) (hX : X ∈ U) :
      (F.value I 0 (g X) - levelAt I ℓ G 0)^2 = (levelAt I ℓ G 0)^2 := by simp [(hg X hX).2.2]
  rw [sum_congr rfl he',sum_const,nsmul_eq_mul,mul_one] at he
  by_contra! hn
  have hh' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq hn.le 2)
    (Nat.cast_nonneg (α := ℝ) U.card)
  linarith only [hd,he,hh',mul_le_mul_of_nonneg_left (one_row I 0) ℓ.nonneg]

def allowanceStep (M : ℕ) (q : ℝ) := q / (M+1)

theorem propagate {g : Fin (M+1) → ℝ} (hq : 0 ≤ q) (hi : g 0 ≤ q)
    (hh : ∀ i, g (finRotate _ i) - g i ≤ allowanceStep M q) (i : Fin (M+1)) :
    g i ≤ 2*q := by
  have ha (j : Fin (M+1)) : g j ≤ q + j.val * allowanceStep M q := by
    induction j using Fin.induction with
    | zero => simpa using hi
    | succ j ih =>
      have he := hh j.castSucc
      rw [rotate_mid] at he
      rw [Fin.val_succ,Nat.cast_add,Nat.cast_one]
      rw [Fin.val_castSucc] at ih
      linarith
  have hp : 0 ≤ allowanceStep M q := by unfold allowanceStep; positivity
  have hv := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr (Nat.le_of_lt i.isLt)) hp
  rw [Nat.cast_add,Nat.cast_one,allowanceStep,mul_div_cancel₀ _ (by positivity)] at hv
  unfold allowanceStep at ha
  linarith only [ha i,hv]

/-- Cardinality requirements for the anchor family and the unpinned
family of boxes used only for inter-row transport. -/
def ample (ℓ : Layout H) (M : ℕ) (q : ℝ) (U V : Finset Point) :=
  4*ℓ.cost*((ℓ.K:ℝ)*ℓ.capacity) < U.card*q^2 ∧
  2*((ℓ.K:ℝ)*ℓ.capacity)*(travelFee ℓ + (allowanceStep M q)^2) <
    V.card*(allowanceStep M q)^2

theorem Frame.levels (h : Frame F ℓ Y P c G) (hh : 80*ℓ.B ≤ H)
    (hs : ℓ.light 1 U id) (hu : ∀ X ∈ U, ℓ.trace G X)
    (hf : ∀ X ∈ U, Deep H (36*ℓ.B) X (f X))
    (hp : posts F ℓ.B U f ⊆ P) (ht : Disjoint Y.starts (posts F ℓ.B U f))
    (hs' : ℓ.light 1 V id) (hv : ∀ X ∈ V, ℓ.trace G X)
    (hq : 0 ≤ q) (hm : Y.starts.card ≤ ℓ.K * ℓ.capacity)
    {U₀ V₀ : Finset Point} (ha : ample ℓ M q U₀ V₀)
    (h₁ : U₀.card ≤ 2*U.card) (h₂ : V₀.card ≤ 2*V.card) :
    ∀ i, levelAt I ℓ G i ≤ 2*q := by
  have hm' : (Y.starts.card:ℝ) ≤ (ℓ.K:ℝ)*ℓ.capacity := by exact_mod_cast hm
  have h₁' : (U₀.card:ℝ) ≤ 2*U.card := by exact_mod_cast h₁
  have h₂' : (V₀.card:ℝ) ≤ 2*V.card := by exact_mod_cast h₂
  apply propagate hq (h.initial I hs hu hf hp ht hq ?_)
  · intro i
    apply h.increment I hh i hs' hv (show 0 ≤ allowanceStep M q by unfold allowanceStep; positivity)
    have hj := mul_le_mul_of_nonneg_right hm'
      (add_nonneg (travelFee_pos ℓ) (sq_nonneg (allowanceStep M q)))
    linarith only [ha.2,hj,mul_le_mul_of_nonneg_right h₂' (sq_nonneg (allowanceStep M q))]
  linarith only [ha.1,mul_le_mul_of_nonneg_left hm' ℓ.nonneg,
    mul_le_mul_of_nonneg_right h₁' (sq_nonneg q)]

end Mott.Wind
