module

public import Mott.LocalBalance
public import Winding.Hit

/-! # A local transposition tested against a bounded function of the cut -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind
set_option synthInstance.maxSize 512

variable {S : Type} [Fintype S] [DecidableEq S] {p J T : ℕ}
  {B : Matrix S S ℝ} {h t : ℝ}
variable [NeZero p] {ι : Type} [Fintype ι] {W : ι → Tip S p → ℝ}
  {k m a c : ℕ} {K H δ r Z : ℝ} {D : Parcel S}
  {E : Finset (Fin p)} {F : ι → Parcel S}

def incrementAt (N : Tip S p → ℝ) (D : Parcel S) (q : Tip S p) := N (D.act q) - N q

def unitSteps (N : Tip S p → ℝ) := ∀ (D : Parcel S) q, |incrementAt N D q| ≤ 1

omit [DecidableEq S] in
theorem unitSteps_of_range (N : Tip S p → ℝ) (h : ∀ q, N q ∈ Set.Icc (0:ℝ) 1) :
    unitSteps N := by
  intro D q
  rw [incrementAt,abs_le]
  obtain ⟨h₁,h₂⟩ := h q
  obtain ⟨h₃,h₄⟩ := h (D.act q)
  constructor <;> linarith

omit [DecidableEq S] in
theorem hitSteps (E : Finset (Fin p)) : unitSteps (fun q : Tip S p => hitCount E q.2) := by
  intro D q
  by_cases ha : D.Active q.1
  · simp only [incrementAt,Parcel.act,Parcel.op,ite_eq_left ha]
    exact hit_delta (exchange_flip _ _ _) ha.ne E
  simp [incrementAt,Parcel.act,Parcel.op,ha]

variable {N : Tip S p → ℝ}

theorem missing_step (D : Parcel S) (B : Matrix S S ℝ) (h : ℝ) (ht : 0 ≤ t)
    (hn : unitSteps N) (z : Strip S p T) {w : ℝ} (hw : |w| ≤ K) :
    |w * incrementAt N D z.1 - (D.gate p T B h t).take z * w * incrementAt N D z.1| ≤
      K * D.loss t z := by
  have he : w * incrementAt N D z.1 = flag (D.Active z.1.1) * w * incrementAt N D z.1 := by
    by_cases ha : D.Active z.1.1
    · rw [flag_one ha,one_mul]
    simp [incrementAt,Parcel.act,Parcel.op,ha]
  rw [he,← sub_mul,← sub_mul,abs_mul,abs_mul,mul_comm K]
  exact (mul_le_of_le_one_right (by positivity) (hn _ _)).trans
    (mul_le_mul (D.missing ht B h z) hw (abs_nonneg _) (add_nonneg (D.churn_pos z) (D.load_pos z ht)))

variable (P : MeshLaw p J B h t) {M : ℕ}

theorem drift_test (ha : ∀ i j, i ≠ j → Disjoint (F i).region (F j).region)
    (hx : ∀ i, (F i).Reach B r a) (hs : ∀ i, (F i).region.card ≤ M)
    (R : Room (Fintype.card ι) p J a M k m t r K δ)
    (hw : Sway (fun i => (F i).act) W K m)
    (hn : unitSteps N) (hN : ∀ q, |N q| ≤ (p:ℝ)/k) :
    |P.law.eval (fun q => ∑ i, W i q * incrementAt N (F i) q)| ≤ 2*δ*Fintype.card ι := by
  let Q := P.strip (a*R.c)
  have ht (i) : t*↑(a*R.c:ℕ)*(F i).region.card ≤ 1 :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hs i))
      (mul_nonneg P.positive.le (Nat.cast_nonneg _))).trans R.sites
  have op := Parcel.operations ha hx P.rate P.diag P.positive P.offset R.rate ht
    (P.pos (J-a*R.c)) ((slice_anonymous _ _ _ _).pow _) R.width R.jam R.price
  have hf := op.drift hw (P.strip_mass R.fits) hN R.pos R.spread
  have hl : Q.eval (fun z => K*∑ i, (F i).loss t z) ≤ δ*Fintype.card ι := by
    rw [Q.eval_mul]
    exact (mul_le_mul_of_nonneg_left (P.spent ha R.fits) hw.positive).trans R.cost
  rw [← P.strip_eval R.fits,two_mul,add_mul]
  refine Q.transfer_abs hf hl (fun z _ => ?_)
  rw [← sum_sub_distrib,mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun i _ => missing_step (F i) B h P.positive.le hn z (hw.bound i z.1))


/-- The common conclusion of the named-path and paired-hop constructions. -/
def TestBound (P : MeshLaw p J B h t) (ι : Type) [Fintype ι] (a M k m : ℕ) (r K δ : ℝ) :=
  0 < k ∧ 0 ≤ δ ∧ ∀ (F : ι → Parcel S) (W : ι → Tip S p → ℝ) (N : Tip S p → ℝ),
    (∀ i j, i ≠ j → Disjoint (F i).region (F j).region) →
    (∀ i, (F i).Reach B r a) → (∀ i, (F i).region.card ≤ M) →
    Sway (fun i => (F i).act) W K m → unitSteps N → (∀ q, |N q| ≤ (p:ℝ)/k) →
    |P.law.eval (fun q => ∑ i, W i q * incrementAt N (F i) q)| ≤ 2*δ*Fintype.card ι

theorem ordinary_test (R : Room (Fintype.card ι) p J a M k m t r K δ) :
    TestBound P ι a M k m r K δ :=
  ⟨R.cut,R.pos,fun _ _ _ ha hx hs => drift_test P ha hx hs R⟩

variable [Nonempty ι] {V : Type} [Fintype V] [Nonempty V] {R : Bench ι V S}

def offsetTest (R : Bench ι V S) (N : Tip S p → ℝ) (z : Tip S p × ι) :=
  (unif V).eval fun u => (unif V).eval fun v => incrementAt N (R.test u v z.2) z.1

theorem bench_test (hg : R.Good B r a M)
    (ht : TestBound P ι a M k m r K δ)
    (hw : ∀ u v, Sway (fun i => (R.test u v i).act) W K m)
    (hn : unitSteps N) (hN : ∀ q, |N q| ≤ (p:ℝ)/k) :
    |(P.draw ι).eval (fun z => W z.2 z.1 * offsetTest R N z)| ≤ 2*δ := by
  simp only [offsetTest,← Weighted.eval_mul]
  rw [Weighted.eval_swap]
  refine (unif V).abs_upper (unif_total _) fun u _ => ?_
  rw [Weighted.eval_swap]
  refine (unif V).abs_upper (unif_total _) fun v _ => ?_
  rw [MeshLaw.draw,Weighted.paired_eval]
  simp only [unif_eval,Weighted.eval_div,abs_div,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))]
  exact (div_le_iff₀ (by exact_mod_cast Fintype.card_pos)).mpr
    (ht.2.2 (R.test u v) W N R.apart (hg.2 u v) hg.1 (hw u v) hn hN)

end Mott.Wind
