module

public import Winding.Pair

/-! # A one-step lower bound, with no comparison after iterating the dynamics -/

@[expose] public section
noncomputable section
open Classical Equiv Finset
namespace Mott.Wind
set_option synthInstance.maxSize 512

variable {S ι : Type} [Fintype S] {p : ℕ} [NeZero p] {E : Finset (Fin p)}
  {q : Tip S p} {k m : ℕ} {x y : S} {Z η α τ δ : ℝ}
  {Q : Weighted (Tip S p × ι)} {A B C : ι → Weighted S}
  {G : ℕ} {Y : Site G → ι → Weighted S}

variable [Fintype ι] [Nonempty ι] {P : Weighted (Tip S p)} {d : ℝ} {n K : ℕ}

def stable (P : Weighted (Tip S p)) (B : ι → Weighted S) (d : ℝ) :=
  ∀ N : Tip S p → ℝ, (∀ q, N q ∈ Set.Icc (0:ℝ) 1) → P.eval (pilot B N) ≤ P.eval N + d

theorem share_rise (hp : P.total = 1) (hs : stable P B d) (A : ι → Weighted S)
    (δ : ℝ) (ht : 0 ≤ τ) (hn : 0 < n) (hE : E.card ≤ K) :
    τ^2 * (P.eval (share E δ τ (n+1) A B) - P.eval (share E δ τ n A B))^2 ≤
      (K:ℝ)^4 * (P.eval (share E δ τ n A B) + d) := by
  rw [← P.eval_sub]
  refine (mul_le_mul_of_nonneg_left (P.square_mean hp _) (sq_nonneg τ)).trans ?_
  rw [← P.eval_mul]
  refine (P.eval_mono fun q _ => share_step q A B δ ht hn hE).trans ?_
  rw [P.eval_mul]
  exact mul_le_mul_of_nonneg_left (hs _ (share_unit _ _ _ _ _ _)) (by positivity)

section Physical
variable [DecidableEq S] {V : Type} [Fintype V] [Nonempty V] {R : Bench ι V S}
  {a M J : ℕ} {t h r : ℝ} {G₀ : Matrix S S ℝ} {P₀ : MeshLaw p J G₀ h t}

omit [Fintype ι] [Nonempty ι] in
theorem offset_formula (hl : R.lhs = B) (hr : R.rhs = B) (N : Tip S p → ℝ)
    (q : Tip S p) (i : ι) :
    offsetTest R N (q,i) = (B i).eval (fun x => (B i).eval (fun y => N (siteSwap q x y))) - N q := by
  have hf := R.bilinear i (fun x y => N (siteSwap q x y))
  rw [hl,hr] at hf
  rw [hf]
  simp only [offsetTest,incrementAt,Weighted.eval_sub,Weighted.const_eval _ (unif_total _)]
  simp only [← siteSwap_parcel,Bench.test]

theorem bench_stable (hg : R.Good G₀ r a M) (hl : R.lhs = B) (hr : R.rhs = B)
    (ht : TestBound P₀ ι a M k 0 r 1 d)
    (hb : 1 ≤ (p:ℝ)/k) : stable P₀.law B (2*d) := by
  intro N hn
  have hn' (q) : |N q| ≤ (p:ℝ)/k := by rw [abs_of_nonneg (hn q).1]; exact (hn q).2.trans hb
  have hd := (abs_le.mp (bench_test P₀ hg ht (fun _ _ => constant_sway _)
    (unitSteps_of_range _ hn) hn')).2
  simp only [one_mul,MeshLaw.draw,Weighted.paired_eval,offset_formula hl hr,Weighted.eval_sub,
    Weighted.const_eval _ (unif_total _)] at hd
  exact sub_le_iff_le_add'.mp hd

end Physical

theorem lower_next {a t H : ℝ} (ha : 0 < a) (ht : 0 < t) (hh : 0 < H) :
    ∃ b > 0, b ≤ a ∧ ∀ x y d : ℝ, a ≤ y → d ≤ b → t*(y-x)^2 ≤ H*(x+d) → b ≤ x := by
  let b := min (a/2) (t*(a/2)^2/(2*H))
  have hb : 0 < b := by unfold b; positivity
  have hb' : b ≤ a/2 := min_le_left _ _
  refine ⟨b,hb,hb'.trans (by linarith),?_⟩
  intro x y d hy hd he
  by_contra! hx
  have hu : t * (a/2)^2 ≤ H*(x+d) := (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by linarith only [hy,hx,hb'] : a/2 ≤ y-x) _) ht.le).trans he
  have hl := (le_div_iff₀ (show 0 < 2*H by positivity)).mp
    (show b ≤ t*(a/2)^2/(2*H) from min_le_right _ _)
  linarith only [hu,hl,mul_lt_mul_of_pos_left (by linarith only [hx,hd] : x+d < 2*b) hh]

theorem descend {t H : ℝ} (ht : 0 < t) (hh : 0 < H) (n : ℕ) :
    ∃ b > 0, ∀ (f : ℕ → ℝ) (d : ℝ), d ≤ b → 1/2 ≤ f (n+1) →
      (∀ j, 0 < j → t * (f (j+1) - f j)^2 ≤ H * (f j + d)) → b ≤ f 1 := by
  induction n with
  | zero => exact ⟨1/2,by norm_num,fun _ _ _ h _ => h⟩
  | succ n ih =>
    obtain ⟨a,ha,hu⟩ := ih
    obtain ⟨b,hb,hba,hl⟩ := lower_next ha ht hh
    refine ⟨b,hb,?_⟩
    intro f d hd hf hs
    exact hl _ (f 2) d (hu (fun j => f (j+1)) d (hd.trans hba) hf
      (fun j _ => hs (j+1) (Nat.succ_pos _))) hd (hs 1 (by decide))

theorem merge_budget (hK : 0 < K) (ht : 0 < τ) :
    ∃ b > 0, ∀ {S ι : Type} [Fintype S] [Fintype ι] [Nonempty ι]
      {p : ℕ} [NeZero p] {P : Weighted (Tip S p)} {A B : ι → Weighted S}
      {E : Finset (Fin p)} {δ d : ℝ}, P.total = 1 → stable P B d → d ≤ b →
      E.card ≤ K → 1/2 ≤ P.eval (share E δ τ K A B) → b ≤ P.eval (share E δ τ 1 A B) := by
  obtain ⟨b,hb,hu⟩ := descend (show 0 < τ^2 by positivity)
    (show 0 < (K:ℝ)^4 by positivity) (K-1)
  refine ⟨b,hb,?_⟩
  intro S ι _ _ _ p _ P A B E δ d hp hs hd he hf
  apply hu (fun j => P.eval (share E δ τ j A B)) d hd
  · simpa only [Nat.sub_add_cancel hK] using hf
  exact fun _ hn => share_rise hp hs A δ ht.le hn he

end Mott.Wind
