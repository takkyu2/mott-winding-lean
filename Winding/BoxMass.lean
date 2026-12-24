module

public import Winding.UniformBox
public import Winding.BeltRate

/-! # A simultaneous lower bound on the fraction in a single physical cycle -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind
open BoxGrid Atlas
set_option synthInstance.maxSize 512

variable {L H l p g u z m : ℕ} [NeZero L] [NeZero p]
  {ℓ : Layout H} {ζ γ s r w : ℝ}

def densityGain (ℓ : Layout H) (γ ζ : ℝ) := (1-ζ)*γ / coverCost ℓ.b

theorem densityGain_pos (ℓ : Layout H) (hγ : 0 < γ) (hζ : ζ < 1) :
    0 < densityGain ℓ γ ζ :=
  div_pos (mul_pos (sub_pos.mpr hζ) hγ) (coverCost_pos ℓ.base_pos)

theorem charge_label (h : ℓ.zoned L) (q : Tip (Site L) p) (a : Fin p) :
    (ℓ.whole L).eval (touched {a} q) ≤ (orbit q.2 a).card / ℓ.space := by
  refine le_trans ((ℓ.whole L).eval_mono (fun x _ => flag_mono ?_))
    (h.labels (Function.Embedding.refl _) (orbit q.2 a) q.1)
  rintro ⟨hx,v,hv,he⟩
  rw [mem_singleton.mp hv] at he
  exact ⟨hx,mem_filter.mpr ⟨mem_univ _,he⟩⟩

theorem root_fraction (h : ℓ.zoned L) (hl : l ≤ ℓ.d)
    (q : Tip (Site L) p) (a : Fin p) (ζ : ℝ) :
    (1-ζ) * oneBox ζ (ℓ.area L l) a q ≤ (orbit q.2 a).card / ℓ.space := by
  have he : (1-ζ) * oneBox ζ (ℓ.area L l) a q ≤
      (unif (ℓ.Index l)).eval (fun i => (ℓ.area L l i).eval (touched {a} q)) := by
    rw [oneBox,Weighted.event_flag,← Weighted.eval_mul]
    refine Weighted.eval_mono _ fun i _ => ?_
    unfold flag
    split
    · rwa [mul_one]
    rw [mul_zero]
    exact Weighted.eval_nonneg _ fun _ _ => flag_nonneg _
  rw [Layout.area_plot L hl] at he
  exact he.trans (charge_label h q a)

theorem marked_box_loss (h : ℓ.zoned L) (hl : l ≤ ℓ.d)
    (hp : (p:ℝ) ≤ coverCost ℓ.b * ℓ.space) (hγ : 0 < γ) (hζ : ζ < 1)
    (q : Tip (Site L) p) (a : Fin p) :
    oneBox ζ (ℓ.area L l) a q ≤
      markedBox (densityGain ℓ γ ζ / 4) ζ (ℓ.area L l) a q + γ/2 := by
  unfold markedBox
  split
  · exact le_add_of_nonneg_right (half_pos hγ).le
  next hn =>
    rw [zero_add]
    refine le_of_mul_le_mul_left ((root_fraction h hl q a ζ).trans ?_) (sub_pos.mpr hζ)
    rw [div_le_iff₀ ℓ.space_pos]
    have hg := densityGain_pos ℓ hγ hζ
    refine (le_of_not_gt hn).trans ((mul_le_mul_of_nonneg_left hp (by positivity)).trans_eq ?_)
    have hc := coverCost_pos ℓ.base_pos
    unfold densityGain
    field_simp
    ring

omit [NeZero p] in
theorem LargeBox.mark (h : LargeBox L m r w γ ζ ℓ l) (hz : ℓ.zoned L)
    (hl : l ≤ ℓ.d) (hp : ((L^3:ℕ):ℝ) ≤ coverCost ℓ.b * ℓ.space)
    (hγ : 0 < γ) (hζ : ζ < 1) :
    MarkedBox L m r w (γ/2) ζ (densityGain ℓ γ ζ / 4) ℓ l := by
  filter_upwards [h] with n hn
  intro v P hv
  obtain ⟨a,ha⟩ := hn v P hv
  refine ⟨a,?_⟩
  have he := ha.trans (P.law.eval_mono fun q _ => marked_box_loss hz hl hp hγ hζ q a)
  rw [Weighted.eval_add,P.law.const_eval P.total] at he
  linarith only [he]

theorem box_fraction (h : ℓ.zoned L) (hl : l ≤ ℓ.d)
    (hp : (p:ℝ) ≤ coverCost ℓ.b * ℓ.space)
    (q : Tip (Site L) p) (a : Fin p) (ζ : ℝ) :
    (1-ζ) * oneBox ζ (ℓ.area L l) a q ≤ coverCost ℓ.b * largest q.2 := by
  refine (root_fraction h hl q a ζ).trans ?_
  have hn : (0:ℝ) < p := Nat.cast_pos.mpr (NeZero.pos _)
  have hx : 0 ≤ largest q.2 := by unfold largest; positivity
  rw [div_le_iff₀ ℓ.space_pos,mul_right_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hp hx)
  unfold largest
  rw [mul_div_cancel₀ _ hn.ne']
  exact Nat.cast_le.mpr (le_sup (f := fun i => (orbit q.2 i).card) (mem_univ a))

theorem box_pair (h : ℓ.zoned L) (hl : l ≤ ℓ.d) (hn : 2 ≤ p)
    (hp : (p:ℝ) ≤ coverCost ℓ.b * ℓ.space)
    (Q : Weighted (Tip (Site L) p)) (hQ : Q.total = 1)
    (a : Fin p) (hγ : 0 < γ) (hζ : ζ < 1)
    (he : γ ≤ Q.eval (oneBox ζ (ℓ.area L l) a)) :
    densityGain ℓ γ ζ ^ 2 ≤ Q.eval (fun q => pair q.2) + 1/(p:ℝ) := by
  have hh : densityGain ℓ γ ζ ≤ Q.eval (fun q => largest q.2) := by
    rw [densityGain,div_le_iff₀ (coverCost_pos ℓ.base_pos),mul_comm _ (coverCost _)]
    refine le_trans (mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hζ.le)) ?_
    rw [← Q.eval_mul,← Q.eval_mul]
    exact Q.eval_mono fun q _ => box_fraction h hl hp q a ζ
  refine (pow_le_pow_left₀ (densityGain_pos ℓ hγ hζ).le hh 2).trans
    ((Q.square_mean hQ _).trans ?_)
  rw [← Q.const_eval hQ (1/(p:ℝ)),← Q.eval_add]
  exact Q.eval_mono fun q _ => largest_bound hn q.2

omit [NeZero p] in
theorem LargeBox.pair_bound (h : LargeBox L m r w γ ζ ℓ l)
    (hL : 3 ≤ L) (hz : ℓ.zoned L) (hl : l ≤ ℓ.d)
    (hp : ((L^3:ℕ):ℝ) ≤ coverCost ℓ.b * ℓ.space)
    (T : MeshSize s r w m) (hγ : 0 < γ) (hζ : ζ < 1) :
    densityGain ℓ γ ζ ^ 2 ≤ P₂ L r (beta s r) + 1/((L^3:ℕ):ℝ) := by
  rw [T.length]
  refine mesh_pair_lower (h := 0) hL T.pos.le (by linarith only [T.lower]) ?_
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop (n₀+1)] with n hn
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨h',P,hP⟩ := project_uniform T hL n
  obtain ⟨a,ha⟩ := hn₀ n (by omega) h' P hP
  have hv := box_pair hz hl (by have := Nat.pow_le_pow_left hL 3; omega) hp P.law P.total a hγ hζ ha
  rw [P.center_pair] at hv
  exact hv

end Mott.Wind
