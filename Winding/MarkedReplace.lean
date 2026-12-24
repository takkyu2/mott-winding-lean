module

public import Winding.LocalReplace
public import Winding.ProbeOffset

/-! # Integrating a marked factor outside a whole circuit or a split -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind.Probe
set_option synthInstance.maxSize 512

variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  {f g : Perm α} {e x : α} {A B T : Finset α} {U : Finset (Finset α)}

variable (D : Switches ι α) (R : Finset α → ι → ℝ) (G : Finset α → ℝ)

def convolution (F : Finset (Finset α) → ℝ) (G : Finset α → ℝ)
    (U : Finset (Finset α)) :=
  parts U (fun V W => F V * singleTest G W)

theorem convolve_zero (hb : D.Built) (T : Finset α) (F : Finset (Finset α) → ℝ)
    (he : ∀ A ⊆ T, (fair ι).law.eval (fun a => boxed A F (D.run a)) = 0) :
    (fair ι).law.eval (fun a => boxed T (convolution F G) (D.run a)) = 0 := by
  have hh (f : Perm α) : boxed T (convolution F G) f =
      ∑ S ∈ T.powerset, if sealed f T then
        (if sealed f S then F (inside f S) * singleTest G (inside f (T \ S)) else 0) else 0 := by
    rw [boxed,convolution,parts_local]
    split <;> simp_all only [sum_const_zero]
  simp_rw [hh]
  rw [Weighted.eval_sum _ T.powerset (fun S a => if sealed (D.run a) T then
        (if sealed (D.run a) S then F (inside (D.run a) S) *
          singleTest G (inside (D.run a) (T \ S)) else 0) else 0)]
  exact sum_eq_zero fun S hs => local_external D hb F G (mem_powerset.mp hs)
    (he S (mem_powerset.mp hs))

def wholeTest (U : Finset (Finset α)) := oneShare D (R (joinSet U)) U
def splitTest (U : Finset (Finset α)) := twoShare D (R (joinSet U)) U

theorem marked_replace (hb : D.Built) (T : Finset α) :
    (fair ι).law.eval (fun a => boxed T (convolution (wholeTest D R) G) (D.run a)) =
    (fair ι).law.eval (fun a => boxed T (convolution (splitTest D R) G) (D.run a)) := by
  let F := fun V => wholeTest D R V - splitTest D R V
  have he (S : Finset α) (_ : S ⊆ T) :
      (fair ι).law.eval (fun a => boxed S F (D.run a)) = 0 := by
    have hh (f : Perm α) : boxed S F f =
        boxed S (oneShare D (R S)) f - boxed S (twoShare D (R S)) f := by
      simp only [boxed,F,wholeTest,splitTest]
      split
      next hs => rw [hs.join]
      exact (sub_zero _).symm
    simp_rw [hh]
    rw [Weighted.eval_sub,local_isometry D _ hb,sub_self]
  have hm := convolve_zero D G hb T F he
  rw [← sub_eq_zero,← Weighted.eval_sub,← hm]
  refine Weighted.eval_congr _ fun a _ => ?_
  simp only [boxed,convolution,parts,F,sub_mul,sum_sub_distrib]
  split <;> simp

omit [Fintype α] in
theorem convolution_zero {k : ℕ} {F : Finset (Finset α) → ℝ}
    (hz : ∀ V, V.card ≠ k → F V = 0) (hn : U.card ≠ k+1) :
    convolution F G U = 0 := by
  refine sum_eq_zero fun V hv => ?_
  have hs := card_sdiff_add_card_eq_card (mem_powerset.mp hv)
  change F V * singleTest G (U \ V) = 0
  rw [singleTest]
  split
  next h => rw [hz V (by omega),zero_mul]
  rw [mul_zero]

omit [Fintype α] in
theorem whole_pair (hn : A ≠ B) :
    convolution (wholeTest D R) G {A,B} =
      halfNorm D (R A) A * G B + halfNorm D (R B) B * G A := by
  have ha : A ∉ ({B} : Finset (Finset α)) := by simpa using hn
  simp only [convolution,parts_insert ha,parts_singleton]
  simp [singleTest,wholeTest,oneShare,joinSet,hn,add_comm]

variable {C₀ : Finset α}

omit [Fintype α] in
theorem split_pair (hn : A ≠ B) (hd : Disjoint A B) :
    splitTest D R {A,B} = bridge D (R (A ∪ B)) A B ^ 2 := by
  rw [splitTest,twoShare,ite_eq_left (card_pair hn),two_value D _ hn hd,
    joinSet,biUnion_insert,singleton_biUnion,id_eq,id_eq]

omit [Fintype α] in
theorem split_three (hab : A ≠ B) (hac : A ≠ C₀) (hbc : B ≠ C₀)
    (dab : Disjoint A B) (dac : Disjoint A C₀) (dbc : Disjoint B C₀) :
    convolution (splitTest D R) G {A,B,C₀} =
      bridge D (R (A ∪ B)) A B ^ 2 * G C₀ +
      bridge D (R (A ∪ C₀)) A C₀ ^ 2 * G B +
      bridge D (R (B ∪ C₀)) B C₀ ^ 2 * G A := by
  have ha : A ∉ ({B,C₀} : Finset (Finset α)) := by simp [hab,hac]
  have hb : B ∉ ({C₀} : Finset (Finset α)) := by simpa using hbc
  simp only [convolution,parts_insert ha,parts_insert hb,parts_singleton,Finset.insert_empty,
    split_pair D R hab dab,split_pair D R hac dac,split_pair D R hbc dbc]
  simp [singleTest,splitTest,twoShare,joinSet,hab,hac,hbc]
  ring

end Mott.Wind.Probe
