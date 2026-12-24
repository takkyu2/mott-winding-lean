module

public import Winding.DaughterField
public import Winding.ProbeRemainder

/-! # Squared daughter corrections can be integrated by merging the unrooted pair -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind.Probe
set_option synthInstance.maxSize 512

variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  {f g : Perm α} {e x : α} {A B T : Finset α} {U : Finset (Finset α)}


variable (D : Switches ι α) (d : α → ℝ)
  {a c : Toss ι} {C₀ : Finset α}

def hasRoot (e : α) (A : Finset α) := flag (e ∈ A)

theorem three_shape (hs : sealed f T) (he : e ∈ T) (hn : (inside f T).card = 3) :
    ∃ B C₀, loop f e ≠ B ∧ loop f e ≠ C₀ ∧ B ≠ C₀ ∧
      B ∈ loops f ∧ C₀ ∈ loops f ∧ inside f T = {loop f e,B,C₀} := by
  have hi : loop f e ∈ inside f T := mem_filter.mpr ⟨listed _ _,hs.sub he⟩
  have hh : ((inside f T).erase (loop f e)).card = 2 := by
    rw [card_erase_of_mem hi,hn]
  obtain ⟨B,C₀,hn,hs⟩ := card_eq_two.mp hh
  have hb := mem_erase.mp (show B ∈ (inside f T).erase (loop f e) by simp [hs])
  have hc := mem_erase.mp (show C₀ ∈ (inside f T).erase (loop f e) by simp [hs])
  exact ⟨B,C₀,hb.1.symm,hc.1.symm,hn,(mem_filter.mp hb.2).1,
    (mem_filter.mp hc.2).1,(insert_erase hi).symm.trans (congrArg (insert (loop f e)) hs)⟩

omit [Fintype α] in
theorem split_vanish (R : Finset α → ι → ℝ) (G : Finset α → ℝ)
    (hn : U.card ≠ 3) : convolution (splitTest D R) G U = 0 := by
  exact convolution_zero G (k := 2) (fun _ h => ite_eq_right h) hn

omit [Fintype α] in
theorem whole_vanish (R : Finset α → ι → ℝ) (G : Finset α → ℝ)
    (hn : U.card ≠ 2) : convolution (wholeTest D R) G U = 0 := by
  exact convolution_zero G (k := 1) (fun _ h => ite_eq_right h) hn

theorem three_variation (hb : D.Built) (hc : loop (D.run c) e = T) (a : Toss ι) :
    boxed T (convolution (splitTest D (variation D d e T)) (fun _ => 1)) (D.run a) ≤
      2 * boxed T (convolution (splitTest D (fun _ => rooted D d e T)) (hasRoot e)) (D.run a) := by
  have he : e ∈ T := hc ▸ own _ _
  rw [boxed,boxed]
  split
  swap
  · simp
  next hs =>
    by_cases ht : (inside (D.run a) T).card = 3
    swap
    · rw [split_vanish D _ _ ht,split_vanish D _ _ ht,mul_zero]
    obtain ⟨B,C₀,hab,hac,hbc,mb,mc,hl⟩ := three_shape hs he ht
    let A := loop (D.run a) e
    have dab := distinct_loops (listed _ _) mb hab
    have dac := distinct_loops (listed _ _) mc hac
    have dbc := distinct_loops mb mc hbc
    have h1 : e ∉ B := disjoint_left.mp dab (own _ _)
    have h2 : e ∉ C₀ := disjoint_left.mp dac (own _ _)
    have ht : T = A ∪ B ∪ C₀ := by
      have hj := hs.join.symm
      simpa only [hl,joinSet,biUnion_insert,singleton_biUnion,id_eq,union_assoc,A] using hj
    have ht' : T = A ∪ C₀ ∪ B := by rw [ht,union_right_comm]
    have h0 := daughter_bound D d hb hc ht mb h1 dab dac dbc
    have h3 := daughter_bound D d hb hc ht' mc h2 dac dab dbc.symm
    rw [bridge_swap D _ B C₀,neg_sq] at h3
    rw [hl,split_three D _ _ hab hac hbc dab dac dbc,split_three D _ _ hab hac hbc dab dac dbc,
      variation_zero D d (T := T) (show e ∉ B ∪ C₀ by simp [h1,h2]),bridge_zero]
    simp only [hasRoot,flag_one (own _ _),flag_zero h1,flag_zero h2,
      mul_one,mul_zero,zero_pow (by decide : 2 ≠ 0),add_zero,zero_add]
    exact (add_le_add h0 h3).trans_eq (two_mul _).symm

end Mott.Wind.Probe
