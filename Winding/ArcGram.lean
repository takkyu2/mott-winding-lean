module

public import Winding.Hit

/-! # An arc kernel written as a sum of rank-one kernels

No asymptotic control of Fourier coefficients or uniqueness of a
split-merge invariant distribution is used in this identity. -/

@[expose] public section
noncomputable section
open Classical Equiv Finset
namespace Mott.Wind

variable {p : ℕ} {f g : Wiring p} {i j x y a b : Fin p} {E : Finset (Fin p)}

def together {α : Type} (f : Perm α) (E : Finset α) (i j : α) :=
  ∃ x, Arc f E x i ∧ Arc f E x j

theorem together.same {α : Type} {f : Perm α} {E : Finset α} {i j : α}
    (h : together f E i j) : f.SameCycle i j := by
  obtain ⟨_,hi,hj⟩ := h
  exact hi.same.symm.trans hj.same

theorem together_gram {α : Type} (f : Perm α) (E : Finset α) (i j : α) :
    ∑ e ∈ E, flag (Arc f E e i) * flag (Arc f E e j) = flag (together f E i j) := by
  by_cases h : together f E i j
  · rw [flag_one h]
    obtain ⟨e,hi,hj⟩ := h
    rw [sum_eq_single_of_mem e hi.mem,flag_one hi,flag_one hj,one_mul]
    exact fun _ _ hn => by rw [flag_zero (fun hh => hn (Arc.unique hh hi)),zero_mul]
  rw [flag_zero h]
  exact sum_eq_zero fun a _ => by
    by_cases hi : Arc f E a i
    · rw [flag_zero (fun hj => h ⟨_,hi,hj⟩),mul_zero]
    rw [flag_zero hi,zero_mul]

theorem separate_iff :
    (Live f E i ∧ Live f E j ∧ ¬together f E i j) ↔
      ∃ a b, Arc f E a i ∧ Arc f E b j ∧ a ≠ b := by
  constructor
  · rintro ⟨hi,hj,hn⟩
    obtain ⟨a,ha⟩ := hi.arc
    obtain ⟨b,hb⟩ := hj.arc
    exact ⟨a,b,ha,hb,fun he => hn ⟨a,ha,he.symm ▸ hb⟩⟩
  rintro ⟨a,b,ha,hb,hn⟩
  refine ⟨ha.live,hb.live,?_⟩
  rintro ⟨e,he,he'⟩
  exact hn ((ha.unique he).trans (he'.unique hb))

theorem split_pinned_arc (h : FlipAt f g i j) (E : Finset (Fin p)) :
    Live f E i ∧ Live f E j ∧ ¬together f E i j →
      Live g E i ∧ Live g E j ∧ ¬together g E i j := by
  rw [separate_iff,separate_iff]
  rintro ⟨a,b,ha,hb,hn⟩
  exact ⟨a,b,h.arc_fixed ha hb hn,h.swap.arc_fixed hb ha hn.symm,hn⟩

def paired (f : Wiring p) (E : Finset (Fin p)) (i j : Fin p) :=
  Live f E i ∧ f.SameCycle i j

def drift (E : Finset (Fin p)) (f : Wiring p) (i j : Fin p) :=
  2 * flag (paired f E i j) -
    (flag (Live f E i) * flag (Live f E j) + flag (together f E i j))

theorem drift_formula (h : FlipAt f g i j) (E : Finset (Fin p)) :
    hitCount E g - hitCount E f = drift E f i j := by
  by_cases hij : i = j
  · subst j
    have hfg : g = f := by
      ext x : 1
      by_cases he : x = i
      · rw [he,h.first]
      exact h.other _ he he
    have ht : together f E i i ↔ Live f E i := by
      refine ⟨fun ⟨_,ha,_⟩ => ha.live,fun hl => ?_⟩
      obtain ⟨a,ha⟩ := hl.arc
      exact ⟨_,ha,ha⟩
    rw [hfg,sub_self,drift,ht]
    by_cases hi : Live f E i <;> norm_num [paired,flag,hi,show f.SameCycle i i from .rfl]
  rcases h.cases hij with ⟨hn,_⟩|⟨hs,hn⟩
  · rw [hit_join h hn,drift,flag_zero (fun hu : paired f E i j => hn hu.2),
      flag_zero (fun hu : together f E i j => hn hu.same)]
    ring
  have hp : Live g E i ∧ Live g E j ↔ Live f E i ∧ ¬together f E i j := by
    have hg : ¬together g E i j := fun ht => hn ht.same
    exact ⟨fun ⟨hi,hj⟩ =>
      let hh := split_pinned_arc h.symm E ⟨hi,hj,hg⟩
      ⟨hh.1,hh.2.2⟩,fun ⟨hi,ht⟩ =>
      let hh := split_pinned_arc h E ⟨hi,(live_same hs).mp hi,ht⟩
      ⟨hh.1,hh.2.1⟩⟩
  rw [← neg_sub,hit_join h.symm hn,neg_neg,drift,← live_same hs]
  have prod (P Q : Prop) : flag P * flag Q = flag (P ∧ Q) := by
    by_cases h : P <;> simp [flag,h]
  rw [prod,hp]
  have imp : together f E i j → Live f E i := fun ⟨_,ha,_⟩ => ha.live
  by_cases hi : Live f E i
  · by_cases ht : together f E i j <;> norm_num [flag,hi,ht,paired,hs]
  norm_num [flag,hi,mt imp hi,paired]

end Mott.Wind
