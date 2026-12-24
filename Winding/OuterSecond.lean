module

public import Winding.CycleProbe

/-! # Outer-square and mixed terms, with ordered pairs of neighbours -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind.Probe
set_option synthInstance.maxSize 512

variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  {f g : Perm α} {e x : α} {A B T : Finset α} {U : Finset (Finset α)}


variable (D : Switches ι α) {a : Toss ι} {i j : ι}
  {k : Perm α} {y u v : α}


variable {C₀ E : Finset α} (n : Finset α → Finset α → ℝ)

variable (R : Finset α → ι → ℝ) (G : Finset α → Finset (Finset α) → ℝ)

variable (m : Bifun α)

def outValue (A B : Finset α) := m A B * between D R A B
def outCross (A B C₀ : Finset α) := outValue D R m A B * outValue D R m A C₀
def inOut (A B C₀ : Finset α) :=
  n A B * between D R A B * (m (A ∪ B) C₀ * bridge D (R (A ∪ B ∪ C₀)) A C₀)

theorem outer_second (f : Perm α) :
    ∑ A ∈ loops f, exterior D R m f A ^ 2 =
      pairAll f (fun A B => outValue D R m A B ^ 2) + triAll f (outCross D R m) := by
  rw [pairAll,triAll,← sum_add_distrib]
  refine sum_congr rfl fun A _ => ?_
  rw [exterior,sq,sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun B hb => ?_
  rw [mul_sum,← add_sum_erase _ _ hb]
  simp only [outCross,outValue,sq]

theorem outer_disjoint {A : Finset α} (ha : A ∈ loops f) :
    outside f A = (loops f).erase A := by
  ext B
  rw [outside,mem_filter,mem_erase]
  exact ⟨fun h => ⟨different_of_disjoint h.1 h.2,h.1⟩,
    fun h => ⟨h.2,distinct_loops h.2 ha h.1⟩⟩

theorem outer_union (ha : A ∈ loops f) (hb : B ∈ loops f) :
    outside f (A ∪ B) = ((loops f).erase A).erase B := by
  ext C₀
  rw [outside,mem_filter,mem_erase,mem_erase,disjoint_union_right]
  exact ⟨fun h => ⟨different_of_disjoint h.1 h.2.2,different_of_disjoint h.1 h.2.1,h.1⟩,
    fun h => ⟨h.2.2,distinct_loops h.2.2 ha h.2.1,distinct_loops h.2.2 hb h.1⟩⟩

omit [Fintype α] in
theorem bridge_union (h : ι → ℝ) (hd : Disjoint A B) (C₀ : Finset α) :
    bridge D h (A ∪ B) C₀ = bridge D h A C₀ + bridge D h B C₀ := by
  have h1 (x : α) : flag (x ∈ A ∪ B) = flag (x ∈ A) + flag (x ∈ B) := by
    by_cases hx : x ∈ A
    · simp [flag,hx,disjoint_left.mp hd hx]
    simp [flag,hx]
  unfold bridge
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => by rw [h1,h1]; ring

def adjacent (T : Finset α) (V : Finset (Finset α)) :=
  ∑ C₀ ∈ V, outValue D R m T C₀

theorem one_mixed (f : Perm α) (hn : Skew n) :
    pairAll f (fun A B => n A B * between D R A B * adjacent D R m (A ∪ B) (outside f (A ∪ B))) =
    2 * triAll f (inOut D n R m) := by
  let F : Bifun α := fun A B => ∑ C₀ ∈ ((loops f).erase A).erase B, inOut D n R m A B C₀
  rw [two_mul]
  change _ = pairAll f F + pairAll f F
  calc
    _ = pairAll f F + pairAll f (fun A B => F B A) := by
      rw [← pair_add]
      refine pair_congr fun A B ha hb hn' => ?_
      simp only [F,adjacent,outer_union ha hb,erase_right_comm (a := B) (b := A),mul_sum,← sum_add_distrib]
      refine sum_congr rfl fun C₀ _ => ?_
      rw [inOut,inOut,between_swap D R A B,hn B A,union_comm B A,
        outValue,between,between,bridge_union D _ (distinct_loops ha hb hn')]
      ring
    _ = _ := by rw [pair_swap]

theorem mixed_average (hb : D.Built) (hn : Skew n) :
    (fair ι).law.eval (fun a => ∑ T ∈ loops (D.run a), internal D n (R T) T a *
      exterior D R m (D.run a) T) =
    (fair ι).law.eval (fun a => triAll (D.run a) (inOut D n R m)) := by
  have hs := cut_to_pair D n R (adjacent D R m) hb hn
  simp_rw [fun f => one_mixed D n R m f hn] at hs
  rw [Weighted.eval_mul] at hs
  refine Eq.trans ?_ (mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) hs)
  refine Weighted.eval_congr _ fun a _ => sum_congr rfl fun T ht => ?_
  rw [adjacent,outer_disjoint ht]
  rfl

end Mott.Wind.Probe
