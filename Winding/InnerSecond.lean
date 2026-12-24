module

public import Winding.TriLinear

/-! # Exact inner-square expansion at fixed support -/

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

variable (h : ι → ℝ)

def internal (T : Finset α) (a : Toss ι) :=
  ∑ i ∈ gates D T, h i * increment D n T a i

def sameCost (T : Finset α) (a : Toss ι) :=
  ∑ i ∈ gates D T, (h i * increment D n T a i)^2

def twoJoins (A B C₀ : Finset α) :=
  n (A ∪ C₀) B * n (A ∪ B) C₀ * bridge D h A B * bridge D h A C₀

def crossPart (T : Finset α) (a : Toss ι) :=
  ∑ i ∈ gates D T, ∑ j ∈ gates D T, (h i * h j) * innerPair D n T i j a

theorem inner_expansion (T : Finset α) (a : Toss ι) :
    flag (T ∈ loops (D.run a)) * internal D n h T a ^ 2 =
    flag (T ∈ loops (D.run a)) * sameCost D n h T a + crossPart D n h T a := by
  by_cases ht : T ∈ loops (D.run a)
  swap
  · simp [flag,crossPart,innerPair,ht]
  rw [flag_one ht,one_mul,one_mul,internal,sq,sum_mul,sameCost,crossPart,← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [mul_sum]
  let y := fun j => (h i * increment D n T a i) * (h j * increment D n T a j)
  have he (j : ι) : y j = (if i = j then (h i * increment D n T a i)^2 else 0) +
      h i * h j * innerPair D n T i j a := by
    by_cases hh : i = j
    · subst j; simp [innerPair,y,sq]
    simp [innerPair,y,hh,ht]
    ring
  change ∑ j ∈ gates D T, y j = _
  simp only [he,sum_add_distrib,sum_ite_eq,ite_eq_left hi]

omit [Fintype α] in
theorem centre_sum (hs : T = A ∪ B ∪ C₀) :
    twoJoins D n h A B C₀ =
      ∑ i ∈ gates D T, ∑ j ∈ gates D T, h i * h j * centreTerm D n i j A B C₀ := by
  have hu : A ∪ B ⊆ T := by rw [hs]; exact subset_union_left
  have hv : A ∪ C₀ ⊆ T := by rw [hs,union_right_comm]; exact subset_union_left
  rw [twoJoins,← bridge_gates D h hu,← bridge_gates D h hv]
  simp only [mul_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  exact sum_congr rfl fun j _ => by unfold centreTerm; ring

theorem collect_centre (T : Finset α) (f : Perm α) :
    triSum f T (twoJoins D n h) =
      ∑ i ∈ gates D T, ∑ j ∈ gates D T, (h i * h j) * triSum f T (centreTerm D n i j) := by
  let G : ι → ι → Trifun α := fun i j A B C₀ => h i*h j * centreTerm D n i j A B C₀
  let F : ι → Trifun α := fun i A B C₀ => ∑ j ∈ gates D T, G i j A B C₀
  refine Eq.trans (tri_congr (G := fun A B C₀ => ∑ i ∈ gates D T, F i A B C₀)
    (fun _ _ _ _ hs => centre_sum D n h hs)) ?_
  rw [tri_sum f T _ F]
  refine sum_congr rfl fun i _ => ?_
  exact (tri_sum f T (gates D T) (G i)).trans
    (sum_congr rfl fun j _ => tri_mul f T _ (centreTerm D n i j))

theorem inner_second (hb : D.Built) (hn : Skew n) (T : Finset α) :
    (fair ι).law.eval (fun a => flag (T ∈ loops (D.run a)) * internal D n h T a ^ 2) =
    (fair ι).law.eval (fun a => flag (T ∈ loops (D.run a)) * sameCost D n h T a +
      triSum (D.run a) T (twoJoins D n h)) := by
  let S := gates D T
  simp_rw [inner_expansion,collect_centre]
  rw [Weighted.eval_add,Weighted.eval_add]
  congr 1
  unfold crossPart
  rw [Weighted.eval_sum _ S (fun i a => ∑ j ∈ S, h i * h j * innerPair D n T i j a),
    Weighted.eval_sum _ S (fun i a => ∑ j ∈ S, h i * h j * triSum (D.run a) T (centreTerm D n i j))]
  refine sum_congr rfl fun i hi => ?_
  rw [Weighted.eval_sum _ S (fun j a => h i * h j * innerPair D n T i j a),
    Weighted.eval_sum _ S (fun j a => h i * h j * triSum (D.run a) T (centreTerm D n i j))]
  exact sum_congr rfl fun j hj => by
    rw [Weighted.eval_mul,Weighted.eval_mul,inner_average D n hb hn hi hj]

end Mott.Wind.Probe
