module

public import Mott.Exposure

/-! # Conditional first moment at every switch, without a determinant -/

@[expose] public section
noncomputable section
open Classical Equiv Finset
namespace Mott

variable {ι : Type} [DecidableEq ι]

variable {α : Type} [Finite α] {x y : Toss ι} {P E T : Finset α}


namespace Switches
variable {Γ : Type} {D : Switches ι α} {H : Toss ι → Γ} {F : Finset ι}
  {i : ι} {a b : α}


structure Gate (D : Switches ι α) (i : ι) (a b : α) : Prop where
  left : ∀ y, D.run y (D.left i) = if y i then b else a
  right : ∀ y, D.run y (D.right i) = if y i then a else b

variable [Fintype ι] (C : Coins ι)

def feed (D : Switches ι α) (H : Toss ι → Γ) (P T : Finset α) (x : Toss ι) (z : α) :=
  (C.law.given H x).eval fun y => sent (D.run y) P T z

def drain (D : Switches ι α) (H : Toss ι → Γ) (P T : Finset α) (x : Toss ι) (z : α) :=
  (C.law.given H x).eval fun y => received (D.run y) P T z

omit [Finite α] in
theorem feed_unit (D : Switches ι α) (H : Toss ι → Γ) (P T : Finset α) (x : Toss ι) (z : α) :
    D.feed C H P T x z ∈ Set.Icc (0:ℝ) 1 :=
  Weighted.eval_between _ (C.total_given _ _) fun _ _ => flag_unit _

omit [Finite α] in
theorem drain_unit (D : Switches ι α) (H : Toss ι → Γ) (P T : Finset α) (x : Toss ι) (z : α) :
    D.drain C H P T x z ∈ Set.Icc (0:ℝ) 1 :=
  Weighted.eval_between _ (C.total_given _ _) fun _ _ => flag_unit _

omit [Finite α] in
theorem feed_pin (ha : a ∈ P) (D : Switches ι α) (H : Toss ι → Γ) (T : Finset α) (x : Toss ι) :
    D.feed C H P T x a = flag (a ∈ T) :=
  Weighted.eval_fixed _ (C.total_given _ _) fun _ _ => sent_pin ha _ _

omit [Finite α] in
theorem drain_feed (ha : a ∉ P) (D : Switches ι α) (H : Toss ι → Γ) (T : Finset α) (x : Toss ι) :
    D.drain C H P T x a = D.feed C H P T x a :=
  Weighted.eval_congr _ fun _ _ => relay ha _ _

omit [Finite α] in
theorem drain_fixed (h : ∀ y, H y = H x → D.run y a = b) (P T : Finset α) :
    D.drain C H P T x b = D.feed C H P T x a :=
  Weighted.eval_congr _ fun _ hy => received_eq (h _ ((C.law.mem_given H).mp hy).2) _ _

theorem Snapshot.orthogonal (hs : D.Snapshot H P x F) (hi : i ∉ F) (T : Finset α) :
    (C.law.given H x).eval (fun y => flag (y i = true) * D.contrast P T i y) =
      C.p i true * (D.feed C H P T x (D.left i) - D.feed C H P T x (D.right i)) := by
  rw [feed,feed,← Weighted.eval_sub,Weighted.eval_given,Weighted.eval_given]
  simp only [mul_assoc]
  rw [C.independent (hs.ignores hi T),mul_div_assoc]
  rfl

omit [Finite α] [Fintype ι] in
theorem Gate.first (h : D.Gate i a b) (P T : Finset α) (y : Toss ι) :
    received (D.run y) P T a = sent (D.run y) P T (D.left i) -
      flag (y i = true) * D.contrast P T i y := by
  by_cases hy : y i = true
  · rw [received_eq (show D.run y (D.right i) = a by rw [h.right,ite_eq_left hy]),
      flag_one hy,contrast]; ring
  rw [received_eq (show D.run y (D.left i) = a by rw [h.left,ite_eq_right hy]),
    flag_zero hy,zero_mul,sub_zero]

omit [Finite α] [Fintype ι] in
theorem Gate.second (h : D.Gate i a b) (P T : Finset α) (y : Toss ι) :
    received (D.run y) P T b = sent (D.run y) P T (D.right i) +
      flag (y i = true) * D.contrast P T i y := by
  by_cases hy : y i = true
  · rw [received_eq (show D.run y (D.left i) = b by rw [h.left,ite_eq_left hy]),
      flag_one hy,contrast]; ring
  rw [received_eq (show D.run y (D.right i) = b by rw [h.right,ite_eq_right hy]),
    flag_zero hy,zero_mul,add_zero]

theorem Snapshot.average (hs : D.Snapshot H P x F) (hi : i ∉ F) (h : D.Gate i a b)
    (T : Finset α) :
    let u := D.feed C H P T x (D.left i)
    let v := D.feed C H P T x (D.right i)
    D.drain C H P T x a = u - C.p i true * (u-v) ∧
    D.drain C H P T x b = v + C.p i true * (u-v) := by
  dsimp only
  simp only [drain,h.first,h.second,Weighted.eval_sub,Weighted.eval_add,hs.orthogonal C hi]
  exact ⟨rfl,rfl⟩

omit [Finite α] in
theorem Snapshot.fixed (hs : D.Snapshot H P x F) (hi : i ∈ F) (h : D.Gate i a b)
    (T : Finset α) :
    D.drain C H P T x (D.run x (D.left i)) = D.feed C H P T x (D.left i) ∧
    D.drain C H P T x (D.run x (D.right i)) = D.feed C H P T x (D.right i) := by
  constructor <;> refine drain_fixed C (fun y hy => ?_) _ _
  · rw [h.left,h.left,((hs.exact y).mp hy).2 i hi]
  rw [h.right,h.right,((hs.exact y).mp hy).2 i hi]

variable [DecidableEq α]

theorem return_mean (D : Switches ι α) (H : Toss ι → Γ) (ht : T ⊆ P) :
    C.law.eval (fun x => ∑ i ∈ T, D.drain C H P T x i) =
      ∑ j ∈ T, C.law.event (fun x => nextPin (D.run x) P j ∈ T) := by
  simp only [drain,Weighted.eval_sum,C.tower,Weighted.event_flag]
  rw [← C.law.eval_sum T (fun i y => received (D.run y) P T i),
      ← C.law.eval_sum T (fun j y => flag (nextPin (D.run y) P j ∈ T))]
  exact C.law.eval_congr fun y _ => (returns_in _ ht).symm.trans (returns_eq _ _ _)

end Switches
end Mott
