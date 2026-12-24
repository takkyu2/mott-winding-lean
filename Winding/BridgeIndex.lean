module

public import Winding.BridgeStep

/-! # The finite three-dimensional family of chart translations -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Bridge
set_option synthInstance.maxSize 512

open BoxGrid Atlas Plots
set_option exponentiation.threshold 4096
variable {H L g u z b k n r m a l d S R j t : ℕ} {ℓ : Layout H} {X Y Z x y p : Point}
  {U V W D I : Finset Point} {A E G A' E' : Point → Prop}
open Shell
variable {f f' : ℕ → Point} {J : Finset ℕ} {i : Axis}
variable [NeZero L] {s t₀ δ : Site L}

abbrev Index (b : ℕ) := Site (chartCount b+1)
def charts (b : ℕ) := (chartCount b+1)^3

omit [NeZero L] in
theorem card (b : ℕ) : Fintype.card (Index b) = charts b := site_card _

def length (t : Index b) : ℕ := ∑ i, (t i).val
def depth (b : ℕ) := 3 * chartCount b

omit [NeZero L] in
theorem length_bound (t : Index b) : length t ≤ depth b := by
  have ht (i) : (t i).val ≤ chartCount b := Nat.le_of_lt_succ (t i).isLt
  exact (sum_le_sum (fun i _ => ht i)).trans_eq (by simp [Axis,depth])

omit [NeZero L] in
theorem length_zero (b : ℕ) : length (0 : Index b) = 0 := by simp [length]

def origin (L : ℕ) [NeZero L] (ℓ : Layout H) (t : Index ℓ.b) :=
  wrap L (fun j => (t j).val * stepSize ℓ)

theorem start_zero (ℓ : Layout H) : origin L ℓ 0 = 0 := by
  funext j; simp [origin,wrap]

theorem previous (t : Index ℓ.b) (hn : t ≠ 0) :
    ∃ t' : Index ℓ.b, length t = length t'+1 ∧
      ∃ i, origin L ℓ t = origin L ℓ t' + offset L i (stepSize ℓ) := by
  have hh : ∃ i, 0 < (t i).val := by
    by_contra! h
    exact hn (funext fun i => Fin.ext (Nat.eq_zero_of_le_zero (h i)))
  obtain ⟨i,hi⟩ := hh
  let t' : Index ℓ.b := fun j => if j = i then ⟨(t i).val-1,by have := (t i).isLt; omega⟩ else t j
  have he (j) : (t j).val = (t' j).val + if j = i then 1 else 0 := by
    by_cases h : j = i
    · subst j; simp only [t',ite_true]; omega
    simp [t',h]
  refine ⟨t',?_,i,?_⟩
  · unfold length
    rw [sum_congr (s₂ := univ) rfl (fun j _ => he j),sum_add_distrib]
    simp
  rw [origin,origin,offset,← wrap_plus]
  apply congrArg (wrap L)
  funext j
  rw [he j,Nat.add_mul]
  split <;> simp

theorem middle (hc : Climb ℓ g u z L) (s : Site L) :
    ∃ t : Index ℓ.b, Passage.middle ℓ s (origin L ℓ t) := by
  choose a ha hx using (fun i => Passage.roll hc (s i))
  exact ⟨fun i => ⟨a i,Nat.lt_succ_of_le (ha i)⟩,hx⟩

end Mott.Wind.Bridge
