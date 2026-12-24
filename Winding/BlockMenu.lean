module

public import Winding.SwapBlocks

/-! # From local matrix powers to the exact normalizer of an exchange menu -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix
namespace Mott.Wind.Exchange
open Parcel
variable {S : Type} [Fintype S] [DecidableEq S] {p L J T a c k : ℕ} {r h t u H : ℝ}
  {R R' : Finset S} {x y v : S} {B : Matrix S S ℝ} {z : Strip S p T}
  {D E : Parcel S}


abbrev Path (S : Type) (T : ℕ) := Fin T → S → S

def paths (D : Parcel S) (T : ℕ) : Finset (Path S T) :=
  univ.filter fun d => (∀ j, Inside D.region (d j)) ∧
    Steps.finish id d = ⇑(swap D.left D.right)

def value (D : Parcel S) (B : Matrix S S ℝ) (h t : ℝ) (d : Path S T) :=
  Steps.weight (K D.region h t B) id d

def mass (D : Parcel S) (B : Matrix S S ℝ) (h t : ℝ) (T : ℕ) :=
  ∑ d ∈ paths D T, value D B h t d

theorem in_paths {d : Path S T} : d ∈ paths D T ↔
    (∀ j, Inside D.region (d j)) ∧ Steps.finish id d = ⇑(swap D.left D.right) := by
  simp only [paths,mem_filter,mem_univ,true_and]

theorem paths_sum (D : Parcel S) (B : Matrix S S ℝ) (h t : ℝ) (T : ℕ) :
    mass D B h t T = (K D.region h t B ^ T) id ⇑(swap D.left D.right) := by
  rw [← Steps.sum_end,mass,paths,sum_filter]
  refine sum_congr rfl fun d _ => ?_
  by_cases hd : ∀ j, Inside D.region (d j)
  · simp [hd,value]
  obtain ⟨i,hi⟩ := not_forall.mp hd
  rw [ite_eq_right (fun h => hi (h.1 i)),Steps.weight,
    prod_eq_zero (mem_univ i) (by simp [K,hi]),zero_mul]

def duration (a c k : ℕ) := 2*a*span c k

theorem path_price (ha : D.Reach B r a)
    (hb : ∀ x y, 0 ≤ B x y) (hd : ∀ x, B x x = 0) (hrv : ∀ x y, B x y = B y x)
    (ht : 0 ≤ t) (hr : 0 ≤ r) (hu : 0 ≤ u) (hw : u ≤ 1)
    (hc : 1 ≤ c*t) (hs : c*t ≤ 2) (hk : u ≤ k*r^2) (h : ℝ) :
    (u/128)^(2*a) ≤ mass D B h t (duration a c k) := by
  have hA := K_nonneg hb ht D.region h
  rw [paths_sum,duration,Nat.mul_comm (2*a),pow_mul (K _ _ _ _)]
  have he := via_access (A := K D.region h t B ^ span c k) (r := r) (B := B)
    (entries_pow_nonneg hA _)
    (fun π hp => Steps.wait_le hA (perm_rest hp hd h t).ge _)
    (fun _ x y hp hx hy hn hx' => block_lower hp hx hy hn hb hd ht hr hx'
      (by rwa [hrv y x]) hc hs hk h)
    (by positivity : 0 ≤ u/128) (by linarith) D.second (π := 1) (inside_id _) ha.1
  rw [mul_one] at he
  exact he

end Mott.Wind.Exchange
