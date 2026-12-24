module

public import Winding.Greedy
public import Mott.StrataGain

/-! # Averaging over a common offset cannot hide unsplit arcs -/

@[expose] public section
noncomputable section
open Classical Equiv Finset
namespace Mott.Wind

variable {p : ℕ} {f g : Wiring p} {i j x y a b : Fin p} {E : Finset (Fin p)}

theorem slit.refl (E : Finset (Fin p)) (f : Wiring p) (i : Fin p) : slit E f i i := by
  by_cases h : Live f E i
  · obtain ⟨a,ha⟩ := h.arc
    exact .inl ⟨_,ha,ha⟩
  exact .inr ⟨h,.rfl⟩

theorem slit.symm (h : slit E f i j) : slit E f j i := by
  rcases h with ⟨_,ha,hb⟩|⟨hn,hs⟩
  · exact .inl ⟨_,hb,ha⟩
  exact .inr ⟨mt (live_same hs).mpr hn,hs.symm⟩

theorem slit.trans (h : slit E f i j) (h' : slit E f j a) : slit E f i a := by
  rcases h with ⟨e,he,hx⟩|⟨hn,hs⟩ <;> rcases h' with ⟨u,hu,hy⟩|⟨hn',hs'⟩
  · exact .inl ⟨e,he,(hx.unique hu).symm ▸ hy⟩
  · exact (hn' hx.live).elim
  · exact (hn ((live_same hs).mpr hu.live)).elim
  exact .inr ⟨hn,hs.trans hs'⟩

def slitClass (E : Finset (Fin p)) (f : Wiring p) (i : Fin p) :=
  univ.filter (slit E f i)

theorem slit_eq : slitClass E f i = slitClass E f j ↔ slit E f i j := by
  constructor
  · intro he
    have hj : j ∈ slitClass E f j := mem_filter.mpr ⟨mem_univ _,slit.refl _ _ _⟩
    exact (mem_filter.mp (he.symm ▸ hj : j ∈ slitClass E f i)).2
  intro h
  ext x
  simp only [slitClass,mem_filter,mem_univ,true_and]
  exact ⟨h.symm.trans,h.trans⟩

variable {S U V ι α : Type} [Fintype S] [Fintype U] [Fintype V] [Fintype ι]
  [NeZero p] {n : Occ S p} {q : Tip S p} {ok : S → Prop}
  {e : Fin p ↪ α} {g : U → S} {T : Finset α}
  {A : ι → Weighted S} {x : ι × V → U → S} {c d : ℝ} {δ : ℝ}

def unsplit (E : Finset (Fin p)) (q : Tip S p) (x y : S) :=
  flag (q.Seen x ∧ q.Seen y ∧ slit E q.2 (resident q.1 x) (resident q.1 y))

def arcMass (E : Finset (Fin p)) (q : Tip S p) (A : Weighted S) :=
  A.eval fun x => A.eval (unsplit E q x)

def arcCoord (E : Finset (Fin p)) (q : Tip S p) (x : S) (C : Finset (Fin p)) :=
  flag (q.Seen x ∧ slitClass E q.2 (resident q.1 x) = C)

theorem arcCoord_prod (E : Finset (Fin p)) (q : Tip S p) (x y : S) :
    ∑ C, arcCoord E q x C * arcCoord E q y C = unsplit E q x y := by
  rw [sum_eq_single_of_mem (slitClass E q.2 (resident q.1 x)) (mem_univ _)]
  · by_cases hx : q.Seen x
    · simp only [arcCoord,hx,true_and,flag_one trivial,one_mul,slit_eq,unsplit]
      exact congrArg flag (propext (and_congr_right fun _ => ⟨slit.symm,slit.symm⟩))
    simp [arcCoord,unsplit,hx,flag]
  intro C _ hn
  simp [arcCoord,hn.symm,flag]

theorem arcMass_square (E : Finset (Fin p)) (q : Tip S p) (A : Weighted S) :
    arcMass E q A = ∑ C, (A.eval fun x => arcCoord E q x C)^2 := by
  simp only [sq,← A.eval_right,← A.eval_mul,← A.eval_sum,arcCoord_prod,arcMass]

def arcHits (E : Finset (Fin p)) (A : ι → Weighted S) (q : Tip S p) :=
  (unif ι).eval fun i => arcMass E q (A i)

theorem arc_mix [Nonempty V] (h : Strata A x) (E : Finset (Fin p)) (q : Tip S p) :
    arcHits E A q ≤ (unif (ι × V)).eval fun w =>
      (unif U).eval fun u => (unif U).eval fun v => unsplit E q (x w u) (x w v) := by
  let R := fun w => (unif U).push (x w)
  have he (f : S → ℝ) (i : ι) :
      (A i).eval f = (unif V).eval fun v => (R (i,v)).eval f := by
    simp only [R,Weighted.push_eval,h.cover]
  rw [arcHits,unif_prod]
  refine (unif ι).eval_mono fun i _ => ?_
  have hr (v) : (unif U).eval (fun u => (unif U).eval
      fun j => unsplit E q (x (i,v) u) (x (i,v) j)) = arcMass E q (R (i,v)) := by
    simp only [R,arcMass,Weighted.push_eval]
  simp only [hr,arcMass_square,he,Weighted.eval_sum]
  exact sum_le_sum fun C _ => (unif V).square_mean (unif_total _) _

end Mott.Wind
