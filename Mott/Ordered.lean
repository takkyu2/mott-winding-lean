module

public import Mott.Stage
public import Mathlib.Data.List.Sort

/-! # Indexing the ordered product by the active part of the clock -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

variable {ι τ γ : Type} {p : ℕ}


theorem flatten_cascade (z : List (List (Wiring p))) :
    z.flatten.reverse.prod = (z.map (fun l => l.reverse.prod)).reverse.prod := by
  induction z with
  | nil => rfl
  | cons l z ih => simp [ih]

theorem linear_array (w : Fin m → Fin n → E) :
    List.ofFn (fun k : Fin (m*n) => w (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) =
    (List.ofFn fun i => List.ofFn (w i)).flatten := by
  rw [List.ofFn_mul]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  have he (h : i.val*n+j.val < m*n) :
      (⟨i.val*n+j.val,h⟩ : Fin (m*n)) = finProdFinEquiv (i,j) := by
    apply Fin.ext
    change i.val*n+j.val = j.val + n*i.val
    ac_rfl
  rw [he,Equiv.symm_apply_apply]

theorem flat_cascade (w : Fin m → Fin n → Wiring p) :
    cascade (fun k : Fin (m*n) => w (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) =
      cascade (fun i => cascade (w i)) := by
  unfold cascade
  rw [linear_array,flatten_cascade,List.map_ofFn]; rfl

theorem filter_cascade (l : List E) (g : E → Wiring p) (a : E → Bool)
    (h : ∀ i, a i = false → g i = 1) :
    ((l.filter a).map g).reverse.prod = (l.map g).reverse.prod := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    cases he : a i <;> simp [he,ih,h i]

theorem cascade_subset (e : Fin n → Fin m) (he : StrictMono e)
    (g : Fin m → Wiring p) (h : ∀ i, (∀ k, i ≠ e k) → g i = 1) :
    cascade g = cascade (g ∘ e) := by
  let a := fun i => decide (∃ k, i = e k)
  let l := List.ofFn (id : Fin m → Fin m)
  have hh : l.filter a = List.ofFn e := by
    have hl : l.Pairwise (· < ·) := List.pairwise_ofFn.mpr (fun _ _ h => h)
    refine (hl.filter a).eq_of_mem_iff (List.pairwise_ofFn.mpr he) (fun i => ?_)
    simp [l,a,List.mem_ofFn,eq_comm]
  have ha : ∀ i, a i = false → g i = 1 := by
    intro i hi
    exact h i (fun k hk => by simp [a,show ∃ k, i = e k from ⟨k,hk⟩] at hi)
  have hf := filter_cascade l g a ha
  rw [hh,List.map_ofFn] at hf
  unfold l at hf
  rw [List.map_ofFn] at hf
  exact hf.symm

theorem Stage.compress (D : Stage ι τ p) (c : Toss ι) (e : τ ↪ Fin m)
    (a : Fin n ≃ τ) (ha : StrictMono (fun i => e (a i))) :
    cascade ((D.reindex e).stepAt c) = cascade (fun i => D.stepAt c (a i)) := by
  rw [cascade_subset _ ha _ (fun i hi => D.reindex_idle c e i (by
    intro t; obtain ⟨k,rfl⟩ := a.surjective t; exact hi k))]
  exact congrArg cascade (funext fun i => D.reindex_apply c e _)

end Mott
