module

public import Winding.LineAccess

/-! # Backward traversal of a partial calendar, including gaps between observations -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Back
set_option synthInstance.maxSize 512

open Chime
variable {T N M V R k j l : ℕ} {x y z : Site T} {w w' : List (Chime T)}
  {t : Stamp N M} {hist : Stamp N M → Chime T}

theorem split_route (h : Travels (w++w') x y k) :
    ∃ z a b, Travels w x z a ∧ Travels w' z y b ∧ k = a+b := by
  induction w generalizing x k with
  | nil => exact ⟨x,0,k,.nil _,h,(zero_add _).symm⟩
  | cons c w ih =>
    rw [List.cons_append] at h
    cases h with
    | step d h =>
      obtain ⟨z,a,b,h₁,h₂,rfl⟩ := ih h
      exact ⟨z,_,b,.step d h₁,h₂,(add_assoc _ _ _).symm⟩

theorem join (h : Slow w j) (g : Slow w' l) : Slow (w++w') (j+l) := by
  intro x y k ht
  obtain ⟨z,a,b,h₁,h₂,rfl⟩ := split_route ht
  exact Nat.add_le_add (h _ _ _ h₁) (g _ _ _ h₂)

theorem flat (W : List (List (Chime T))) (hs : ∀ w ∈ W, Slow w V) :
    Slow W.flatten (W.length*V) := by
  induction W with
  | nil =>
    intro x y k h
    cases h
    simp
  | cons w W ih =>
    rw [List.flatten_cons,List.length_cons,Nat.succ_mul,add_comm]
    exact join (hs _ (by simp)) (ih (fun u hu => hs _ (List.mem_cons_of_mem _ hu)))

def whole (hist : Stamp N M → Chime T) :=
  List.ofFn (fun i : Fin ((M+1)*(N+1)) => hist (finProdFinEquiv.symm i))

theorem slow (h : ∀ i, Slow (forwardList hist i) V) :
    Slow (whole hist) ((M+1)*V) := by
  have he : whole hist = (List.ofFn (forwardList hist)).flatten :=
    linear_array (fun i j => hist (i,j))
  rw [he]
  have hh := flat (List.ofFn (forwardList hist)) (V := V) (by
    intro w hw
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw
    exact h i)
  simpa using hh

theorem cut_length (hist : Stamp N M → Chime T) (t : Stamp N M) :
    serial t < (whole hist).length := by
  rw [whole,List.length_ofFn]
  exact (finProdFinEquiv t).isLt

theorem at_time (hist : Stamp N M → Chime T) (t : Stamp N M) :
    (whole hist)[serial t]'(cut_length hist t) = hist t := by
  simp only [whole,List.getElem_ofFn]
  change hist (finProdFinEquiv.symm (finProdFinEquiv t)) = _
  rw [symm_apply_apply]

theorem less (h : Slow w V) (a : ℕ) : Slow (w.drop a) V := by
  apply h.short
  exact ⟨w.take a,[],by simp⟩

theorem extend (ht : Travels (w.drop k) x y j) (hl : l ≤ k) :
    ∃ a, j ≤ a ∧ Travels (w.drop l) x y a := by
  obtain ⟨n,hn⟩ := idle_route ((w.drop l).take (k-l)) x
  have he : w.drop l = (w.drop l).take (k-l) ++ w.drop k := by
    have hh := List.take_append_drop (k-l) (w.drop l)
    rw [List.drop_drop,Nat.add_sub_of_le hl] at hh
    exact hh.symm
  exact ⟨_,Nat.le_add_left j n,by rw [he]; exact hn.join ht⟩

theorem prepend (ht : Travels ((whole hist).drop k) x y j) (hl : serial t < k)
    (hm : meets (hist t) x) (d : Bool) :
    ∃ a, j+1 ≤ a ∧ Travels ((whole hist).drop (serial t)) (act (hist t) d x) y a := by
  obtain ⟨a,ha,hq⟩ := extend ht (show serial t+1 ≤ k from hl)
  have hh := Travels.step (x := act (hist t) d x) (c := hist t) d
    (by rw [act_self]; exact hq : Travels ((whole hist).drop (serial t+1))
      (act (hist t) d (act (hist t) d x)) y a)
  rw [toll_same,Chime.toll,ite_eq_left hm] at hh
  refine ⟨1+a,by omega,?_⟩
  rw [List.drop_eq_getElem_cons (cut_length _ _),at_time]
  exact hh

end Mott.Wind.Back
