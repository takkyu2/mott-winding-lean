module

public import Winding.ShellTotal

/-! # Following the same encounter schedule with two different settings -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Meeting
set_option synthInstance.maxSize 512

open Chime
variable {L n a k N M p : ℕ} {x y z : Site L} {e : Edge L}
  {u v w s t u' v' w' : List (Ringing L)} {r r' : Ringing L}
  {A : Finset (Site L)} {X : Fin k → Site L}

def agrees (w w' : List (Ringing L)) := w.map Prod.fst = w'.map Prod.fst

theorem agrees.length (h : agrees w w') : w.length = w'.length := by
  simpa using congrArg List.length h

theorem agrees.prepend (h : agrees u u') (h' : agrees v v') : agrees (u++v) (u'++v') := by
  unfold agrees at *
  rw [List.map_append,List.map_append,h,h']

theorem agrees.split (h : agrees (u++v) w') :
    ∃ u' v', w' = u'++v' ∧ agrees u u' ∧ agrees v v' := by
  refine ⟨w'.take u.length,w'.drop u.length,(List.take_append_drop _ _).symm,?_,?_⟩
  · unfold agrees at *
    rw [List.map_append] at h
    rw [List.map_take,← h,← List.length_map (f := Prod.fst) (as := u)]
    exact (List.take_left).symm
  unfold agrees at *
  rw [List.map_append] at h
  rw [List.map_drop,← h,← List.length_map (f := Prod.fst) (as := u)]
  exact (List.drop_left).symm

theorem agrees.pivot (h : agrees w (s++r'::t)) :
    ∃ u r v, w = u++r::v ∧ agrees u s ∧ r.1 = r'.1 := by
  obtain ⟨u,_ | ⟨r,v⟩,hu,hs,hv⟩ := agrees.split (show agrees (s++r'::t) w from Eq.symm h)
  · have := hv.length
    simp at this
  exact ⟨_,_,_,hu,Eq.symm hs,(List.cons.inj hv).1.symm⟩

theorem hit_some (h : ∃ r ∈ w, meets r.1 x) :
    ∃ s r t, w = s++r::t ∧ meets r.1 (ride s x) := by
  induction w with
  | nil => simp at h
  | cons r w ih =>
    by_cases hr : meets r.1 x
    · exact ⟨[],r,w,rfl,hr⟩
    obtain ⟨s,q,t,rfl,hm⟩ := ih (by
      obtain ⟨q,hq,h₁⟩ := h
      exact ⟨q,(List.mem_cons.mp hq).resolve_left (by rintro rfl; contradiction),h₁⟩)
    refine ⟨r::s,q,t,rfl,?_⟩
    simpa only [ride,Perm.mul_apply,ringAct,Chime.stay hr] using hm

theorem seen_hit (hs : Seen (w.map Prod.fst)) (x : Site L) :
    ∃ s r t, w = s++r::t ∧ meets r.1 (ride s x) := by
  obtain ⟨r,hr,he⟩ := List.mem_map.mp (hs (x,0,true))
  exact hit_some ⟨_,hr,by rw [he]; exact .inl rfl⟩

theorem meeting_near (hx : meets r.1 x) (hy : meets r.1 y) : separation x y ≤ 1 := by
  obtain ⟨_|e,b⟩ := r
  · contradiction
  have he : separation (src e) (dst e) ≤ 1 := by
    simpa using (cubic_sep (src e) (cubicGraph_edge e)).2
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> try rw [sep_self]
  · exact Nat.zero_le _
  · exact he
  · exact (sep_symm _ _).trans_le he
  exact Nat.zero_le _

end Mott.Wind.Meeting
