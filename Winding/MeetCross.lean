module

public import Winding.MeetOther

/-! # A trajectory in any setting meets a retained trajectory of the reference setting -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Meeting
set_option synthInstance.maxSize 512

open Chime
variable {L n a k N M p : ℕ} {x y z : Site L} {e : Edge L}
  {u v w s t u' v' w' : List (Ringing L)} {r r' : Ringing L}
  {A : Finset (Site L)} {X : Fin k → Site L}

theorem dispersed_owners [NeZero L] (hL : 2 ≤ L) (ha : 0 < a)
    (hA : ∀ z ∈ A, ∃ i, X i = z)
    (hd : disperse (1024*a) X u) (hs : Slow (v.map Prod.fst) (256*a)) (e : Edge L) :
    owner (u++v) (src e) ∉ A ∨ owner (u++v) (dst e) ∉ A := by
  by_contra! he
  obtain ⟨i,hi⟩ := hA _ he.1
  obtain ⟨j,hj⟩ := hA _ he.2
  have hn : X i ≠ X j := by
    rw [hi,hj]
    exact (ride (u++v)).symm.injective.ne (edge_ne hL e)
  have ht := hd i j hn 0
  rw [hi,hj,owner_append,owner_append,ride_owner,ride_owner] at ht
  have hx := slow_owner hs (src e)
  have hy := slow_owner hs (dst e)
  have he' : separation (src e) (dst e) ≤ 1 := by
    simpa using (cubic_sep (src e) (cubicGraph_edge e)).2
  have h₁ := sep_triangle (owner v (src e)) (src e) (dst e)
  have h₂ := sep_triangle (owner v (src e)) (dst e) (owner v (dst e))
  rw [sep_symm] at hx
  have := ht.trans_le (ring_le _ _ _)
  omega

def cross (w w' : List (Ringing L)) (x y : Site L) :=
  ∃ s r t s' r' t', w = s++r::t ∧ w' = s'++r'::t' ∧ agrees s s' ∧ r.1 = r'.1 ∧
    meets r.1 (ride s x) ∧ meets r'.1 (ride s' y)

theorem crossing [NeZero L] (hL : 2 ≤ L) (ha : 0 < a)
    (hd : Every L k a (1024*a) w) (hA : A.card ≤ k) (hc : agrees w w') (y : Site L) :
    ∃ x ∉ A, cross w w' x y := by
  obtain ⟨X,hX⟩ := list_people y hA
  obtain ⟨u,v,t,rfl,hu,hv⟩ := hd X
  obtain ⟨uv',t',rfl,h₁,_⟩ := hc.split
  obtain ⟨u',v',rfl,h₀,h₂⟩ := h₁.split
  have hh : Seen (v'.map Prod.fst) := by rw [← show v.map Prod.fst = _ from h₂]; exact hv.2
  obtain ⟨l',q',z',he',h₃⟩ := seen_hit hh (ride u' y)
  have hh' := agrees.pivot (he' ▸ h₂ : agrees v (l'++q'::z'))
  obtain ⟨l,q,z,he,h₄,h₅⟩ := hh'
  have hm : ∃ e, q.1 = some e := by
    cases h : q.1 with
    | none => rw [← h₅,h] at h₃; contradiction
    | some e => exact ⟨e,rfl⟩
  obtain ⟨e,heq⟩ := hm
  have hx : ∃ x ∉ A, meets q.1 (ride (u++l) x) := by
    rcases dispersed_owners hL ha hX hu (slow_left hv.1 he) e with h|h
    · exact ⟨_,h,by rw [ride_owner,heq]; exact .inl rfl⟩
    exact ⟨_,h,by rw [ride_owner,heq]; exact .inr rfl⟩
  obtain ⟨x,hx,hx'⟩ := hx
  refine ⟨x,hx,(u++l),q,z++t,(u'++l'),q',z'++t',by rw [he]; simp,
    by rw [he']; simp,?_,h₅,hx',by rwa [ride_append,Perm.mul_apply]⟩
  exact h₀.prepend h₄

end Mott.Wind.Meeting
