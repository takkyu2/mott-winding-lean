module

public import Mott.TickRate

/-! # A short component seen from one site. Boundary and simultaneous cases are explicit. -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {S : Type} [Fintype S] [DecidableEq S] {K n m : ℕ} {z : Film S K n m}

variable [NeZero K]

theorem missing_layer (hs : (support z).card < m+1) (x : S) :
    ∃ j, (j,x) ∉ support z := by
  by_contra! he
  let f : Fin (m+1) ↪ Cell S m := ⟨fun j => (j,x),fun _ _ h => congrArg Prod.fst h⟩
  have h : univ.map f ⊆ support z := by
    intro c hc
    obtain ⟨j,_,rfl⟩ := mem_map.mp hc
    exact he j
  have hh : m+1 ≤ (support z).card := by simpa using card_le_card h
  omega

theorem outside_pair (hz : Closed z) (hs : (support z).card < m+1)
    {e f : LegOf z} (hn : e ≠ f) (he : moving z = {e,f}) {x : S}
    (hx : x ≠ fromSite e) (hy : x ≠ fromSite f) (j : Fin (m+1)) :
    (j,x) ∉ support z := by
  have ha := opposite hz hn he
  have hb := opposite hz hn.symm (he.trans (pair_comm _ _))
  have h₀ (t : Stamp n m) : input (atTime z t) x = initial z x := by
    simpa only [earlier,he,sum_pair hn,ha,hb,hx.symm,hy.symm,and_false,ite_false,add_zero]
      using timeline hz t x
  obtain ⟨l,hl⟩ := missing_layer hs x
  have hi : initial z x = 1 := (h₀ (l,0)).symm.trans (vacant_unit hl).1
  refine no_active (fun i => (h₀ _).trans hi) ?_
  intro t a k b ht _
  simp only [schedule,he,image_insert,image_singleton,mem_insert,mem_singleton,
    codeLeg,ha,hb,Prod.mk.injEq] at ht
  grind

theorem unit_around_two {G : Vicinity S} {x : S} {j : Fin (m+1)}
    (hz : Closed z) (hr : Routed G z) (hs : (support z).card < m+1)
    (ht : (moving z).card = 2) (hx : (j,x) ∈ support z)
    (h₀ : ∀ y ∈ G.hood x, (0,y) ∉ support z) :
    initial z = fun _ => 1 := by
  obtain ⟨e,f,hn,he,_,ha,_⟩ := two_order hz ht
  have hy : fromSite f ∈ G.hood (fromSite e) := by
    rw [← ha]
    exact hr _ _ _ _
  have hxy : x = fromSite e ∨ x = fromSite f :=
    or_iff_not_imp_left.mpr fun h => by_contra fun h' => outside_pair hz hs hn he h h' j hx
  funext v
  apply (vacant_unit (z := z) (j := 0) (x := v) _).1
  by_cases hv : v = fromSite e ∨ v = fromSite f
  · apply h₀
    rcases hxy with rfl|rfl <;> rcases hv with rfl|rfl <;>
      first | exact G.self _ | exact hy | exact G.flip hy
  exact outside_pair hz hs hn he (not_or.mp hv).1 (not_or.mp hv).2 0

namespace Trip
variable {L d : ℕ} {P : Trip (Site L) n m} {e : Edge L}

def blink (e : Edge L) (t : Stamp n m) : Trip (Site L) n m :=
  ⟨src e,dst e,t,t,0⟩

theorem blink_valid (hL : 3 ≤ L) (e : Edge L) (t : Stamp n m) : (blink e t).Valid := by
  refine ⟨edge_ne (by omega) e,le_rfl,?_⟩
  have he : (blink e t).b = (blink e t).a := rfl
  rw [he,count_a]
  exact Nat.zero_lt_one

theorem reconstruct (hp : P.Valid) (he : src e = P.x) (hf : dst e = P.y)
    (hs : P.area.card < d) :
    P = blink e P.a ∨ ∃ u : Detail n d, P = bell e P.a.1 u := by
  have ho := hp.order
  rcases eq_or_lt_of_le ho with ha|ha
  · left
    have hb := serial_injective ha
    have hk := hp.slot
    rw [← hb,count_a] at hk
    unfold blink
    rw [he,hf]
    cases P
    simp only at hb hk ⊢
    simp [hb,Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hk)]
  right
  have hle := layer_le_of_serial ha.le
  rw [area_size hp] at hs
  have hmul := Nat.mul_le_mul_left (n+1) (show P.b.1.val+1 ≤ P.a.1.val+d by omega)
  rw [Nat.mul_succ,Nat.mul_add,Nat.mul_comm (n+1) d] at hmul
  have hg : P.duration ≤ d*(n+1) := by
    unfold duration
    rw [serial_val,serial_val]
    omega
  have hpos : 0 < P.duration := Nat.sub_pos_of_lt ha
  let g : Fin (d*(n+1)) := ⟨P.duration - 1,by omega⟩
  let k : Fin 2 := ⟨P.k,hp.slot.trans_le (count_le _ _ _)⟩
  refine ⟨(P.a.2,g,k),?_⟩
  have hg' : serial P.a + (g.val + 1) = serial P.b := by
    simp only [g,duration]; omega
  unfold bell tripOn
  simp only [he,hf,Prod.mk.eta,hg',stampOf_serial,k]

end Trip
end Mott
