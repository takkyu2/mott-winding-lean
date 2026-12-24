module

public import Mott.TripWeight
public import Mathlib.Order.Interval.Finset.Fin

/-! # The exact spacetime support of a two-hop film -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {S : Type} [Fintype S] [DecidableEq S] {K n m : ℕ} {z : Film S K n m}

variable [NeZero K]

theorem jump_active {t : Stamp n m} {x y : S} {k : ℕ} (h : (t,x,k,y) ∈ schedule z) :
    (t.1,x) ∈ support z ∧ (t.1,y) ∈ support z := by
  obtain ⟨hn,hk,rfl⟩ := mem_schedule.mp h
  exact hop_active (z := z) (i := t.2) (k := ⟨k,hk⟩) hn

theorem no_active {j : Fin (m+1)} {x : S}
    (hu : ∀ i, input (atTime z (j,i)) x = 1)
    (hm : ∀ t : Stamp n m, ∀ a k b, (t,a,k,b) ∈ schedule z → t.1 = j → a ≠ x ∧ b ≠ x) :
    (j,x) ∉ support z := by
  rw [mem_support,mem_active,not_not]
  intro i
  refine ⟨(idle_iff _ _).mpr ⟨hu i,fun k => ?_⟩,?_⟩
  · by_contra hn
    exact (hm (j,i) x k.val _ (mem_schedule.mpr ⟨hn,k.isLt,rfl⟩) rfl).1 rfl
  rw [inward_zero]
  intro a ha
  rw [send_zero]
  intro k he
  exact (hm (j,i) a k.val x (mem_schedule.mpr ⟨ha.symm,k.isLt,he⟩) rfl).2 rfl

namespace Trip
variable {P : Trip S n m}

def area (P : Trip S n m) : Finset (Cell S m) :=
  Icc P.a.1 P.b.1 ×ˢ {P.x,P.y}

omit [Fintype S] in
theorem mem_area {j : Fin (m+1)} {v : S} :
    (j,v) ∈ P.area ↔ (P.a.1 ≤ j ∧ j ≤ P.b.1) ∧ (v = P.x ∨ v = P.y) := by
  simp [area]

theorem Fits.support_eq (hz : P.Fits z) (hp : P.Valid) : support z = P.area := by
  have hle := layer_le_of_serial hp.order
  have hd := hp.diff
  ext ⟨j,x⟩
  rw [mem_area]
  constructor
  · intro hc
    by_contra hn
    apply no_active _ _ hc
    · intro i
      rw [hz.input_at hd hp.order,count]
      split
      · rename_i ht
        have hs : P.a.1 ≤ j := layer_le_of_serial ht.1.le
        have ht' : j ≤ P.b.1 := layer_le_of_serial ht.2
        split_ifs <;> grind
      rfl
    intro t a k b he he'
    simp only [hz.2.2,marks,mem_insert,mem_singleton,first,last,Prod.mk.injEq] at he
    grind
  rintro ⟨⟨ha,hb⟩,hx⟩
  rcases eq_or_lt_of_le ha with rfl|ha
  · have hf : (P.a,P.x,0,P.y) ∈ schedule z := by rw [hz.2.2]; exact mem_insert_self _ _
    rcases hx with rfl|rfl
    · exact (jump_active hf).1
    · exact (jump_active hf).2
  have hi : P.inside (j,0) := by
    constructor
    · exact lt_of_not_ge fun h => not_le.mpr ha (layer_le_of_serial h)
    rw [serial_val,serial_val,Fin.val_zero,zero_add]
    exact (Nat.mul_le_mul_left _ (show j.val ≤ P.b.1.val from hb)).trans
      (Nat.le_add_left _ _)
  apply hit_input (t := (j,0))
  rw [hz.input_at hd hp.order,count,ite_eq_left hi]
  rcases hx with rfl|rfl <;> simp [hd]

omit [Fintype S] in
theorem area_size (hp : P.Valid) :
    P.area.card = (P.b.1.val + 1 - P.a.1.val) * 2 := by
  rw [area,card_product,Fin.card_Icc,card_pair hp.diff]

omit [Fintype S] in
theorem area_connected (hp : P.Valid) {G : Vicinity S} (hg : P.y ∈ G.hood P.x) :
    (G.cylinder m).Connected P.area := by
  have hle := layer_le_of_serial hp.order
  have hv (j : Fin (m+1)) (hj : P.a.1 ≤ j) (hj' : j ≤ P.b.1) :
      (j,P.x) ∈ P.area ∧ (j,P.y) ∈ P.area :=
    ⟨mem_area.mpr ⟨⟨hj,hj'⟩,Or.inl rfl⟩,mem_area.mpr ⟨⟨hj,hj'⟩,Or.inr rfl⟩⟩
  refine ⟨⟨_,(hv _ le_rfl hle).1⟩,?_⟩
  intro u hu B hs hb
  have hall (c : Cell S m) (hc : c ∈ P.area) :
      c ∈ B ↔ (P.a.1,P.x) ∈ B := by
    obtain ⟨j,v⟩ := c
    obtain ⟨⟨ha,hb'⟩,hx⟩ := mem_area.mp hc
    have hsp : (j,v) ∈ B ↔ (j,P.x) ∈ B := by
      rcases hx with rfl|rfl
      · exact Iff.rfl
      exact (sealed_iff_mem hs (hv j ha hb').1 (hv j ha hb').2 (G.spatial hg j)).symm
    rw [hsp]
    clear hx hc hsp
    induction j using Fin.induction with
    | zero =>
      have he : P.a.1 = 0 := le_antisymm ha (Fin.zero_le _)
      rw [he]
    | succ i ih =>
      rcases eq_or_lt_of_le ha with h|h
      · rw [h]
      have hi : P.a.1 ≤ i.castSucc := Nat.le_of_lt_succ h
      have hj : i.castSucc ≤ P.b.1 := Fin.castSucc_lt_succ.le.trans hb'
      exact (sealed_iff_mem hs (hv _ hi hj).1 (hv _ ha hb').1
        (G.consecutive P.x i)).symm.trans (ih hi hj)
  exact fun c hc => (hall c hc).mpr ((hall u hu).mp (hb u hu (mem_singleton_self _)))

theorem Fits.object (hz : P.Fits z) (hp : P.Valid) {G : Vicinity S} (hg : P.y ∈ G.hood P.x) :
    z ∈ (catalog G K n m).objects univ := by
  apply (Catalogue.mem_objects _).mpr
  refine ⟨subset_univ _,?_⟩
  change (G.cylinder m).Connected (support z)
  rw [hz.support_eq hp]
  exact area_connected hp hg

end Trip
end Mott
