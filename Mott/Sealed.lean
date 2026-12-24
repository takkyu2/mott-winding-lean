module

public import Mott.Splice

/-! # Spacetime components respect every time cut, including empty sites -/

@[expose] public section
noncomputable section
open Classical Finset
namespace Mott

variable {S : Type} [Fintype S] [DecidableEq S] {K n m : ℕ} [NeZero K]
   {G : Vicinity S} {A D : Finset (Cell S m)} {z u : Film S K n m}
   {j l : Fin (m+1)} {x : S}

theorem vacant_row (hx : (j,x) ∉ support z) (i : Fin (n+1)) : z j i x = idle x :=
  ((not_active.mp (mt mem_support.mpr hx)) i).1

theorem vacant_unit (hx : (j,x) ∉ support z) :
    beginTape (z j) x = 1 ∧ endTape (z j) x = 1 := by
  have h := not_active.mp (mt mem_support.mpr hx)
  exact ⟨(h.unit _).1,(h.unit _).2⟩

theorem hop_active {i : Fin (n+1)} {k : Fin (z j i x).1.val}
    (he : (z j i x).2 k ≠ x) :
    (j,x) ∈ support z ∧ (j,(z j i x).2 k) ∈ support z := by
  constructor
  · rw [mem_support, mem_active]
    exact fun hc => he (((idle_iff _ _).mp (hc i).1).2 k)
  · rw [mem_support, mem_active]
    intro hc
    have h := (inward_zero _ _).mp (hc i).2 x he.symm
    exact (send_zero _ _).mp h k rfl

omit [Fintype S] in
theorem sealed_iff_mem {c d : Cell S m} (hs : (G.cylinder m).Sealed D A)
    (hc : c ∈ D) (hd : d ∈ D) (he : d ∈ (G.cylinder m).hood c) : c ∈ A ↔ d ∈ A :=
  ⟨fun h => hs _ h _ hd he, fun h => hs _ h _ hc ((G.cylinder m).flip he)⟩

theorem isolated_of_sealed (hr : Routed G z) (h : support z ⊆ D)
    (hs : (G.cylinder m).Sealed D A) : Isolated A z := by
  intro j i a k
  by_cases he : (z j i a).2 k = a
  · rw [he]
  obtain ⟨h1,h2⟩ := hop_active he
  exact sealed_iff_mem hs (h h1) (h h2) (G.spatial (hr j i a k) j)

theorem sealed_cross (hz : support z ⊆ D) (hu : support u ⊆ D)
    (hs : (G.cylinder m).Sealed D A) (he : (l,x) ∈ (G.cylinder m).hood (j,x))
    (hd : ¬ ((j,x) ∈ A ↔ (l,x) ∈ A)) (hj : endTape (z j) x = beginTape (z l) x)
    (hl : endTape (u j) x = beginTape (u l) x) :
    beginTape (z l) x = beginTape (u l) x := by
  by_cases hh : (l,x) ∈ D
  · have ha : (j,x) ∉ D := fun h => hd (sealed_iff_mem hs h hh he)
    rw [← hj, ← hl, (vacant_unit (mt (fun k => hz k) ha)).2,
      (vacant_unit (mt (fun k => hu k) ha)).2]
  · rw [(vacant_unit (mt (fun k => hz k) hh)).1, (vacant_unit (mt (fun k => hu k) hh)).1]

theorem spliced_boundary (hz : support z ⊆ D) (hu : support u ⊆ D)
    (rz : Routed G z) (ru : Routed G u)
    (hs : (G.cylinder m).Sealed D A) (he : (l,x) ∈ (G.cylinder m).hood (j,x))
    (hj : endTape (z j) x = beginTape (z l) x)
    (hl : endTape (u j) x = beginTape (u l) x) :
    endTape (splice A z u j) x = beginTape (splice A z u l) x := by
  unfold endTape beginTape
  rw [splice_arrive (isolated_of_sealed rz hz hs) (isolated_of_sealed ru hu hs), splice_input]
  unfold endTape beginTape at hj hl
  rw [hj,hl]
  by_cases e : (j,x) ∈ A ↔ (l,x) ∈ A
  · simp only [e]
  have hv := sealed_cross hz hu hs he e hj hl
  unfold beginTape at hv
  rw [hv, ite_self, ite_self]

def Valid (z : Film S K n m) : Prop := Matched z ∧ ∀ j, Linked (z j)

theorem splice_valid (hz : support z ⊆ D) (hu : support u ⊆ D)
    (rz : Routed G z) (ru : Routed G u) (hs : (G.cylinder m).Sealed D A)
    (vz : Valid z) (vu : Valid u) : Valid (splice A z u) := by
  refine ⟨fun i => funext fun a => ?_, fun j => splice_linked
    (isolated_of_sealed rz hz hs) (isolated_of_sealed ru hu hs) j (vz.2 _) (vu.2 _)⟩
  exact spliced_boundary hz hu rz ru hs (G.consecutive a i)
    (congrFun (vz.1 i) a) (congrFun (vu.1 i) a)

def Closed (z : Film S K n m) : Prop := Valid z ∧ finalCount z = initial z

theorem splice_closed (hz : support z ⊆ D) (hu : support u ⊆ D)
    (rz : Routed G z) (ru : Routed G u) (hs : (G.cylinder m).Sealed D A)
    (vz : Closed z) (vu : Closed u) : Closed (splice A z u) := by
  refine ⟨splice_valid hz hu rz ru hs vz.1 vu.1, funext fun x => ?_⟩
  exact spliced_boundary hz hu rz ru hs (G.periodic x m)
    (congrFun vz.2 x) (congrFun vu.2 x)

omit [Fintype S] [DecidableEq S] in
theorem blank_routed (G : Vicinity S) : Routed G (blank (K := K) (n := n) (m := m)) :=
  fun _ _ x _ => G.self x

omit [Fintype S] [DecidableEq S] in
theorem blank_input (j : Fin (m+1)) (i : Fin (n+1)) (x : S) :
    input (blank (K := K) j i) x = 1 := rfl

theorem blank_arrive (j : Fin (m+1)) (i : Fin (n+1)) (x : S) :
    arrive (blank (K := K) j i) x = 1 := ((blank_clear j x).unit i).2

theorem blank_closed : Closed (blank (S := S) (K := K) (n := n) (m := m)) :=
  ⟨⟨fun _ => funext (fun _ => blank_arrive _ _ _),
    fun _ _ => funext fun _ => blank_arrive _ _ _⟩, funext fun _ => blank_arrive _ _ _⟩

theorem restrict_closed (rz : Routed G z) (hs : (G.cylinder m).Sealed (support z) A)
    (vz : Closed z) : Closed (restrictTo A z) :=
  splice_closed (Subset.refl _) (by simp) rz (blank_routed _) hs vz blank_closed

end Mott
