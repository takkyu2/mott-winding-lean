module

public import Winding.Ready

/-! # One physical transposition removes one label from a cover -/

@[expose] public section
noncomputable section
open Classical Equiv Finset
namespace Mott.Wind
set_option synthInstance.maxSize 512

variable {S ι : Type} [Fintype S] {p : ℕ} [NeZero p] {E : Finset (Fin p)}
  {q : Tip S p} {k m : ℕ} {x y : S} {Z η α τ δ : ℝ}
  {Q : Weighted (Tip S p × ι)} {A B C : ι → Weighted S}
  {G : ℕ} {Y : Site G → ι → Weighted S}

variable {a b i j : Fin p} {f g : Wiring p} {n : ℕ} {X U : Weighted S}

def Witness (E : Finset (Fin p)) (δ τ : ℝ) (n : ℕ) (q : Tip S p) (a b : Fin p)
    (X U : Weighted S) : Prop :=
  ¬ q.2.SameCycle a b ∧ ∃ F : Finset (Fin p), F ⊆ E ∧ F.card ≤ n+1 ∧
    1-δ ≤ X.eval (touched F q) ∧ (∀ c ∈ F, τ ≤ U.eval (touched {c} q)) ∧ a ∈ F ∧ b ∈ F

def siteSwap (q : Tip S p) (x y : S) : Tip S p :=
  (q.1,q.2 * (if q.Seen x ∧ q.Seen y ∧ x ≠ y then swap (resident q.1 x) (resident q.1 y) else 1))

theorem siteSwap_parcel (q : Tip S p) (D : Parcel S) : siteSwap q D.left D.right = D.act q := by
  simp only [siteSwap,Parcel.act,Parcel.op,Parcel.Active,Tip.Seen]
  congr 3

theorem find_witness (h : Ready E δ τ (n+1) q X U) (hh : ¬ Ready E δ τ n q X U)
    (hn : 0 < n) : ∃ a ∈ E, ∃ b ∈ E, Witness E δ τ n q a b X U := by
  obtain ⟨F,hF,hc,ht,hu⟩ := h
  have hf : n < F.card := lt_of_not_ge fun he => hh ⟨F,hF,he,ht,hu⟩
  obtain ⟨a,ha⟩ := card_pos.mp (hn.trans hf)
  by_cases hs : ∀ b ∈ F, q.2.SameCycle a b
  · exfalso
    refine hh ⟨{a},singleton_subset_iff.mpr (hF ha),by rw [card_singleton]; omega,ht.trans ?_,
      fun b hb => hu b ((singleton_subset_iff.mpr ha) hb)⟩
    refine X.eval_mono fun x _ => flag_mono ?_
    rintro ⟨hx,b,hb,hr⟩
    exact ⟨hx,a,mem_singleton_self _,(hs b hb).trans hr⟩
  push Not at hs
  obtain ⟨b,hb,hne⟩ := hs
  exact ⟨a,hF ha,b,hF hb,hne,F,hF,hc,ht,hu,ha,hb⟩

omit [NeZero p] in
theorem join_mono (h : FlipAt f g i j) (hn : ¬ f.SameCycle i j)
    (hs : f.SameCycle a b) : g.SameCycle a b := by
  by_cases ha : a ∈ orbit f i ∪ orbit f j
  · have hb : b ∈ orbit f i ∪ orbit f j := by
      rcases mem_union.mp ha with he|he
      · exact mem_union_left _ (mem_orbit.mpr ((mem_orbit.mp he).trans hs))
      exact mem_union_right _ (mem_orbit.mpr ((mem_orbit.mp he).trans hs))
    rw [← h.orbits_join hn] at ha hb
    exact (mem_orbit.mp ha).symm.trans (mem_orbit.mp hb)
  rw [← mem_orbit,← h.outside ha]
  exact mem_orbit.mpr hs

theorem turned {q : Tip S p} (hn : ¬ q.2.SameCycle a b)
    (hx : q.Seen x ∧ Live q.2 {a} (resident q.1 x))
    (hy : q.Seen y ∧ Live q.2 {b} (resident q.1 y)) :
    (siteSwap q x y).2.SameCycle a b ∧
      ∀ i j, q.2.SameCycle i j → (siteSwap q x y).2.SameCycle i j := by
  have ha : q.2.SameCycle a (resident q.1 x) := by simpa [Live] using hx.2
  have hb : q.2.SameCycle b (resident q.1 y) := by simpa [Live] using hy.2
  have he : ¬ q.2.SameCycle (resident q.1 x) (resident q.1 y) :=
    fun h => hn (ha.trans (h.trans hb.symm))
  have hd : x ≠ y := by rintro rfl; exact he .rfl
  have hf : FlipAt q.2 (siteSwap q x y).2 (resident q.1 x) (resident q.1 y) := by
    simp only [siteSwap,ite_eq_left (show q.Seen x ∧ q.Seen y ∧ x ≠ y from ⟨hx.1,hy.1,hd⟩)]
    exact exchange_flip _ _ _
  exact ⟨(join_mono hf he ha).trans ((hf.join he).same.symm.trans (join_mono hf he hb.symm)),
    fun _ _ => join_mono hf he⟩

theorem Witness.complete (h : Witness E δ τ n q a b X U)
    (hx : q.Seen x ∧ Live q.2 {a} (resident q.1 x))
    (hy : q.Seen y ∧ Live q.2 {b} (resident q.1 y)) :
    Ready E δ τ n (siteSwap q x y) X U := by
  obtain ⟨hs,F,hF,hc,ht,hu,ha,hb⟩ := h
  obtain ⟨hab,hm⟩ := turned hs hx hy
  have hn : a ≠ b := fun he => hs (he ▸ Perm.SameCycle.rfl)
  refine ⟨F.erase b,(erase_subset _ _).trans hF,by rw [card_erase_of_mem hb]; omega,
    ht.trans (X.eval_mono fun z _ => flag_mono ?_),fun c h' =>
      (hu c (mem_of_mem_erase h')).trans (U.eval_mono fun z _ => flag_mono ?_)⟩
  · rintro ⟨hz,c,hc',he⟩
    by_cases hcb : c = b
    · subst c
      exact ⟨hz,a,mem_erase.mpr ⟨hn,ha⟩,hab.trans (hm _ _ he)⟩
    exact ⟨hz,c,mem_erase.mpr ⟨hcb,hc'⟩,hm _ _ he⟩
  rintro ⟨hz,d,hd,he⟩
  exact ⟨hz,d,hd,hm _ _ he⟩

end Mott.Wind
