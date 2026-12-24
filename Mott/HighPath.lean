module

public import Mott.Rise

/-! # High paths cannot be trapped on a plateau -/

@[expose] public section
noncomputable section
open Classical Equiv Finset
namespace Mott

variable {ι : Type} [DecidableEq ι]

variable {α : Type} [Finite α] {x y : Toss ι} {P E T : Finset α}


namespace Switches
variable {Γ : Type} {D : Switches ι α} {H : Toss ι → Γ} {F : Finset ι}
  {i : ι} {a b : α}


inductive High (D : Switches ι α) (P : Finset α) (u : α → ℝ) (d : ℝ) (b : α) : α → Prop
  | last {z} (hv : d ≤ u z) (hl : D.Leads z b) : High D P u d b z
  | step {z w} (hv : d ≤ u z) (hl : D.Leads z w) (hw : w ∉ P)
      (ht : High D P u d b w) : High D P u d b z

omit [Finite α] in
theorem High.le {u : α → ℝ} {d : ℝ} (h : High D P u d b a) : d ≤ u a := by
  cases h <;> assumption

variable [Fintype ι] (C : Coins ι)

theorem Snapshot.high (hs : D.Snapshot H P x F) (hb : D.Built) {z : α}
    (hp : 0 < D.drain C H P T x z) :
    ∃ k ∈ T, D.High P (D.feed C H P T x) (D.drain C H P T x z) z k := by
  let _ := Fintype.ofFinite α
  let u := D.feed C H P T x
  let v := D.drain C H P T x
  let G := D.High P u (v z) z
  let A := univ.filter G
  have ha (k : α) : k ∈ A ↔ G k := by simp [A]
  have hne : A.Nonempty := by
    obtain ⟨b,hb'⟩ := (D.run x).surjective z
    have hh := hs.rise C hb T b
    rw [hb'] at hh
    rcases hh with h|⟨c,hc,hv⟩
    · exact ⟨b,(ha _).mpr (.last h.ge ⟨x,hb'⟩)⟩
    exact ⟨c,(ha _).mpr (.last hv.le hc)⟩
  obtain ⟨k,hk,hmax⟩ := exists_max_image A u hne
  have hg := (ha k).mp hk
  have hpos : 0 < u k := hp.trans_le hg.le
  obtain ⟨p,hp'⟩ := (hs.feed_live C hpos).arc
  have hstep (b : α) (hn : D.run x b ∉ P)
      (hg : G (D.run x b)) (he : u k = u (D.run x b)) : G b ∧ u k = u b := by
    have hd := hs.rise C hb T b
    rw [drain_feed C hn] at hd
    rcases hd with h|⟨c,hc,hh⟩
    · exact ⟨.step (hg.le.trans_eq h.symm) ⟨x,rfl⟩ hn hg,he.trans h.symm⟩
    have hl : G c := .step (hg.le.trans hh.le) hc hn hg
    exact (hh.not_ge ((hmax c ((ha _).mpr hl)).trans_eq he)).elim
  have back {w : α} (hw : Arc (D.run x) P p w) (hh : G w) (he : u k = u w) :
      G p ∧ u k = u p := by
    induction hw with
    | start => exact ⟨hh,he⟩
    | @pass b h hn ih => exact (hstep b hn hh he).elim ih
  obtain ⟨hg',he⟩ := back hp' hg rfl
  refine ⟨p,?_,hg'⟩
  by_contra hn
  have hu : u p = 0 := by rw [show u p = flag (p ∈ T) from feed_pin C hp'.mem D H T x,flag_zero hn]
  exact hpos.ne' (he.trans hu)

end Switches
end Mott
