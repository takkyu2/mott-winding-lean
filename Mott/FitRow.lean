module

public import Mott.RowDebit

/-! # Realizing the local spatial comparison on a clocked circuit -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

open BoxGrid Chime
open scoped Fin.NatCast
variable {ι : Type} [DecidableEq ι] {p N M H B R W a d b K S : ℕ}
  {x y X Z : Point} {z v : Port p N M} {i : Fin (M+1)}
  {T E₀ P : Finset (Port p N M)} {c : Toss ι} {Y : Survey (Port p N M)}

namespace Atlas
variable {F : Atlas ι p N M H} {A : Point → Prop}


def tolerance (K : ℕ) := 54*K + 2

structure FitRow (F : Atlas ι p N M H) (B K a : ℕ)
    (P : Finset (Port p N M)) (c : Toss ι) (i : Fin (M+1)) (X : Point) : Prop where
  sound : F.Sound B X
  sparse : F.quiet P c i B K X
  test : Working (F.time X) (F.pick X) (scanRow i) (tolerance K) a c

structure Room (H B K : ℕ) (Y : Survey (Port p N M)) : Prop where
  speed : 16 ≤ B
  tolerance : 54*K ≤ B/16
  gap : 32*B < H
  local_range : Y.limit*B+8*B ≤ H

namespace Inspects
variable (h : F.Inspects B K Y) (hr : Room H B K Y) (ha : ∀ X, A X → F.FitRow B K a P c i X)

include h hr ha

theorem deleted' (hx : Safe H (8*B) A x) :
    (F.lost Y P c i B x).card ≤ 54*K :=
  h.deleted hr.local_range (fun X hX => (ha X hX).sound)
    (fun X hX => (ha X hX).sparse) hx

variable [Fintype ι] (I : Current Y F.machine P c) (hp : OnCuts P)
include hp

theorem pair (hx : Safe H (12*B) A x) (hy : Near (B/3) x y)
    (hk : F.stays Y P c i x) (hk' : F.stays Y P c i y)
    (d : ℝ) (hd : 0 ≤ d)
    (he : ∀ z, Near (8*B) x z → F.stays Y P c i z → F.bill I i z ≤ d) :
    (F.value I i x - F.value I i y)^2 ≤ travelCost B a * d := by
  have hg := hr.gap
  have hs := hr.speed
  let X := parent H x
  have ht := ha X hx.center
  let _ : NeZero (3*H) := ⟨by omega⟩
  obtain ⟨u,hu,hux⟩ := venue_at ((mem_tiles (by omega : 0 < H)).mpr
    (rfl : parent H x = X)) ht.sound.pad
  obtain ⟨v,hvy,hv⟩ := venue_near hu (X := X) (y := y) (R := B/3) (by rwa [hux]) (by omega)
  have hm (w) (hw : separation u w ≤ 8*B) : Near (8*B) x (venue H X w) :=
    hux ▸ Interior_near (X := X) hu hw (by omega)
  let V := univ.filter fun w => venue H X w ∈ F.lost Y P c i B x
  have hv' : V.card+2 ≤ tolerance K := by
    have hq : V.card ≤ (F.lost Y P c i B x).card :=
      card_le_card_of_injOn (venue H X) (fun _ h' => (mem_filter.mp h').2) (venue_inj H X).injOn
    exact Nat.add_le_add_right (hq.trans (h.deleted' hr ha
      (fun _ h' => hx _ (h'.mono (by omega))))) 2
  have hℓ (w) (hw : separation u w ≤ 8*B) :
      w ∈ V ↔ ¬ Kept Y (F.machine.run c) P (cut N i,F.seats X w) := by
    simp only [V,lost,mem_filter,mem_univ,true_and,mem_ball,hm w hw]
    rfl
  have hd' (w) (hw : separation u w ≤ 8*B)
      (hl : Kept Y (F.machine.run c) P (cut N i,F.seats X w)) :
      I.debit (cut N i,F.seats X w) ≤ d := by
    have hi := he _ (hm w hw) hl
    have hh : F.home (F.name (venue H X w)) = venue H X w :=
      ht.sound.read _ (hu.shift (by omega))
    rw [bill,ite_eq_left hh] at hi
    exact hi
  have h₁ : F.stays Y P c i (venue H X u) := hux.symm ▸ hk
  have h₂ : F.stays Y P c i (venue H X v) := hvy.symm ▸ hk'
  have hc := ht.sound.view.local_bound F.clock I hp h.row h.cuts
    (ht.sound.speed i) ht.test (hu.mono (by omega)) (q := v) (by omega)
    h₁ h₂ hv' hℓ hd hd'
  change (F.value I i (venue H X u) - F.value I i (venue H X v))^2 ≤ _ at hc
  rwa [hux,hvy] at hc

theorem terrain : Terrain H B A (F.stays Y P c i) (F.value I i) (F.bill I i) (travelCost B a) :=
  ⟨hr.speed,hr.gap,travelCost_nonneg _ _,bill_pos _ _,fun _ hx =>
    survivor (h.deleted' hr ha (fun _ h' => hx _ (h'.mono (by omega)))) hr.tolerance,
    fun _ _ hx hy => h.pair hr ha I hp hx hy⟩

end Inspects
end Atlas
end Mott
