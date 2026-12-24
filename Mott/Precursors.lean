module

public import Mott.Probe

/-! # An arrival with positive conditional mass gives many high cuts in its own box -/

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

variable {ℓ : Layout H} {G : ℕ → Point → Prop} {U : Finset Point}

variable {C : ℕ}


def reached (F : Atlas ι p N M H) (ℓ : Layout H) (C S : ℕ) (z : Port p N M) (c : Toss ι) :=
  Arrives (F.machine.run c) z (F.goal ℓ.B S (F.box z)) C

theorem reached.stop (h : F.reached ℓ C S z c) (hz : z ∈ T) (ht : OnCuts T) :
    let Y := F.search ℓ.B C S T
    let v := back (F.machine.run c) z (Y.length (F.machine.run c) z)
    F.Listed v ∧ Deep H (S*ℓ.B + 32*ℓ.B) (F.box z) (F.loc v) := by
  intro Y v
  have hf : F.goal ℓ.B S (F.box z) v.2 :=
    stop_success (N := N) (C := C) (g := F.machine.run c) (z := z)
      (A := Y.want z) h
  exact ⟨Prod.ext (Prod.ext rfl (F.clock.stops_on_cut (Y := Y) rfl ht hz)) hf.1,hf.2⟩

theorem distinct_rows (h : S < M+1) (i : Fin (M+1)) :
    Set.InjOn (fun j : ℕ => i - (↑(j+1) : Fin (M+1))) ↑(range S) := by
  intro j hj l hl he
  have ht : (↑(j+1) : Fin (M+1)) = ↑(l+1) := by simpa using he
  rw [Fin.natCast_eq_mk (Nat.lt_of_le_of_lt (mem_range.mp hj) h),
    Fin.natCast_eq_mk (Nat.lt_of_le_of_lt (mem_range.mp hl) h)] at ht
  exact Nat.succ.inj (congrArg (@Fin.val (M+1)) ht)

namespace Trial
variable (h : F.Trial ℓ A T) (ha : ∀ X, A X → F.Sound ℓ.B X)
  (hr : RangeOK ℓ C S M)
  [Fintype ι] (I : Current (F.search ℓ.B C S T) F.machine P c)

include h ha hr


theorem many (hz : z ∈ T) (hi : 0 < I.inflow z)
    (hf : F.reached ℓ C S z c) (hg : ℓ.trace G (F.box z)) :
    S ≤ (highRows ℓ I G (F.box z) (I.inflow z)).card := by
  let Y := F.search ℓ.B C S T
  let v := back (F.machine.run c) z (Y.length (F.machine.run c) z)
  obtain ⟨hv,hd⟩ := hf.stop hz h.oncuts
  have hs := ha _ (h.use z hz)
  obtain ⟨u,hu,he,he'⟩ := hs.center hv hd.owner ℓ.width
  let f := fun j : ℕ => v.1.1 - (↑(j+1) : Fin (M+1))
  have hinj := distinct_rows (by have := hr.short; omega : S < M+1) v.1.1
  refine le_trans (b := ((range S).image f).card) ?_ (card_le_card ?_)
  · rw [card_image_of_injOn hinj,card_range]
  intro i hi'
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi'
  obtain ⟨w,hw,hk,hw'⟩ := I.peak hz hi rfl (h.fresh ha hr I hz)
    (h.all_fresh ha hr I) hs.view hs.speed (hu.mono hr.last) he'
    (Nat.succ_pos j) (mem_range.mp hj) le_rfl
  have hn := Interior_near (X := F.box z) hu hw (by have := hr.last; omega)
  rw [he] at hn
  have hq := hd.shift hn (d := 32*ℓ.B) le_rfl
  refine mem_filter.mpr ⟨mem_univ _,venue H (F.box z) w,hq.owner,⟨?_,?_,hk⟩,hw'⟩
  · rwa [hq.owner]
  exact hq.safe (Inside.bottom hg)

end Trial
end Atlas
end Mott
