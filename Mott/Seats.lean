module

public import Mott.Register

/-! # Reading the column of a labelled particle in the physical register -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

set_option synthInstance.maxSize 512
variable {τ : Type} {p d K : ℕ} [NeZero K]

namespace Book
variable (B : Book τ L K n m p d) {x y : Site L} {t u : Stamp n m}
  {l : Fin (m+1)} {π : Reel p n m}


def rank (a : Port p n m) := (frame (B.chart.profile a.1) a.2).2.val

theorem located {s : Port p n m} {r : Row (Site L) K}
    (h : atTime B.z s.1 (B.chart.site s) = r) :
    ∃ hi : B.rank s < r.1.val, B.chart.dest s = r.2 ⟨B.rank s,hi⟩ := by
  subst r
  obtain ⟨t,a⟩ := s
  unfold atTime
  rw [← B.chart.showDraw t]
  let e := frame (B.chart.profile t)
  refine ⟨(e a).2.isLt,?_⟩
  change B.chart.dest (t,a) = B.chart.dest (t,e.symm (e a))
  rw [e.symm_apply_apply]

theorem by_rank {s : Port p n m} {r : Row (Site L) K} (hx : B.chart.site s = x)
    (h : atTime B.z s.1 x = r) :
    ∃ hi : B.rank s < r.1.val, B.chart.dest s = r.2 ⟨B.rank s,hi⟩ :=
  B.located (by rw [hx,h])

theorem rank_unique {s v : Port p n m} (ht : s.1 = v.1)
    (hs : B.chart.site s = B.chart.site v) (hi : B.rank s = B.rank v) : s = v := by
  obtain ⟨t,i⟩ := s
  obtain ⟨u,j⟩ := v
  dsimp only at ht; subst u
  obtain ⟨⟨x,a⟩,rfl⟩ := (frame (B.chart.profile t)).symm.surjective i
  obtain ⟨⟨y,b⟩,rfl⟩ := (frame (B.chart.profile t)).symm.surjective j
  simp only [Chart.site,place,rank,(frame (B.chart.profile t)).apply_symm_apply] at hs hi
  subst y
  rw [(frame (B.chart.profile t)).apply_symm_apply ⟨x,a⟩,
    (frame (B.chart.profile t)).apply_symm_apply ⟨x,b⟩] at hi
  rw [show a = b from Fin.ext hi]

theorem rank_capacity (s : Port p n m) :
    B.rank s < input (atTime B.z s.1) (B.chart.site s) := (B.located rfl).choose

theorem single {s v : Port p n m} (ht : s.1 = v.1) (hs : B.chart.site s = B.chart.site v)
    (hu : input (atTime B.z s.1) (B.chart.site s) = 1) : s = v := by
  have hi := B.rank_capacity s
  have hj := B.rank_capacity v
  rw [← ht,← hs] at hj
  exact B.rank_unique ht hs (by omega)

theorem idle_dest {s : Port p n m} (h : atTime B.z s.1 (B.chart.site s) = idle (B.chart.site s)) :
    B.chart.dest s = B.chart.site s := (B.located h).choose_spec

variable [NeZero p]

def seat (B : Book τ L K n m p d) (t : Stamp n m) (x : Site L) :=
  if h : 0 < number (B.chart.profile t) x then
    (frame (B.chart.profile t)).symm ⟨x,⟨0,h⟩⟩ else 0

def atSeat (t : Stamp n m) (x : Site L) : Port p n m := (t,B.seat t x)

theorem seat_site (hx : 0 < input (atTime B.z t) x) : B.chart.site (B.atSeat t x) = x := by
  rw [atTime,B.chart.source] at hx
  have hh : 0 < number (B.chart.profile t) x := hx
  simp only [atSeat,seat,dite_eq_left hh,Chart.site,place]
  exact congrArg Sigma.fst ((frame (B.chart.profile t)).apply_symm_apply ⟨x,⟨0,hh⟩⟩)

theorem seat_unique {s : Port p n m} (ht : s.1 = t) (hs : B.chart.site s = x)
    (hu : input (atTime B.z t) x = 1) : s = B.atSeat t x := by
  exact B.single ht (hs.trans (B.seat_site (show 0 < input (atTime B.z t) x by rw [hu]; decide)).symm)
    (by rw [ht,hs,hu])

def name (x : Site L) := B.seat (0,0) x

omit [NeZero p] in
theorem regular_count (h : B.Regular x) : input (atTime B.z (0,0)) x = 1 := by
  rw [input,B.quiet_zero h]; rfl

theorem name_site (h : B.Regular x) :
    B.chart.site ((0,0),B.name x) = x :=
  B.seat_site (show 0 < input (atTime B.z (0,0)) x by rw [B.regular_count h]; decide)

theorem name_inj (hx : B.Regular x) (hy : B.Regular y) (he : B.name x = B.name y) :
    x = y := by rw [← B.name_site hx,he,B.name_site hy]

end Book
end Mott
