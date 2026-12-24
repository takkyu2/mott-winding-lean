module

public import Winding.PathLocal

/-! # Finding a failed centre near the start of a cheap route -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Plots
set_option synthInstance.maxSize 512

open BoxGrid Atlas
set_option exponentiation.threshold 4096

variable {H L g u z b k n r m a l : ℕ} {ℓ : Layout H} {X Y Z x y : Point}
  {U V W : Finset Point} {I I' : Finset ℕ} {f : ℕ → Point} {A E : Point → Prop}
  {i j : ℕ} {θ : ℝ}

open Chime Passage Road
variable [NeZero L] {v : ℕ → Site L} {q : Site L → ℕ} {d₀ : Axis} {δ s t₀ : Site L}
variable {A₀ E₀ : ℕ → Point → Prop}


def Sight (ℓ : Layout H) (d₀ : Axis) (q : Site L → ℕ) (A₀ E₀ : ℕ → Point → Prop) :=
  ∀ t ≤ chartCount ℓ.b, Tame ℓ (A₀ t) ∧ Tame ℓ (E₀ t) ∧ ∀ s,
    Safe H (12*ℓ.B) (openSite ℓ (A₀ t) (E₀ t)) (coords (s-sh L ℓ d₀ t)) → q s = 1

theorem Watched.pick (hw : Watched ℓ d₀ q) : ∃ A₀ E₀, Sight ℓ d₀ q A₀ E₀ := by
  unfold Watched at hw
  choose! A₀ E₀ hv using hw
  exact ⟨A₀,E₀,hv⟩

theorem start_near (h : Climb ℓ g u z L) (hv : Reduced (jump ℓ d₀) v n)
    (hs : middle ℓ (v a) δ) (ha : a < n) (hi : i < n)
    (he : Near 1 (home H δ (v i)) X) (hm : n ≤ chunk ℓ.b ℓ.n) :
    Near (8*n+3) (home H δ (v 0)) X := by
  have hh (j) (hj : j < n) : Near (4*n+1) (home H δ (v a)) (home H δ (v j)) := by
    have hd : separation (v a) (v j) ≤ 4*H*n := walk_dist hv ha.le hj.le (by omega) (by omega)
    have ht := (hd.trans (Nat.mul_le_mul_left _ hm)).trans (room_piece h le_rfl)
    exact home_near ℓ.width (hs.pad h) (by omega) hd
  exact (((hh 0 (by omega)).symm.trans (hh i hi)).trans he).mono (by omega)

theorem find_bad (h : Climb ℓ g u z L) (ho : ℓ.o = fun _ => 2) (hw : Sight ℓ d₀ q A₀ E₀)
    (hv : Reduced (jump ℓ d₀) v n) (ht : 8*toll q v n < n) (hk : k ≤ ℓ.n)
    (hm : chunk ℓ.b k ≤ n) :
    ∃ t ≤ chartCount ℓ.b, ∃ j, k ≤ j ∧ j < ℓ.n ∧
      ∃ X ∈ failures ℓ j (A₀ t) ∪ failures ℓ j (E₀ t),
        n ≤ chunk ℓ.b ℓ.n → Near (8*n+3) (home H (sh L ℓ d₀ t) (v 0)) X := by
  obtain ⟨I,hi,hs,hd⟩ := poor_piece ℓ.base_pos hm ht
  have hn (i) (h' : i ∈ I) := (hi i h').1
  have hp : 0 < (I.card:ℝ) :=
    (mul_pos (threshold_pos k) (Nat.cast_pos.mpr (chunk_pos ℓ.base_pos _))).trans_le hd
  obtain ⟨a,ha,had⟩ := hs.start hn (Nat.cast_pos.mp hp)
  obtain ⟨t,ht,hm⟩ := choose_chart h (hv.moves a ha).1
  obtain ⟨ha',he',hq⟩ := hw t ht
  have hf := home_trace h hv hm hk hn ha had
  obtain ⟨j,hj,hj',hF⟩ := extract_at_least (G := fun X => X ∈ ℓ.blocks)
    (A := fun y => ¬(A₀ t y ∧ E₀ t y)) (plenty h) hk hs hf hd (by
      intro i h'
      have hl := had i h'
      have hh : separation (v a) (v i) ≤ 4*H*chunk ℓ.b k :=
        walk_dist hv ha.le (hn i h').le (by omega) hl.2.le
      refine bad_seed h ho hm ha' (hh.trans (room_piece h hk)) (fun hh' => ?_)
      exact zero_ne_one ((hi i h').2.symm.trans (hq (v i) hh')))
  obtain ⟨hj'',i,hi',X,hx,he⟩ := locate ha' he' hj' hF
  exact ⟨t,ht,j,hj,hj'',X,hx,start_near h hv hm ha (hn i hi') he⟩

end Mott.Wind.Plots
