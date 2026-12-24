module

public import Mott.Trail
public import Mott.Twigs

/-! # A route cannot spend all its time near two missing children per parent -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

namespace BoxGrid



variable {b c : ℕ} {i j : Axis} {x y z : Point} {u v : Site b}

variable {d : ℕ}

variable {H R B a : ℕ} {o : Point}

variable {A : Point → Prop}

variable {G : ℕ → Point → Prop} {Q : Point → Prop} {w : Point}


theorem Layered.small_family (hg : Layered b d G) (hb : 0 < b) (hk : k < d)
    {f : Fin n → Point} (hf : Function.Injective f)
    (he : ∀ i, Near 1 x (parent b (f i)) ∧ G (k+1) (parent b (f i)) ∧ ¬G k (f i)) :
    n ≤ 54 := by
  let g := parent b ∘ f
  let U := (ball 1 x).filter (G (k+1))
  have hu : U.card ≤ 27 := (card_filter_le _ _).trans (ball_card 1 x)
  have ht : ∀ i ∈ univ, g i ∈ U := fun i _ => mem_filter.mpr ⟨mem_ball.mpr
    (he i).1,(he i).2.1⟩
  rw [← Fintype.card_fin n,← card_univ]
  refine (count_by (k := 2) ht ?_).trans (Nat.mul_le_mul_right _ hu)
  intro z hz
  refine le_trans ?_ (hg k hk z (mem_filter.mp hz).2)
  let T := univ.filter (fun i => g i = z)
  let d := digit hb ∘ f
  have hd (i : Fin n) (hi : i ∈ T) : child b z (d i) = f i := by
    rw [← (mem_filter.mp hi).2]; exact child_parent hb _
  apply card_le_card_of_injOn d
  · intro i hi
    exact mem_compl.mpr (fun h => (he i).2.2 ((hd i hi) ▸ mem_standing.mp h))
  intro i hi j hj hij
  exact hf ((hd i hi).symm.trans ((congrArg (child b z) hij).trans (hd j hj)))

theorem hit_hole (hh : 0 < H) (hb : 0 < b)
    (hy : Safe (H*b) (2*(H*b)) (G (k+1)) y)
    (hz : Near R y z) (hr : R+2*H ≤ H*b) (hn : ¬Safe H (2*H) (G k) z) :
    ∃ w, Near (2*H) z w ∧ Near 1 (parent (H*b) y) (parent b (parent H w)) ∧
      G (k+1) (parent b (parent H w)) ∧ ¬ G k (parent H w) := by
  obtain ⟨w,hw⟩ := not_forall.mp hn
  obtain ⟨hw,he⟩ := not_imp.mp hw
  have hv := (hz.trans hw).mono hr
  refine ⟨w,hw,?_⟩
  rw [← parent_mul]
  exact ⟨close_box (by positivity) hv le_rfl,hy w (hv.mono (by omega)),he⟩

theorem Layered.descend (hg : Layered b d G) (hk : k < d)
    (hh : 0 < H) (hb : 1024 ≤ b)
    (h : Trail A x y) (hn : ¬Near (2*(H*b)) x y)
    (hy : Safe (H*b) (2*(H*b)) (G (k+1)) y) :
    ∃ z, Trail A x z ∧ Near (550*H) y z ∧ Safe H (2*H) (G k) z := by
  have ht : 1024*H ≤ H*b := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hb
  have hs (i : Fin 55) : 10*H*i.val+1 ≤ 550*H := by
    have := Nat.mul_le_mul_left (10*H) (show i.val ≤ 54 by omega)
    omega
  have ha (i : Fin 55) := h.into (R := 10*H*i.val)
    (fun he => hn (he.mono (by have := hs i; omega)))
  choose f hf hq using ha
  have hc (i : Fin 55) := (hq i).1.mono (hs i)
  by_contra! hd
  have hw (i : Fin 55) := hit_hole (b := b) (k := k) (G := G) hh (by omega) hy (hc i) (by omega)
    (hd (f i) (hf i) (hc i))
  choose w hw' he using hw
  let g : Fin 55 → Point := fun i => parent H (w i)
  have hinj : Function.Injective g := by
    intro i j hij
    by_contra hn'
    exact (hq i).separate (hq j) (fun h => hn' (Fin.ext h)) (by omega : 2*H+H+2*H < 10*H)
      (hw' i) (hw' j) (same_block hh hij)
  exact (by decide : ¬55 ≤ 54) (hg.small_family (by omega) hk hinj he)

end BoxGrid
end Mott
