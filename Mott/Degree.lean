module

public import Mott.LayerHops

/-! # Cubic incidence counts pass to every restriction -/

@[expose] public section
noncomputable section

open Classical Finset
namespace Mott

variable {L : ℕ}

theorem ahead_injective (i : Axis) : Function.Injective (fun x : Site L => ahead x i) := by
  intro x y h
  funext j
  by_cases hj : j = i
  · subst j
    apply (finRotate L).injective
    simpa [ahead] using congrFun h i
  · simpa [ahead, hj] using congrFun h j

theorem src_dir {e f : Edge L} (h : src e = src f) (hd : e.2 = f.2) : e = f := by
  obtain ⟨x,d⟩ := e
  obtain ⟨y,g⟩ := f
  change d = g at hd
  subst g
  rcases d with ⟨i,_|_⟩ <;> simp [src, (ahead_injective i).eq_iff] at * <;> assumption

theorem dst_dir {e f : Edge L} (h : dst e = dst f) (hd : e.2 = f.2) : e = f := by
  obtain ⟨x,d⟩ := e
  obtain ⟨y,g⟩ := f
  change d = g at hd
  subst g
  rcases d with ⟨i,_|_⟩ <;> simp [dst, (ahead_injective i).eq_iff] at * <;> assumption

theorem six_of_dir {E S : Type} [Fintype E] [DecidableEq S] (a : E → S)
    (d : E → Axis × Bool) (h : ∀ {e f}, a e = a f → d e = d f → e = f) : Six a := by
  intro x
  have hh : Set.InjOn d ↑(univ.filter fun e => a e = x) :=
    fun _ he _ hf hd => h ((mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm) hd
  rw [← card_image_of_injOn hh]
  exact (card_le_univ _).trans (by simp [Axis])

theorem src_six (L : ℕ) : Six (src (L := L)) := six_of_dir src Prod.snd src_dir

theorem dst_six (L : ℕ) : Six (dst (L := L)) := six_of_dir dst Prod.snd dst_dir

theorem Six.restrict {E S I A : Type} [Fintype E] [Fintype I] [DecidableEq S] [DecidableEq A]
    {a : E → S} {b : I → A} (h : Six a) (j : I ↪ E) (i : A → S)
    (hj : ∀ e, a (j e) = i (b e)) : Six b := by
  intro x
  rw [← card_map (f := j)]
  refine le_trans (card_le_card ?_) (h (i x))
  intro e he
  obtain ⟨z,hz,rfl⟩ := mem_map.mp he
  exact mem_filter.mpr ⟨mem_univ _, (hj z).trans (congrArg _ (mem_filter.mp hz).2)⟩

end Mott
