module

public import Mott.Watched
public import Mott.Rise

/-! # On the compressed board, crossing a watched cut costs one physical contact -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

set_option synthInstance.maxSize 512
variable {τ : Type} {p d K : ℕ} [NeZero K]


theorem Pairs.flip_move {ι α : Type} (D : Pairs ι α) (c : Toss ι) (z : α)
    (hn : D.flip c z ≠ z) :
    ∃ i, (z = D.left i ∧ D.flip c z = D.right i) ∨
      (z = D.right i ∧ D.flip c z = D.left i) := by
  by_cases hl : ∃ i, z = D.left i
  · obtain ⟨i,rfl⟩ := hl
    refine ⟨i,.inl ⟨rfl,?_⟩⟩
    rw [D.flip_left] at hn ⊢
    split at hn
    · rename_i he; rw [ite_eq_left he]
    · contradiction
  by_cases hr : ∃ i, z = D.right i
  · obtain ⟨i,rfl⟩ := hr
    refine ⟨i,.inr ⟨rfl,?_⟩⟩
    rw [D.flip_right] at hn ⊢
    split at hn
    · rename_i he; rw [ite_eq_left he]
    · contradiction
  exact (hn (D.flip_other c z (not_exists.mp hl) (not_exists.mp hr))).elim

namespace Book
variable (B : Book τ L K n m p d) {x y : Site L} {t u : Stamp n m}
  {l : Fin (m+1)} {π : Reel p n m}

variable [NeZero p] {i j : B.Mark} {s : Port p n m}

variable {v : Port p n m}

variable {a : Fin p} {Q : Site L → Prop}

variable {N M : ℕ} {α : Stamp N M ≃ τ} {z w : Port p N M}

theorem watch_contact (ha : B.Aligned π) (hq : B.Watched Q) {a b : Fin p}
    (hp : Q (B.address a)) (hn : ¬ Q (B.address b)) {i : B.Mark}
    (hg : (a = B.source π i ∧ b = B.sink π i) ∨
      (a = B.sink π i ∧ b = B.source π i)) :
    B.Regular (B.address a) ∧ B.Regular (B.address b) ∧
      B.address b ∈ (cubicGraph L).hood (B.address a) := by
  have he : (B.path i).y ∈ (cubicGraph L).hood (B.path i).x := cubicGraph_edge i.val.2.1
  rcases hg with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · obtain ⟨hx,hy⟩ := hq _ _ he ((B.watch_source ha hq _).mp hp)
      (mt (B.watch_sink ha hq _).mpr hn)
    rw [B.source_at ha _ hx,B.sink_at ha _ hy,address,address,B.name_site hx,B.name_site hy]
    exact ⟨hx,hy,he⟩
  obtain ⟨hy,hx⟩ := hq _ _ ((cubicGraph L).flip he) ((B.watch_sink ha hq _).mp hp)
    (mt (B.watch_source ha hq _).mpr hn)
  rw [B.source_at ha _ hx,B.sink_at ha _ hy,address,address,B.name_site hx,B.name_site hy]
  exact ⟨hy,hx,(cubicGraph L).flip he⟩

theorem watch_flip (ha : B.Aligned π) (hq : B.Watched Q)
    (c : Toss B.Mark) (hp : Q (B.address z.2))
    (hn : ¬ Q (B.address ((B.boardStage α ha.follows).flip c z).2)) :
    B.Regular (B.address z.2) ∧ B.Regular (B.address ((B.boardStage α ha.follows).flip c z).2) ∧
      B.address ((B.boardStage α ha.follows).flip c z).2 ∈ (cubicGraph L).hood (B.address z.2) := by
  obtain ⟨i,hi⟩ := (B.boardStage α ha.follows).flip_move c z
    (fun he => hn (by rwa [he]))
  apply B.watch_contact ha hq hp hn (i := i)
  rcases hi with h|h
  · exact Or.inl ⟨congrArg Prod.snd h.1,congrArg Prod.snd h.2⟩
  exact Or.inr ⟨congrArg Prod.snd h.1,congrArg Prod.snd h.2⟩

theorem watch_leads [DecidableEq τ] (ha : B.Aligned π) (hq : B.Watched Q)
    (hl : (B.switchboard α ha.follows).Leads z w)
    (hp : Q (B.address z.2)) (hn : ¬ Q (B.address w.2)) :
    B.Regular (B.address z.2) ∧ B.address w.2 ∈ (cubicGraph L).hood (B.address z.2) := by
  obtain ⟨c,rfl⟩ := hl
  let v := (B.boardStage α ha.follows).flip c z
  change ¬ Q (B.address ((seamOnly N M (turn π) v.1.1 v.1.2) v.2)) at hn
  change _ ∧ B.address ((seamOnly N M (turn π) v.1.1 v.1.2) v.2) ∈ _
  have hh : ¬ Q (B.address v.2) := by
    intro h
    apply hn
    rw [seamOnly]
    split
    · exact (B.watch_seam ha hq _).mpr h
    exact h
  obtain ⟨hz,hv,he⟩ := B.watch_flip ha hq (α := α) c hp hh
  have ht : turn π v.2 = v.2 := (congrArg (turn π) (B.name_address hv)).trans
    ((B.fixed_name ha hv).trans (B.name_address hv).symm)
  rw [seamOnly]
  split
  · rw [ht]; exact ⟨hz,he⟩
  exact ⟨hz,he⟩

end Book
end Mott
