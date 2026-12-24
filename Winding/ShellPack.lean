module

public import Winding.ShellTree

/-! # Packing compact failures by extracting a larger sparse binary witness -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Shell
set_option synthInstance.maxSize 512

open BoxGrid Atlas Plots
set_option exponentiation.threshold 4096
variable {H L g u z b k n r m a l d S R j t : ℕ} {ℓ : Layout H} {X Y Z x y p : Point}
  {U V W D I : Finset Point} {A E G : Point → Prop}

def unionBall (S : Finset Point) (r : ℕ) := S.biUnion (ball r)

theorem unionBall_size (V : Finset Point) (r : ℕ) :
    (unionBall V r).card ≤ V.card * (2*r+1)^3 := by
  refine card_biUnion_le.trans ((sum_le_sum (fun X _ => ball_card r X)).trans_eq ?_)
  rw [sum_const,smul_eq_mul]

theorem unionBall_near (hi : I ⊆ ball S p) (hx : x ∈ unionBall I r) :
    Near (S+r) p x := by
  obtain ⟨y,hy,h⟩ := mem_biUnion.mp hx
  exact (mem_ball.mp (hi hy)).trans (mem_ball.mp h)

theorem unionBall_mono (hh : U ⊆ V) (r : ℕ) : unionBall U r ⊆ unionBall V r := by
  intro x hx
  obtain ⟨y,hy,h⟩ := mem_biUnion.mp hx
  exact mem_biUnion.mpr ⟨y,hh hy,h⟩

theorem remotes (hb : 0 < b) (hj : j ≤ m) (hw : y ∈ W)
    (hx : x ∈ unionBall (I \ unionBall W (r+b^m)) r) : parent (b^j) y ≠ parent (b^j) x := by
  obtain ⟨z,hz,h⟩ := mem_biUnion.mp hx
  intro he
  refine (mem_sdiff.mp hz).2 (mem_biUnion.mpr ⟨y,hw,mem_ball.mpr ?_⟩)
  exact ((same_tile_near (pow_pos hb _) he).trans (mem_ball.mp h).symm).mono
    (by have := Nat.pow_le_pow_right hb hj; omega)

theorem pack (hb : 2 ≤ b) (hk : k ≤ j) (hj : j ≤ m)
    (hr : S+r+(S+r) ≤ reach b (k+1)) (hi : I ⊆ ball S p)
    (hw : ∀ x ∈ I, nearTree b d r D A k x)
    (hl : 2^j * (2*(r+b^m)+1)^3 < I.card) :
    witness b d D A j (unionBall I r) := by
  induction j, hk using Nat.le_induction generalizing I with
  | base =>
    obtain ⟨x,hx⟩ := card_pos.mp (Nat.zero_lt_of_lt hl)
    exact witness.mono (hw _ hx) (fun _ h => mem_biUnion.mpr ⟨x,hx,h⟩)
  | succ j hj' ih =>
    rw [pow_succ,Nat.mul_right_comm] at hl
    obtain ⟨X,hX,U,hu,hu',h₁⟩ := ih (by omega) hi hw (by omega)
    let T := I \ unionBall U (r+b^m)
    have ht : T ⊆ I := sdiff_subset
    have hT : 2^j * (2*(r+b^m)+1)^3 < T.card := by
      have he := unionBall_size U (r+b^m)
      rw [(arena_spec hu).1] at he
      have hle : I.card - (unionBall U (r+b^m)).card ≤ T.card := le_card_sdiff _ _
      omega
    obtain ⟨Y,hY,V,hv,hv',h₂⟩ := ih (by omega) (ht.trans hi) (fun _ h => hw _ (ht h)) hT
    have hv'' := hv'.trans (unionBall_mono ht r)
    have hs (y) (hy : y ∈ U) (x) (hx : x ∈ V) :
        parent (b^j) y ≠ parent (b^j) x := remotes (by omega) (by omega) hy (hv' hx)
    have hxy : Near (reach b (j+1)) X Y := by
      have h₃ := unionBall_near hi (mem_inter.mp hX).2
      have h₄ := unionBall_near (ht.trans hi) (mem_inter.mp hY).2
      exact (h₃.symm.trans h₄).mono (hr.trans (reach_mono hb (Nat.succ_le_succ hj')))
    exact ⟨X,hX,U ∪ V,arena_join (Near.refl _ _) hxy hu hv hs,union_subset hu' hv'',
      h₁.join h₂ (disjoint_left.mpr fun x h h' => hs _ h _ h' rfl)⟩

theorem packed (hb : 2 ≤ b) (hk : k ≤ m)
    (hr : S+r+(S+r) ≤ reach b (k+1)) (hi : I ⊆ ball S p)
    (hw : ∀ x ∈ I, nearTree b d r D A k x)
    (hn : ¬nearTree b d (S+r) D A m p) :
    I.card ≤ 2^m * (2*(r+b^m)+1)^3 := by
  by_contra! he
  exact hn (witness.mono (pack hb hk le_rfl hr hi hw he)
    (fun _ h => mem_ball.mpr (unionBall_near hi h)))

end Mott.Wind.Shell
