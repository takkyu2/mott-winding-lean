module

public import Mott.PlotLimit

/-! # An explicit allowance for the six faces of the full observation cube -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

namespace BoxGrid



variable {b c : ℕ} {i j : Axis} {x y z : Point} {u v : Site b}

variable {d : ℕ}

variable {H R B a : ℕ} {o : Point}


theorem shallow (b R : ℕ) (o : Point) :
    ((tiles b o).filter fun x => ¬Deep b R o x).card ≤ 6*R*b^2 := by
  let V := cube (fun i => o i*b+R) (b-2*R)
  have hv (x) (hx : x ∈ V) : Deep b R o x := by
    intro i; have := cube_mem.mp hx i; omega
  have hs : V ⊆ tiles b o := fun x hx => (hv x hx).mem
  have ht : ((tiles b o).filter fun x => ¬Deep b R o x) ⊆ tiles b o \ V := by
    intro x hx
    obtain ⟨hx,h⟩ := mem_filter.mp hx
    exact mem_sdiff.mpr ⟨hx,fun he => h (hv _ he)⟩
  refine (card_le_card ht).trans ?_
  rw [card_sdiff_of_subset hs,tiles_card,cube_size,Nat.sub_le_iff_le_add]
  set a := b-2*R
  have ha : a ≤ b := Nat.sub_le _ _
  have he := Nat.mul_le_mul_right (b^2 + b*a + a^2) (show b ≤ a+2*R by omega)
  have hm := Nat.mul_le_mul_left (2*R) (show b^2 + b*a + a^2 ≤ 3*b^2 by
    have := Nat.mul_le_mul_left b ha
    have := Nat.pow_le_pow_left ha 2
    nlinarith)
  nlinarith only [he,hm]

theorem drain (b H R : ℕ) (o : Point) (G : Point → Prop) :
    ((tiles b o).filter fun x => ¬Safe H R G x).card ≤
      6*R*b^2 + ((tiles b o).filter fun y => ¬G (parent H y)).card * (2*R+1)^3 := by
  let T := (tiles b o).filter fun x => ¬Deep b R o x
  let U := (tiles b o).filter fun y => ¬G (parent H y)
  have h : ((tiles b o).filter fun x => ¬Safe H R G x) ⊆ T ∪ U.biUnion (ball R) := by
    intro x hx
    obtain ⟨hx,h⟩ := mem_filter.mp hx
    by_cases hd : Deep b R o x
    swap
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨hx,hd⟩))
    obtain ⟨y,hy⟩ := not_forall.mp h
    obtain ⟨hy,hf⟩ := not_imp.mp hy
    exact mem_union.mpr (.inr (mem_biUnion.mpr ⟨y,mem_filter.mpr
      ⟨(hd.shift hy (d := 0) (by omega)).mem,hf⟩,mem_ball.mpr hy.symm⟩))
  refine (card_le_card h).trans ((card_union_le _ _).trans
    (Nat.add_le_add (shallow _ _ _) (card_biUnion_le.trans ?_)))
  exact (sum_le_sum (fun y _ => ball_card R y)).trans_eq (by rw [sum_const,smul_eq_mul])

end BoxGrid

open BoxGrid
namespace Atlas.Layout

variable {H l j : ℕ} {ℓ : Layout H} [NeZero L] {A : Point → Prop}

def bulk (ℓ : Layout H) (k m : ℕ) := (((2*radius ℓ k m+1)^3:ℕ):ℝ)

def fringe (ℓ : Layout H) (k m : ℕ) :=
  6 * (radius ℓ k m:ℝ) / ℓ.sideAt ℓ.d

theorem zoned.shade (hz : ℓ.zoned L) (g : Point → Prop) :
    (ℓ.whole L).eval (fun s => flag (g (coords s))) =
      ((ℓ.plot.filter g).card:ℝ) / ℓ.space := by
  rw [whole_eval,← flag_count]
  exact congrArg (· / ℓ.space) (sum_congr rfl fun _ hx => by rw [hz.unwrap hx])

theorem zoned.obscured (hz : ℓ.zoned L) (hj : j ≤ ℓ.d) (m : ℕ) (A : Point → Prop) :
    (ℓ.whole L).eval (fun s => flag (¬ℓ.clear j m A (coords s))) ≤
      ℓ.fringe j m + ℓ.bulk j m * ℓ.vacancy A j := by
  rw [vacancy,← hz.parent_eval hj,hz.shade (fun x => ¬ℓ.clear j m A x),
    hz.shade (fun x => ¬ℓ.held A j (parent (ℓ.sideAt j) x))]
  rw [div_le_iff₀ ℓ.space_pos,add_mul,mul_assoc,div_mul_cancel₀ _ ℓ.space_pos.ne']
  have hs : ℓ.fringe j m * ℓ.space = ↑(6*radius ℓ j m*(ℓ.sideAt ℓ.d)^2:ℕ) := by
    have h := ℓ.side_pos ℓ.d
    unfold fringe space; push_cast
    field_simp
  rw [hs,bulk,mul_comm (↑((2*radius ℓ j m+1)^3:ℕ):ℝ),← Nat.cast_mul,← Nat.cast_add]
  apply Nat.cast_le.mpr
  convert drain (ℓ.sideAt ℓ.d) (ℓ.sideAt j) (radius ℓ j m) ℓ.o (ℓ.held A j) using 2
  · ext x; simp only [mem_filter]; rfl
  congr 2
  ext x; simp only [mem_filter]; rfl

theorem zoned.proximity (hz : ℓ.zoned L) (hl : l ≤ ℓ.d) (hk : k ≤ l)
    (i : ℓ.Index l) (v : ℓ.Offset l k) (s : Site L) (j m : ℕ) :
    (ℓ.small L l k v i).eval (fun t => flag (Near (radius ℓ j m) (coords s) (coords t))) ≤
      ℓ.bulk j m / (ℓ.sideAt k:ℝ)^3 := by
  rw [small,boxLaw,Weighted.push_eval,unif_eval,site_card,Nat.cast_pow,flag_count]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (by positivity)
  refine le_trans ?_ (ball_card (radius ℓ j m) (coords s))
  apply card_le_card_of_injOn (child (ℓ.sideAt k) (ℓ.sub l k i v)) _ (child_inj _ _).injOn
  intro w hw
  apply mem_ball.mpr
  rw [← hz.site_coords hl hk]
  exact (mem_filter.mp hw).2

end Atlas.Layout
end Mott
