module

public import Winding.BackDrift

/-! # A path from any occupied time to the original section -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Back
set_option synthInstance.maxSize 512

open BoxGrid Chime Atlas

variable {L H R n m p d N M : ℕ} [NeZero L]
  {X Y x y : Point} {i : Axis} {s t δ : Site L} {ℓ : Layout H}

variable {τ : Type} {K : ℕ} [NeZero K] [NeZero p] [Fintype τ] [DecidableEq τ]
  {B : Book τ L K n m p d} {a b : Fin p} {j : B.Mark}
  {v w : Port p n m} {l l' : Stamp n m}

variable {α : Stamp N M ≃ τ} {h k : Stamp N M} {t₀ : Fin (N+1)}
open Signal Lines
variable {D D' : Signal B}
variable {T V k₀ a₀ q₀ r₀ : ℕ} {f : Site T → Fin p} {u q : Site T}
  {word word' : List (Ringing T)}
  {histo : Stamp N M → Chime T} {P : Picker B.Mark (Stamp N M)}
  {U : Finset (Port p n m)} {W : Port p n m → ℝ} {J : Finset B.Mark}
  {ρ : ℝ} {π : Reel p n m} {ω : Test B}
variable {F : Atlas B.Mark p N M H} {A : Point → Prop}

set_option maxHeartbeats 800000 in
theorem Watch.rewind (A : Watch D α H V δ s f histo P) (E : Drift D δ s H W ρ)
    (hq : Interior q ((M+1)*V+3)) (l : Stamp n m) :
    ∀ u r k, Travels ((whole histo).drop r) u q k →
      continues D α l (f u) r → D.active l (f u) →
      ∃ z, separation q z ≤ (M+1)*V ∧ D.active (0,0) (f z) ∧
        |read D.π W (0,0) (f z) - read D.π W l (f u)| + k*ρ ≤ (((M+1)*V:ℕ):ℝ)*ρ := by
  have hs := slow A.speed
  induction l using tick_induction with
  | h₀ =>
    intro u r k ht _ hm
    have hk := less hs r _ _ _ ht
    refine ⟨u,(sep_symm _ _).trans_le (ht.distance.trans hk),hm,?_⟩
    rw [sub_self,abs_zero,zero_add]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) E.positive
  | hs l hl ih =>
    intro u r k ht hc hm
    have hk := less hs r _ _ _ ht
    have hn : separation q u ≤ (M+1)*V := (sep_symm _ _).trans_le (ht.distance.trans hk)
    have hu : Interior u 3 := hq.shift (by omega)
    have hb := A.names u (hu.mono (by decide))
    by_cases hh : ∃ j, B.Input j (markPort D.π l (f u))
    · obtain ⟨j,hj⟩ := hh
      have he : l = (B.path j).a := (B.input_iff.mp hj).1
      subst l
      obtain ⟨d,hd,hf,hi⟩ := A.reverse hu hj
      have hr := hc j (by rw [serial_tick hl]; omega) hj
      obtain ⟨a,ha,ht'⟩ := prepend ht hr hd d
      obtain ⟨hm',hw⟩ := E.bound hl hf hb hm
      rw [fee,ite_eq_left (show ∃ j', B.Input j'
        (markPort D.π (B.path j).a (f (act (histo (moment B α j)) d u))) from ⟨j,hi⟩)] at hw
      obtain ⟨z,hz,h₀,hg⟩ := ih _ _ _ ht' (before A.order hi) hm'
      refine ⟨z,hz,h₀,?_⟩
      have hi' := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr ha) E.positive
      rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul] at hi'
      refine (add_le_add ((abs_sub_le _ _ _).trans (add_le_add le_rfl hw)) le_rfl).trans ?_
      linarith only [hg,hi']
    have hf := B.contacts.flip_other D.c (markPort D.π l (f u))
      (fun j h => hh ⟨j,.inl h⟩) (fun j h => hh ⟨j,.inr h⟩)
    obtain ⟨hm',hw⟩ := E.bound hl hf hb hm
    rw [fee,ite_eq_right hh] at hw
    obtain ⟨z,hz,h₀,hg⟩ := ih _ _ _ ht (skip hl hc) hm'
    refine ⟨z,hz,h₀,?_⟩
    rw [← sub_eq_zero.mp (abs_nonpos_iff.mp hw)]
    exact hg

theorem Watch.back (A : Watch D α H V δ s f histo P) (E : Drift D δ s H W ρ)
    (hq : Interior q ((M+1)*V+3)) (hm : D.active l (f q)) :
    ∃ z, separation q z ≤ (M+1)*V ∧ D.active (0,0) (f z) ∧
      |read D.π W (0,0) (f z) - read D.π W l (f q)| ≤ (((M+1)*V:ℕ):ℝ)*ρ := by
  have hh := A.rewind E hq l q (whole histo).length 0
    (by rw [List.drop_length]; exact .nil _) (first _ _ _ _ _) hm
  simpa using hh

end Mott.Wind.Back
