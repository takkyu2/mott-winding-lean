module

public import Winding.LinePass

/-! # Voltage along any recorded route -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Lines
set_option synthInstance.maxSize 512

open BoxGrid Chime Atlas

variable {L H R n m p d N M : ℕ} [NeZero L]
  {X Y x y : Point} {i : Axis} {s t δ : Site L} {ℓ : Layout H}

variable {τ : Type} {K : ℕ} [NeZero K] [NeZero p] [Fintype τ] [DecidableEq τ]
  {B : Book τ L K n m p d} {a b : Fin p} {j : B.Mark}
  {v w : Port p n m} {l l' : Stamp n m}

variable {α : Stamp N M ≃ τ} {h k : Stamp N M} {t₀ : Fin (N+1)}
open Signal
variable {D D' : Signal B}
variable {T V k₀ a₀ : ℕ} {f : Site T → Fin p} {u q : Site T}
  {word word' : List (Ringing T)}
  {histo : Stamp N M → Chime T} {P : Picker B.Mark (Stamp N M)}
  {U : Finset (Port p n m)} {W : Port p n m → ℝ} {J : Finset B.Mark}
  {ρ : ℝ} {π : Reel p n m} {ω : Test B}

theorem Meter.track (E : Meter B D.π U W δ (D.links α H V s) ρ)
    (G : recorded D α H V s U) (ho : Ordered B α) (hw : Observed (D.board α) D.c f 0 word V)
    (hf : ∀ q, Interior q 2 → D.reliable α H V δ s (f q))
    (hu : Interior u (V+2)) (hh : D.active (0,0) (f u))
    (l : Fin (N+1)) :
    D.readyAt α (0,l) (f (ride (word.take l.val) u)) ∧
    markPort D.π (opening B α (0,l)) (f (ride (word.take l.val) u)) ∈ U ∧
    |read D.π W (0,0) (f u) - desk B D.π W α (0,l) (f (ride (word.take l.val) u))| ≤
      (encounters (word.take l.val) u : ℝ)*ρ := by
  have hu' (l : Fin (N+1)) := hf _ (hu.shift (Nat.add_le_add_right (hw.pace.prefix l.val u) 2))
  induction l using Fin.induction with
  | zero =>
    have ha := hf _ (hu.mono (by omega))
    have he := E.enter (D := D) ho ha.1.valid (G.start ha hh)
    simp only [Fin.val_zero,List.take_zero,ride,Perm.one_apply,encounters,he.2,sub_self,
      abs_zero,Nat.cast_zero,zero_mul,le_refl,and_true]
    exact ⟨(D.enter ho ha.1.valid hh).1,he.1⟩
  | succ l ih =>
    have hn : l.castSucc.val < word.length := by rw [hw.len]; exact l.castSucc.isLt
    have h₁ : l.succ.val = l.castSucc.val+1 := rfl
    have h₂ : serial ((0,l.castSucc) : Stamp N M) + 1 = serial ((0,l.succ) : Stamp N M) := by
      simp [serial_val]
    have he := congrArg Prod.snd ((hw.move _ hu).step l)
    have ha := hu' l.castSucc
    have hb := hu' l.succ
    have hz : D.readyAt α (0,l.succ) (f (ride (word.take l.succ.val) u)) ∧
        markPort D.π (opening B α (0,l.succ)) (f (ride (word.take l.succ.val) u)) ∈ U ∧
        |desk B D.π W α (0,l.castSucc) (f (ride (word.take l.castSucc.val) u)) -
        desk B D.π W α (0,l.succ) (f (ride (word.take l.succ.val) u))| ≤
        (toll word[l.castSucc.val].1 (ride (word.take l.castSucc.val) u):ℝ)*ρ := by
      unfold Chime.toll
      split
      next hm =>
        obtain ⟨j,hj⟩ := (hw.gate _ hn _ hu).mp hm
        rw [Nat.cast_one,one_mul]
        exact E.pass G ho h₂ ha.1.valid hb.1.valid ih.1 ih.2.1 (D.links_mem ha.1 ha.2 hj) hj he
      next hm =>
        obtain ⟨hr,hs,hg⟩ := E.skip ho h₂ ha.1.valid ih.1 ih.2.1
          (not_exists.mp (mt (hw.gate _ hn _ hu).mpr hm)) he
        dsimp only [person] at hg
        exact ⟨hr,hs,by rw [hg,sub_self,abs_zero,Nat.cast_zero,zero_mul]⟩
    refine ⟨hz.1,hz.2.1,?_⟩
    conv_rhs => rw [h₁,encounters_take _ _ hn,Nat.cast_add,add_mul]
    exact (abs_sub_le _ _ _).trans (add_le_add ih.2.2 hz.2.2)

theorem Meter.drift (E : Meter B D.π U W δ (D.links α H V s) ρ)
    (G : recorded D α H V s U) (ho : Ordered B α) (hw : Observed (D.board α) D.c f 0 word V)
    (hf : ∀ q, Interior q 2 → D.reliable α H V δ s (f q))
    (hu : Interior u (V+2)) (hh : D.active (0,0) (f u))
    (l : Fin (N+1)) :
    D.readyAt α (0,l) (f (ride (word.take l.val) u)) ∧
    markPort D.π (opening B α (0,l)) (f (ride (word.take l.val) u)) ∈ U ∧
    |read D.π W (0,0) (f u) - desk B D.π W α (0,l) (f (ride (word.take l.val) u))| ≤
      V*ρ := by
  have he := E.track G ho hw hf hu hh l
  exact ⟨he.1,he.2.1,he.2.2.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr ((hw.pace.take l.val) _ _ _ (by rw [← List.map_take]; exact Chime.charge _ _))) E.nonneg)⟩

end Mott.Wind.Lines
