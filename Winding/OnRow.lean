module

public import Winding.LocalLoss

/-! # Tracking one observed row at the true microscopic voltage

The encounter count, rather than the clock length, pays for transport.
-/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind
set_option synthInstance.maxSize 512
open BoxGrid Chime Atlas

variable {L H R n m p d N M : ℕ} [NeZero L]
  {X Y x y : Point} {i : Axis} {s t δ : Site L} {ℓ : Layout H}

variable {τ : Type} {K : ℕ} [NeZero K] [NeZero p] [Fintype τ] [DecidableEq τ]
  {B : Book τ L K n m p d} {a b : Fin p} {j : B.Mark}
  {v w : Port p n m} {l l' : Stamp n m}

variable {α : Stamp N M ≃ τ} {h k : Stamp N M} {t₀ : Fin (N+1)}

namespace Signal
variable (D : Signal B)

variable {δ : Site L}

variable {T V k₀ a₀ : ℕ} {f : Site T → Fin p} {u q : Site T} {word : List (Ringing T)}
  {histo : Stamp N M → Chime T} {P : Picker B.Mark (Stamp N M)} {ρ : ℝ}

omit [NeZero L] [Fintype τ] in
theorem section_iff (ho : Ordered B α) (a : Fin p) :
    D.active (0,0) a ↔ Live ((D.board α).run D.c) {rootPort N M D.root} (rootPort N M a) := by
  rw [active,mark_zero]
  simp only [Live,mem_singleton,exists_eq_left]
  have hs := B.contacts.at_section D.c D.π D.root a
  have ht := B.board_section α D.aligned.follows D.c ho D.root a
  simp only [wire,path,net,focus,rootPort,mem_loop]
  exact hs.trans ht.symm

theorem track (ho : Ordered B α) (hw : Observed (D.board α) D.c f 0 word V)
    (hf : ∀ q, Interior q 2 → localName (B := B) H δ s (f q))
    (hu : Interior u (V+2)) (hh : D.active (0,0) (f u))
    (hd : 0 ≤ ρ) (ht : 2*D.tab H s ≤ ρ^2) (l : Fin (N+1)) :
    D.readyAt α (0,l) (f (ride (word.take l.val) u)) ∧
    |D.reading δ (0,0) (f u) - D.potential α δ (0,l) (f (ride (word.take l.val) u))| ≤
      (encounters (word.take l.val) u : ℝ)*ρ := by
  have hu' (l : Fin (N+1)) := hf _ (hu.shift (Nat.add_le_add_right (hw.pace.prefix l.val u) 2))
  induction l using Fin.induction with
  | zero =>
    have he := D.enter ho (hf _ (hu.mono (by omega))).valid hh
    simpa only [Fin.val_zero,List.take_zero,ride,Perm.one_apply,encounters,he.2,sub_self,
      abs_zero,Nat.cast_zero,zero_mul,le_refl,and_true] using he.1
  | succ l ih =>
    have hn : l.castSucc.val < word.length := by rw [hw.len]; exact l.castSucc.isLt
    have h₁ : l.succ.val = l.castSucc.val+1 := rfl
    have h₂ : serial ((0,l.castSucc) : Stamp N M) + 1 = serial ((0,l.succ) : Stamp N M) := by
      simp [serial_val]
    have he := congrArg Prod.snd ((hw.move _ hu).step l)
    have ha := hu' l.castSucc
    have hb := hu' l.succ
    have hz : D.readyAt α (0,l.succ) (f (ride (word.take l.succ.val) u)) ∧
        |D.potential α δ (0,l.castSucc) (f (ride (word.take l.castSucc.val) u)) -
        D.potential α δ (0,l.succ) (f (ride (word.take l.succ.val) u))| ≤
        (toll word[l.castSucc.val].1 (ride (word.take l.castSucc.val) u):ℝ)*ρ := by
      unfold Chime.toll
      split
      next hm =>
        obtain ⟨j,hj⟩ := (hw.gate _ hn _ hu).mp hm
        obtain ⟨hr,hg⟩ := D.past_contact ho h₂ ha.valid hb.valid ih.1 hj he
        refine ⟨hr,?_⟩
        rw [Nat.cast_one,one_mul,← Real.sqrt_sq_eq_abs,← Real.sqrt_sq hd]
        exact Real.sqrt_le_sqrt (hg.trans ((D.local_cost ha hj).trans
          ((le_mul_of_one_le_left (D.tab_pos _ _) (by norm_num : (1:ℝ) ≤ 2)).trans ht)))
      next hm =>
        obtain ⟨hr,hg⟩ := D.depart ho h₂ ha.valid ih.1
          (not_exists.mp (mt (hw.gate _ hn _ hu).mpr hm)) he
        dsimp only [person] at hg
        exact ⟨hr,by rw [hg,sub_self,abs_zero,Nat.cast_zero,zero_mul]⟩
    refine ⟨hz.1,?_⟩
    conv_rhs => rw [h₁,encounters_take _ _ hn,Nat.cast_add,add_mul]
    exact (abs_sub_le _ _ _).trans (add_le_add ih.2 hz.2)

theorem drift (ho : Ordered B α) (hw : Observed (D.board α) D.c f 0 word V)
    (hf : ∀ q, Interior q 2 → localName (B := B) H δ s (f q))
    (hu : Interior u (V+2)) (hh : D.active (0,0) (f u))
    (hd : 0 ≤ ρ) (ht : 2*D.tab H s ≤ ρ^2) (l : Fin (N+1)) :
    D.readyAt α (0,l) (f (ride (word.take l.val) u)) ∧
    |D.reading δ (0,0) (f u) - D.potential α δ (0,l) (f (ride (word.take l.val) u))| ≤
      V*ρ := by
  have he := D.track ho hw hf hu hh hd ht l
  exact ⟨he.1,he.2.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr ((hw.pace.take l.val) _ _ _ (by rw [← List.map_take]; exact Chime.charge _ _))) hd)⟩

end Signal
end Mott.Wind
