module

public import Winding.CertWindow

/-! # Summing certified comparisons along an observed route -/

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
  {histo : Stamp N M → Chime T} {P : Picker B.Mark (Stamp N M)}


def reliable (α : Stamp N M ≃ τ) (H V : ℕ) (δ s : Site L) (a : Fin p) :=
  localName (B := B) H δ s a ∧ (D.rail α a).card ≤ V

theorem track_rep (ho : Ordered B α) (hw : Observed (D.board α) D.c f 0 word V)
    (hf : ∀ q, Interior q 2 → D.reliable α H V δ s (f q))
    (hu : Interior u (V+2)) (hh : D.active (0,0) (f u)) (l : Fin (N+1)) :
    D.present α H V s (0,l) (f (ride (word.take l.val) u)) ∧
    D.family α H V s (encounters (word.take l.val) u) (D.origin δ (f u))
      (D.station α δ (0,l) (f (ride (word.take l.val) u))) := by
  have hu' (l : Fin (N+1)) := hf _ (hu.shift (Nat.add_le_add_right (hw.pace.prefix l.val u) 2))
  induction l using Fin.induction with
  | zero =>
    obtain ⟨ha,hc⟩ := hf _ (hu.mono (by omega))
    have he (ω) (h : D.retains α H V s ω) :=
      (D.repin ω).enter ho ha.valid (D.retain_active ha hc hh ω h)
    simp only [Fin.val_zero,List.take_zero,ride,Perm.one_apply,encounters]
    exact ⟨fun ω h => (he _ h).1,0,Cert.Box.zero _ _,fun ω h => by
      simp only [station,origin,(he ω h).2,sub_self,Pi.zero_apply,zero_mul,sum_const_zero]⟩
  | succ l ih =>
    have hn : l.castSucc.val < word.length := by rw [hw.len]; exact l.castSucc.isLt
    have h₁ : l.succ.val = l.castSucc.val+1 := rfl
    have h₂ : serial ((0,l.castSucc) : Stamp N M) + 1 = serial ((0,l.succ) : Stamp N M) := by
      simp [serial_val]
    have he := congrArg Prod.snd ((hw.move _ hu).step l)
    have ha := hu' l.castSucc
    have hb := hu' l.succ
    have hz : D.present α H V s (0,l.succ) (f (ride (word.take l.succ.val) u)) ∧
        D.family α H V s (Chime.toll word[l.castSucc.val].1 (ride (word.take l.castSucc.val) u))
          (D.station α δ (0,l.castSucc) (f (ride (word.take l.castSucc.val) u)))
          (D.station α δ (0,l.succ) (f (ride (word.take l.succ.val) u))) := by
      unfold Chime.toll
      split
      next hm =>
        obtain ⟨j,hj⟩ := (hw.gate _ hn _ hu).mp hm
        exact D.pass_rep ho h₂ ha.1.valid hb.1.valid ih.1 (D.links_mem ha.1 ha.2 hj) hj he
      next hm =>
        exact D.skip_rep ho h₂ ha.1.valid ih.1 (not_exists.mp (mt (hw.gate _ hn _ hu).mpr hm)) he
    refine ⟨hz.1,?_⟩
    rw [h₁,encounters_take _ _ hn]
    exact ih.2.trans hz.2

theorem drift_rep (ho : Ordered B α) (hw : Observed (D.board α) D.c f 0 word V)
    (hf : ∀ q, Interior q 2 → D.reliable α H V δ s (f q))
    (hu : Interior u (V+2)) (hh : D.active (0,0) (f u)) (l : Fin (N+1)) :
    D.present α H V s (0,l) (f (ride (word.take l.val) u)) ∧
    D.family α H V s V (D.origin δ (f u)) (D.station α δ (0,l) (f (ride (word.take l.val) u))) := by
  have he := D.track_rep ho hw hf hu hh l
  exact ⟨he.1,he.2.bound ((hw.pace.take l.val) _ _ _ (by rw [← List.map_take]; exact Chime.charge _ _))⟩

end Signal
end Mott.Wind
