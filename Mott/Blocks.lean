module

public import Mott.Trials

/-! # Guard layers at the end of every unit of exchange time -/

@[expose] public section
noncomputable section
open Classical Finset
namespace Mott
set_option synthInstance.maxSize 512

variable {L K n m : ℕ} [NeZero K] {r w h : ℝ}
open Equiv
variable {d : ℕ} {e f : Edge L} {j l : Fin (m+1)}

variable {ι : Type} {I : Finset ι} {X Y : Finset (Site L)} {W : ι → Finset (Site L)}
  {R : ℕ} {s : ℝ}

variable {τ : Type} [Fintype τ] [DecidableEq τ]
open Thin Filter
open scoped Topology

variable {b Q V : ℕ} {q : ℝ}


structure Blocks (Q b d m : ℕ) : Prop where
  margin : 1 ≤ d
  long : 2*d ≤ b
  units : 1 ≤ Q
  count : m+1 = Q*(b+2*d)

namespace Blocks
variable (H : Blocks Q b d m)
include H

theorem width : b+2*d ≤ m+1 := by
  rw [H.count]
  exact Nat.le_mul_of_pos_left _ H.units

theorem limit (i : Fin Q) : (i.val+1)*(b+2*d) ≤ m+1 := by
  rw [H.count]
  exact Nat.mul_le_mul_right _ i.isLt

def tickAt (H : Blocks Q b d m) (t : Fin Q × Fin b) : Fin (m+1) :=
  ⟨t.1.val*(b+2*d) + d + t.2.val,by
    have ht := H.limit t.1
    rw [Nat.succ_mul] at ht
    omega⟩

theorem tick_lt {t u : Fin Q × Fin b} (h : t.1 < u.1) :
    (H.tickAt t).val + d < (H.tickAt u).val := by
  have he := Nat.mul_le_mul_right (b+2*d) (show t.1.val+1 ≤ u.1.val from h)
  rw [Nat.succ_mul] at he
  simp only [tickAt]
  omega

theorem injective : Function.Injective H.tickAt := by
  intro t u he
  have hf : t.1 = u.1 := by
    rcases lt_trichotomy t.1 u.1 with hl|hl|hl
    · have ha := H.tick_lt hl
      rw [he] at ha; omega
    · exact hl
    have ha := H.tick_lt hl
    rw [he] at ha; omega
  apply Prod.ext hf
  have hh := congrArg Fin.val he
  simp only [tickAt,hf,Nat.add_right_inj] at hh
  exact Fin.ext hh

def calendar (H : Blocks Q b d m) : Calendar (Fin Q × Fin b) m d where
  layer := ⟨H.tickAt,H.injective⟩
  start t := by
    intro h
    have hh : (H.tickAt t).val = 0 := congrArg Fin.val h
    simp only [tickAt] at hh
    have := H.margin
    omega
  room t := by
    have ht := H.limit t.1
    rw [Nat.succ_mul] at ht
    change t.1.val*(b+2*d) + d + t.2.val + d ≤ m
    omega

theorem off : (H.calendar.layersᶜ).card = Q*(2*d) := by
  rw [card_compl,H.calendar.layers_card,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_fin,Fintype.card_fin,H.count,Nat.mul_add,Nat.add_sub_cancel_left]

theorem covers {i : Fin Q} {k : Fin b} {l : Fin (m+1)}
    (hs : H.calendar.layer (i,k) ≤ l) (ht : l.val ≤ (H.calendar.layer (i,k)).val + d) :
    i.val*(b+2*d) < l.val ∧ l.val < (i.val+1)*(b+2*d) := by
  change i.val*(b+2*d) + d + k.val ≤ l.val at hs
  change l.val ≤ i.val*(b+2*d) + d + k.val + d at ht
  have := H.margin
  rw [Nat.succ_mul i.val (b+2*d)]
  omega

end Blocks

structure Timing (s r q : ℝ) (V Q b d m : ℕ) (w : ℝ) : Prop where
  mesh : MeshSize s r w m
  blocks : Blocks Q b d m
  accuracy : Accuracy s r q V d (Q*(2*d))
  low : (Q:ℝ) ≤ 2*s
  high : s ≤ 2*Q

namespace Timing
variable (H : Timing s r q V Q b d m w)
include H

theorem mean_time : 1/8 ≤ (b:ℝ) * (w*r^2) ∧ (b:ℝ) * (w*r^2) ≤ 1 := by
  have hq : 0 < (Q:ℝ) := by exact_mod_cast H.blocks.units
  have ht := H.mesh.balance
  rw [H.blocks.count,Nat.cast_mul,Nat.cast_add] at ht
  have hb : ((2*d:ℕ):ℝ) ≤ b := by exact_mod_cast H.blocks.long
  have ht' := H.mesh.lower
  have hw : 0 ≤ w*r^2 := mul_nonneg (by linarith) (sq_nonneg r)
  have hh := mul_le_mul_of_nonneg_right hb hw
  have hl := mul_nonneg (Nat.cast_nonneg (α := ℝ) (2*d)) hw
  constructor
  · apply le_of_mul_le_mul_left _ hq
    linarith only [H.low,ht,mul_le_mul_of_nonneg_left hh hq.le]
  apply le_of_mul_le_mul_left _ hq
  linarith only [H.high,ht,mul_nonneg hq.le hl]

def chance (X : Finset (Site L)) (a : ℝ) := a / (1 + load ↥(touches X) a)

theorem frequency (hx : X.card ≤ V) (hn : 2048 ≤ n+1) :
    1/32 ≤ (b:ℝ) * chance X (bellRate n d r w) ∧
    (b:ℝ) * chance X (bellRate n d r w) ≤ 2 := by
  have ha := (H.mesh.bell_estimate hn H.blocks.margin).1
  have ht := bellRate_bounds H.mesh.lower H.mesh.upper r hn H.blocks.margin
  have hb := H.mean_time
  have h₀ := load_nonneg ↥(touches X) ha
  have h₁ := (H.mesh.load_bound hn H.blocks.margin hx).trans H.accuracy.dilute
  have hp := add_pos_of_pos_of_nonneg one_pos h₀
  rw [chance,← mul_div_assoc,le_div_iff₀ hp,div_le_iff₀ hp]
  constructor
  · linarith only [hb.1,h₁,mul_le_mul_of_nonneg_left ht.1 (Nat.cast_nonneg (α := ℝ) b)]
  linarith only [hb.2,h₀,mul_le_mul_of_nonneg_left ht.2 (Nat.cast_nonneg (α := ℝ) b)]

end Timing
end Mott
