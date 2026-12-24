module

public import Winding.BackFlip

/-! # One backward step in a regular frame -/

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

def fee (B : Book τ L K n m p d) (v : Port p n m) (ρ : ℝ) :=
  if ∃ j, B.Input j v then ρ else 0

structure Drift (D : Signal B) (δ s : Site L) (H : ℕ) (W : Port p n m → ℝ) (ρ : ℝ) : Prop where
  positive : 0 ≤ ρ
  gradient : ∀ v ∈ D.wire, v.1 ≠ terminal n m →
    cushioned 1 δ (B.chart.dest v) → separation s (B.chart.dest v) ≤ 16*H →
    |W v - W (D.path v)| ≤ fee B v ρ

theorem Drift.bound (E : Drift D δ s H W ρ)
    (ht : l ≠ terminal n m)
    (hf : B.contacts.flip D.c (markPort D.π l a) = markPort D.π l b)
    (hb : localName (B := B) H δ s b)
    (hm : D.active (tick n m l) b) :
    D.active l a ∧ |read D.π W l a - read D.π W (tick n m l) b| ≤
      fee B (markPort D.π l a) ρ := by
  let v := markPort D.π l a
  have he := D.advances ht hf
  have ha : v ∈ D.wire := (loop_closed (listed D.path D.focus) _).mp (by
    unfold v; rw [he]; exact hm)
  have hd : B.chart.dest v = B.chart.site (markPort D.π (tick n m l) b) :=
    (D.moves v).symm.trans (congrArg _ he)
  have hn : separation s (B.chart.dest v) ≤ 16*H := by
    rw [hd]
    obtain ⟨t,ht',_,he',hc⟩ := hb
    rw [he']
    exact (sep_triangle _ t _).trans ((Nat.add_le_add_left (D.close ht' _) _).trans (by omega))
  have hw := E.gradient v ha ht (by rw [hd]; exact D.inside hb.valid _) hn
  unfold v at hw
  rw [he] at hw
  exact ⟨ha,hw⟩

structure Watch (D : Signal B) (α : Stamp N M ≃ τ) (H V : ℕ) (δ s : Site L)
    (f : Site T → Fin p) (hist : Stamp N M → Chime T) (P : Picker B.Mark (Stamp N M)) : Prop where
  order : Ordered B α
  names : ∀ q, Interior q 2 → localName (B := B) H δ s (f q)
  view : View (D.board α) f hist P
  speed : ∀ i, Slow (forwardList hist i) V

omit [NeZero L] [Fintype τ] in
theorem Watch.reverse (A : Watch D α H V δ s f histo P)
    (hu : Interior u 3) (hi : B.Input j (markPort D.π (B.path j).a (f u))) :
    ∃ d : Bool, meets (histo (moment B α j)) u ∧
      B.contacts.flip D.c (markPort D.π (B.path j).a (f (act (histo (moment B α j)) d u))) =
        markPort D.π (B.path j).a (f u) ∧
      B.Input j (markPort D.π (B.path j).a (f (act (histo (moment B α j)) d u))) := by
  let t := moment B α j
  obtain ⟨d,hd⟩ := P.exists_bit t D.c
  have he := D.board_input (α := α) hi rfl
  have hm := (A.view.gate t u (hu.mono (by decide)) j).mp he
  have hn : Interior (act (histo t) d u) 2 := by
    have hh := moved (histo t) d u
    rw [Chime.toll,ite_eq_left hm.1] at hh
    exact hu.shift (by omega)
  exact ⟨d,hm.1,invert D he (A.names _ hn).valid
    (congrArg Prod.snd (A.view.rule t u (hu.mono (by decide)) _ _ hd))⟩

end Mott.Wind.Back
