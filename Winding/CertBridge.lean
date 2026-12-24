module

public import Winding.CertCross

/-! # Selecting a representative from a strict majority with a short comparison -/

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


variable {U U' Z Z' : Finset (Port p n m)} {e e' : Samples ℓ}
  {A₁ A₂ : Finset (Samples ℓ)}

def Many (A : Finset (Samples ℓ)) := Fintype.card (Samples ℓ) < 2 * A.card

theorem Many.member (h : Many A₁) : A₁.Nonempty := card_pos.mp (by unfold Many at h; omega)

theorem Many.share (ha : Many A₁) (hb : Many A₂) : ∃ e, e ∈ A₁ ∧ e ∈ A₂ := by
  have he := card_union_add_card_inter A₁ A₂
  have hh := card_le_univ (A₁ ∪ A₂)
  unfold Many at ha hb
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < (A₁ ∩ A₂).card by omega)
  exact ⟨e,mem_inter.mp he⟩

def stands (α : Stamp N M ≃ τ) (ℓ : Layout H) (s : Site L)
    (U : Finset (Port p n m)) (e : Samples ℓ) :=
  ∃ A, Many A ∧ ∀ e' ∈ A, Cert.Rep (D.keeps U) D.currents (D.links α H ℓ.B s)
    (fare ℓ) (D.readingAt ℓ s e) (D.readingAt ℓ s e')

def delegate (α : Stamp N M ≃ τ) (ℓ : Layout H) (s : Site L) (U : Finset (Port p n m)) : Samples ℓ :=
  if h : ∃ e, D.stands α ℓ s U e then h.choose else 0

def bridge (α : Stamp N M ≃ τ) (ℓ : Layout H) (s t : Site L)
    (U Z : Finset (Port p n m)) :=
  (∃ e, D.stands α ℓ s U e) ∧ (∃ e', D.stands α ℓ t Z e') ∧
  ∃ A₁ A₂, Many A₁ ∧ Many A₂ ∧ ∀ e ∈ A₁, ∀ e' ∈ A₂,
    Cert.Rep (D.keeps (U ∪ Z)) D.currents (D.links α H ℓ.B s)
      (fare ℓ) (D.offsetAt ℓ s t e) (D.readingAt ℓ t e')

theorem delegate_ok (h : ∃ e, D.stands α ℓ s U e) : D.stands α ℓ s U (D.delegate α ℓ s U) := by
  rw [delegate,dite_eq_left h]
  exact h.choose_spec

theorem stands_mono (h : D.stands α ℓ s U e) (hu : U ⊆ U') : D.stands α ℓ s U' e := by
  obtain ⟨A,ha,he⟩ := h
  exact ⟨A,ha,fun e' he' => (he e' he').mono (fun ω hw => hu.trans hw) (Subset.refl _) le_rfl⟩

theorem bridge_mono (h : D.bridge α ℓ s t U Z) (hu : U ⊆ U') (hz : Z ⊆ Z') :
    D.bridge α ℓ s t U' Z' := by
  obtain ⟨⟨e₁,h₁⟩,⟨e₂,h₂⟩,A₁,A₂,ha,hb,he⟩ := h
  exact ⟨⟨e₁,D.stands_mono h₁ hu⟩,⟨e₂,D.stands_mono h₂ hz⟩,A₁,A₂,ha,hb,
    fun e hx e' hy => (he e hx e' hy).mono (fun ω hw => (union_subset_union hu hz).trans hw)
      (Subset.refl _) le_rfl⟩

def fixedPrice (ℓ : Layout H) := 3*fare ℓ

theorem bridge_rep (h : D.bridge α ℓ s t U Z) :
    Cert.Rep (D.keeps (U ∪ Z)) D.currents (D.links α H ℓ.B s ∪ D.links α H ℓ.B t)
      (fixedPrice ℓ) (D.offsetAt ℓ s t (D.delegate α ℓ s U))
      (D.readingAt ℓ t (D.delegate α ℓ t Z)) := by
  obtain ⟨h₁,h₂,A₁,A₂,ha,hb,hc⟩ := h
  obtain ⟨A,hh,hx⟩ := D.delegate_ok h₁
  obtain ⟨B',hh',hy⟩ := D.delegate_ok h₂
  obtain ⟨e,he,he'⟩ := hh.share ha
  obtain ⟨f,hf,hf'⟩ := hh'.share hb
  have hur (ω) (hw : D.keeps (U ∪ Z) ω) : D.keeps U ω := subset_union_left.trans hw
  have hzr (ω) (hw : D.keeps (U ∪ Z) ω) : D.keeps Z ω := subset_union_right.trans hw
  have hs : Cert.Rep (D.keeps (U ∪ Z)) D.currents (D.links α H ℓ.B s)
      (fare ℓ) (D.offsetAt ℓ s t (D.delegate α ℓ s U)) (D.offsetAt ℓ s t e) :=
    ((hx e he).mono hur (Subset.refl _) le_rfl).rewrite fun ω _ => by simp [offsetAt]
  have hm := hs.trans (hc e he' f hf')
  have ht := (hy f hf).symm.mono hzr (K := D.links α H ℓ.B s ∪ D.links α H ℓ.B t)
      subset_union_right le_rfl
  exact ((hm.mono (fun _ => id) subset_union_left le_rfl).trans ht).bound (by unfold fixedPrice; omega)

end Signal
end Mott.Wind
