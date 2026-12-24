module

public import Winding.LineMeet

/-! # Attaching every new seat to a recorded set of seats -/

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

omit [NeZero p] [NeZero L] [Fintype τ] [DecidableEq τ] in
theorem setting (P : Picker B.Mark (Stamp N M)) (c : Toss B.Mark) (i : Fin (M+1)) :
    ∃ y, P.Fits (scanRow i) c y := by
  choose y hy using fun l => P.exists_bit (scanRow i l) c
  exact ⟨y,hy⟩

theorem Meter.attach [NeZero T] (E : Meter B D.π (D.repin ω).wire W δ (D.links α H V s) ρ)
    (G : recorded D α H V s (D.repin ω).wire) (ho : Ordered B α)
    (hv : View (D.board α) f histo P) (hc : Clocked (D.board α))
    (hf : ∀ q, Interior q 2 → localName (B := B) H δ s (f q))
    (hs : Slow (forwardList histo 0) V) (hw : Working histo P (scanRow 0) k₀ a₀ D.c)
    (hT : 2 ≤ T) (ha : 0 < a₀) (hu : Interior u (3*V+3))
    (hm : (D.repin ω).active (0,0) (f u))
    {A : Finset (Site T)} (hA : A.card ≤ k₀)
    (he : ∀ v, separation u v ≤ 2*V+1 → ¬D.active (0,0) (f v) → v ∈ A) :
    ∃ q, separation u q ≤ 2*V+1 ∧ D.active (0,0) (f q) ∧
      |read D.π W (0,0) (f u) - read D.π W (0,0) (f q)| ≤ toll V*ρ := by
  obtain ⟨y,hp,hg⟩ := hw
  obtain ⟨y',hp'⟩ := setting P ω.1 0
  have hw' := hv.observe hc hp hs
  have hh := hv.observe hc hp' hs
  obtain ⟨q,hq,h₀⟩ := Meeting.crossing hT ha hg hA (Meeting.same histo 0 y y') u
  have hd := (sep_symm _ _).trans_le (h₀.near hw'.pace hh.pace)
  have hm' : D.active (0,0) (f q) := by_contra (fun hn => hq (he _ hd hn))
  have hf' (z) (hz : Interior z 2) : D.reliable α H V δ s (f z) :=
    ⟨hf _ hz,D.rail_short hv hs hz⟩
  have h₁ : Interior q (V+2) := hu.shift (by omega)
  have h₂ : Interior u (V+2) := hu.mono (by omega)
  refine ⟨q,hd,hm',?_⟩
  rw [abs_sub_comm]
  exact E.together (ω := ω) G (recorded.self _ _ _ _ _) ho hw' hh hf' h₁ h₂ hm' hm
    (h₀.gate hv hw' hh h₁ h₂)

end Mott.Wind.Lines
