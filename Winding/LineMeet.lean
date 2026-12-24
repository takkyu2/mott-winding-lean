module

public import Winding.LineTrack

/-! # Detours and comparisons across different settings -/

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

def toll (V : ℕ) := 2*(V:ℝ)+2

theorem toll_pos (V : ℕ) : 0 ≤ toll V := by unfold toll; positivity

/-- The two riders may follow different settings. Both readings are evaluated
    in the same voltage, on the same enlarged support. -/
theorem Meter.together (E : Meter B D.π U W δ (D.links α H V s) ρ)
    (G : recorded D α H V s U) (G' : recorded (D.repin ω) α H V s U)
    (ho : Ordered B α) (hw : Observed (D.board α) D.c f 0 word V)
    (hw' : Observed (D.board α) ω.1 f 0 word' V)
    (hf : ∀ q, Interior q 2 → D.reliable α H V δ s (f q))
    (hu : Interior u (V+2)) (hq : Interior q (V+2))
    (hh : D.active (0,0) (f u)) (hh' : (D.repin ω).active (0,0) (f q))
    (hm : ∃ l : Fin (N+1), ∃ j, InputOf (D.board α) j (person f 0 word u l) ∧
      InputOf (D.board α) j (person f 0 word' q l)) :
    |read D.π W (0,0) (f u) - read D.π W (0,0) (f q)| ≤ toll V*ρ := by
  obtain ⟨l,j,ha,hb⟩ := hm
  obtain ⟨_,hr,hu'⟩ := E.drift G ho hw hf hu hh l
  obtain ⟨_,hr',hq'⟩ := Meter.drift (D := D.repin ω) E G' ho hw' hf hq hh' l
  have hv := hf _ (hu.shift (Nat.add_le_add_right (hw.pace.prefix l.val u) 2))
  have hz := hf _ (hq.shift (Nat.add_le_add_right (hw'.pace.prefix l.val q) 2))
  have he := E.before (D := D) hv.1.valid hr ha
  have he' := E.before (D := D) hz.1.valid hr' hb
  have hg := E.pair _ (D.links_mem hv.1 hv.2 ha) _ _
    (D.fine_input ha).2 (D.fine_input hb).2 he.1 he'.1
  change |read D.π W (B.path j).a _ - read D.π W (B.path j).a _| ≤ _ at hg
  rw [he.2,he'.2] at hg
  change |read D.π W (0,0) (f q) - desk B D.π W α (0,l)
    (f (ride (word'.take l.val) q))| ≤ _ at hq'
  rw [abs_sub_comm] at hq'
  exact (abs_sub_le _ _ _).trans ((add_le_add hu' ((abs_sub_le _ _ _).trans
    (add_le_add hg hq'))).trans_eq (by unfold toll; ring))

def detourCost (V a : ℕ) := amplification V a * toll V

theorem detourCost_pos (V a : ℕ) : 0 ≤ detourCost V a := mul_nonneg (amp_pos _ _) (toll_pos _)

theorem Meter.detour [NeZero T] (E : Meter B D.π U W δ (D.links α H V s) ρ)
    (G : recorded D α H V s U) (ho : Ordered B α)
    (hv : View (D.board α) f histo P) (hc : Clocked (D.board α))
    (hf : ∀ q, Interior q 2 → localName (B := B) H δ s (f q))
    (hs : Slow (forwardList histo 0) V) (hw : Working histo P (scanRow 0) k₀ a₀ D.c)
    (hu : Interior u (9*V+2)) (hq : separation u q ≤ V)
    (hm : D.active (0,0) (f u)) (hm' : D.active (0,0) (f q))
    {A : Finset (Site T)} (ha : A.card+2 ≤ k₀)
    (he : ∀ v, separation u v ≤ 8*V → (v ∈ A ↔ ¬D.active (0,0) (f v))) :
    |read D.π W (0,0) (f u) - read D.π W (0,0) (f q)| ≤ detourCost V a₀ * ρ := by
  obtain ⟨y,hp,hg⟩ := hw
  have hw' := hv.observe hc hp hs
  let I := fun v => separation u v ≤ 8*V ∧ D.active (0,0) (f v)
  have hf' (z) (hz : Interior z 2) : D.reliable α H V δ s (f z) :=
    ⟨hf _ hz,D.rail_short hv hs hz⟩
  have hb : Bound (filmWord histo 0 y) I (fun v => read D.π W (0,0) (f v)) (toll V*ρ) := by
    intro v z hv hz hm
    have hv' := hv.1
    have hz' := hz.1
    have h₁ : Interior v (V+2) := hu.shift (by omega)
    have h₂ : Interior z (V+2) := hu.shift (by omega)
    exact E.together (ω := (D.c,D.root)) G G ho hw' hw' hf' h₁ h₂ hv.2 hz.2
      (hw'.find_contact h₁ h₂ hm)
  have h₁ : u ∉ A := fun h => (he u (by simp)).mp h hm
  have h₂ : q ∉ A := fun h => (he q (by omega)).mp h hm'
  rw [detourCost,mul_assoc]
  exact hg.detour hw'.pace (mul_nonneg (toll_pos _) E.nonneg) hb ha
    (fun z h h' => ⟨h,by_contra fun hz => h' ((he z h).mpr hz)⟩) h₁ h₂ hq

end Mott.Wind.Lines
