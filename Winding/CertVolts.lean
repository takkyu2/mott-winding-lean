module

public import Winding.CertKey

/-! # Transport through a contact along the old route under every admissible new configuration -/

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


abbrev family (α : Stamp N M ≃ τ) (H V : ℕ) (s : Site L) :=
  Cert.Rep (D.retains α H V s) D.currents (D.links α H V s)

def volts (δ : Site L) (v : Port p n m) (ω : Test B) := (D.repin ω).relative δ v

def origin (δ : Site L) (a : Fin p) (ω : Test B) := (D.repin ω).reading δ (0,0) a

def station (α : Stamp N M ≃ τ) (δ : Site L) (h : Stamp N M) (a : Fin p) (ω : Test B) :=
  (D.repin ω).potential α δ h a

def present (α : Stamp N M ≃ τ) (H V : ℕ) (s : Site L) (h : Stamp N M) (a : Fin p) :=
  ∀ ω, D.retains α H V s ω → (D.repin ω).readyAt α h a

theorem volts_step (ω : Test B) (hv : v ∈ (D.repin ω).wire) (ht : D.path v ∈ (D.repin ω).wire)
    (hn : (D.repin ω).focus ≠ D.path v) (hs : cushioned 1 δ (B.chart.site (D.path v))) :
    D.volts δ v ω - D.volts δ (D.path v) ω =
      Probe.signed D.net (D.repin ω).wire
        (Probe.gap D.net (D.repin ω).wire (D.repin ω).focus (D.repin ω).charge) v := by
  have he : (D.repin ω).charge (D.path v) = gauge D.axis δ (B.chart.dest (D.path v)) -
      gauge D.axis δ (B.chart.dest v) := by
    rw [charge,centered,ite_eq_right hn,sub_zero,filmD_site,seam_at B.large hs
      (B.follows_edge (D.path v)),D.moves]
    rfl
  rw [Probe.edge_current D.net (B.contacts.built _) (a := D.c) (c := ω.1) (T := (D.repin ω).wire) rfl
    (D.repin ω).neutral hv ht,volts,volts,relative,relative,incoming,entering,entering,he]
  change _ - (field D.net (D.repin ω).wire (D.repin ω).focus (D.repin ω).charge (D.path v) +
    (_ - _) - gauge D.axis δ _) = (D.repin ω).incoming v - field D.net (D.repin ω).wire
      (D.repin ω).focus (D.repin ω).charge (D.path v)
  change (D.repin ω).incoming v - gauge D.axis δ _ - _ = _
  ring

set_option maxHeartbeats 800000 in
theorem step_rep (hj : j ∈ D.links α H V s) (hi : B.Input j v)
    (hv : ∀ ω, D.retains α H V s ω → v ∈ (D.repin ω).wire)
    (hn : ∀ ω, (D.repin ω).focus ≠ D.path v) (hs : cushioned 1 δ (B.chart.site (D.path v))) :
    (∀ ω, D.retains α H V s ω → D.path v ∈ (D.repin ω).wire) ∧
      D.family α H V s 1 (D.volts δ v) (D.volts δ (D.path v)) := by
  have hh := hv (D.c,D.root) (D.retains_self α H V s)
  rw [repin_self] at hh
  have ht (ω) (hw : D.retains α H V s ω) : D.path v ∈ (D.repin ω).wire :=
    hw (mem_inter.mpr ⟨D.forward hh,D.key_output hj hi⟩)
  refine ⟨ht,?_⟩
  have he (ω) (hw : D.retains α H V s ω) := D.volts_step ω (hv _ hw) (ht _ hw) (hn ω) hs
  change v = D.net.left j ∨ v = D.net.right j at hi
  rcases hi with rfl|rfl
  · refine Cert.Rep.at_gate hj fun ω hw => ?_
    rw [he _ hw,Probe.signed_left D.net (B.contacts.built _)]
    rfl
  apply Cert.Rep.symm
  refine Cert.Rep.at_gate hj fun ω hw => ?_
  rw [← neg_sub (D.volts δ (D.net.right j) ω),he _ hw,Probe.signed_right D.net (B.contacts.built _)]
  unfold currents Probe.voltageGap Probe.extend
  rw [neg_ite,neg_neg,neg_zero]
  rfl

end Signal
end Mott.Wind
