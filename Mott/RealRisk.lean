module

public import Mott.LiveView
public import Mott.Independent

/-! # The forward test with the same bits in all overlapping windows -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

variable {ι τ γ : Type} {p : ℕ}

variable {N M T a : ℕ} [DecidableEq ι]

variable {R : ℕ} {X Y : Finset (Site L)} {θ : ℝ}
open Chime

theorem far.not_shared (h : far R X Y) (hr : 1 ≤ R) {e : Edge L} (hx : e ∈ touches X)
    (hy : e ∈ touches Y) : False := by
  have hh := (cubic_sep (src e) (cubicGraph_edge e)).2
  rw [sep_self,zero_add] at hh
  rcases mem_touches.mp hx with hx|hx <;> rcases mem_touches.mp hy with hy|hy <;>
    have ht := h _ hx _ hy <;> (try simp only [sep_self] at ht) <;> try omega
  rw [sep_symm] at ht; omega

def Working (x : τ → Chime T) (P : Picker ι τ) (e : Fin n ↪ τ) (k a : ℕ) (c : Toss ι) :=
  P.Extends e (fun y => Every T k a (1024*a) (realized (x ∘ e) y)) c

omit [DecidableEq ι] in
theorem not_working_local (x : τ → Chime T) (P : Picker ι τ) (e : Fin n ↪ τ) (k a : ℕ) :
    Localized P.sees (fun c => ¬Working x P e k a c) := P.localized e _

theorem not_working [Fintype ι] [DecidableEq τ] [Fintype τ]
    (x : τ → Chime T) (P : Picker ι τ) (e : Fin n ↪ τ) (k a : ℕ) :
    (fair ι).law.event (fun c => ¬Working x P e k a c) ≤ risk k a (x ∘ e) :=
  P.risk e _

theorem together_bound [Fintype ι] [DecidableEq τ] [Fintype τ]
    {I : Finset γ} (x : γ → τ → Chime T) (P : γ → Picker ι τ) (e : γ → Fin n ↪ τ)
    (h : ∀ j ∈ I, risk k a (x j ∘ e j) ≤ θ)
    (hs : ∀ j ∈ I, ∀ l ∈ I, j ≠ l → ∀ i, (P j).sees i → ¬(P l).sees i) :
    (fair ι).law.event (fun c => ∀ j ∈ I, ¬Working (x j) (P j) (e j) k a c) ≤ θ^I.card :=
  (fair ι).independent_upper (fun _ _ => not_working_local _ _ _ _ _) hs
    (fun j hj => (not_working _ _ _ _ _).trans (h j hj))

set_option synthInstance.maxSize 512
variable {K d : ℕ} [NeZero K] [NeZero T] [NeZero L]
  (B : Book τ L K n m p d) (α : Stamp N M ≃ τ)

theorem Book.disjoint_seen {F G : Frame T L} {x y : τ → Chime T}
    (hf : B.Shows F x) (hg : B.Shows G y) (h : far R F.window G.window)
    (hr : 1 ≤ R) (i : B.Mark) (hi : (B.scanner α F).sees i) :
    ¬(B.scanner α G).sees i :=
  fun hj => h.not_shared hr ((B.sees_iff α hf).mp hi) ((B.sees_iff α hg).mp hj)

end Mott
