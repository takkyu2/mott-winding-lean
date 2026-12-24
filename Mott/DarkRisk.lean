module

public import Mott.Regroup

/-! # Simultaneous control of excess dark slots at arbitrary cuts -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

open BoxGrid Chime
open scoped Fin.NatCast
variable {ι : Type} [DecidableEq ι] {p N M H B R W a d b K S : ℕ}
  {x y X Z : Point} {z v : Port p N M} {i : Fin (M+1)}
  {T E₀ P : Finset (Port p N M)} {c : Toss ι} {Y : Survey (Port p N M)}

namespace Atlas
variable {F : Atlas ι p N M H} {A : Point → Prop}

variable {ℓ : Layout H} {G : ℕ → Point → Prop} {U : Finset Point}

variable {C : ℕ}

variable {ε q δ : ℝ}

variable {V : Finset Point}

variable [Fintype ι]


theorem event_none {W : Weighted Ω} {Q : Ω → Prop} (h : ∀ ω, ¬Q ω) : W.event Q = 0 := by
  rw [Weighted.event_flag,show (fun ω => flag (Q ω)) = fun _ => (0:ℝ) from
    funext fun ω => flag_zero (h ω),Weighted.eval_const,zero_mul]

theorem Avoid.event (h : F.Avoid ℓ A ε P) (he : 0 ≤ ε) (ht : F.Trial ℓ A T) :
    (fair ι).law.event (fun c => ∀ z ∈ T, ¬ Live (F.machine.run c) P z) ≤ ε^T.card := by
  by_cases hd : Disjoint T P
  · exact h _ ht hd
  obtain ⟨z,hz,hp⟩ := not_disjoint_iff.mp hd
  rw [event_none (fun c hh => hh z hz ⟨z,hp,.rfl⟩)]
  positivity

def darkTest (F : Atlas ι p N M H) (ℓ : Layout H) (A : Point → Prop)
    (P : Finset (Port p N M)) (c : Toss ι) (X : Point) :=
  A X → ∀ i, F.quiet P c i ℓ.B ℓ.K X

omit [Fintype ι] in
theorem entries_witness (h : misses (F.darkTest ℓ A P) V c) :
    ∃ g : Entries M H ℓ.B ℓ.K V, ∀ z ∈ F.subjects g, ¬ Live (F.machine.run c) P z := by
  have hh (X : ↥V) : ∃ w : ↥(menu M H ℓ.B ℓ.K X.val), ∀ y ∈ w.val.2, F.dark P c w.val.1 y := by
    have hn := h _ X.property
    unfold darkTest at hn
    obtain ⟨i,hi⟩ := not_forall.mp (not_imp.mp hn).2
    obtain ⟨U,hu,ha⟩ := not_quiet ℓ.width hi
    exact ⟨⟨(i,U),mem_product.mpr ⟨mem_univ _,hu⟩⟩,ha⟩
  choose g hg using hh
  refine ⟨g,?_⟩
  intro z hz
  obtain ⟨u,_,hu⟩ := mem_biUnion.mp hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  exact hg u x hx

theorem dark_joint (h : F.Avoid ℓ A ε P) (he : 0 < ε) (hh : 8 ≤ ℓ.σ^2)
    (ha : ∀ X, A X → F.Sound ℓ.B X)
    (ho : options M H ℓ.B ℓ.K * ε^ℓ.K ≤ ε^32768)
    (hv : Spread ℓ.b ℓ.n 1 V) (hs : Separated V) :
    (fair ι).law.event (misses (F.darkTest ℓ A P) V) ≤ (ε^32768)^V.card := by
  by_cases hx : ∀ X ∈ V, A X
  swap
  · rw [event_none (fun c h' => hx fun X hX =>
      by_contra fun hn => h' X hX fun h₀ => (hn h₀).elim)]
    positivity
  have ht (X) (hX : X ∈ V) := ha _ (hx X hX)
  let event := fun (g : Entries M H ℓ.B ℓ.K V) (c : Toss ι) =>
    ∀ z ∈ F.subjects g, ¬ Live (F.machine.run c) P z
  have hp (g) : (fair ι).law.event (event g) ≤ ε^(ℓ.K*V.card) := by
    rw [Nat.mul_comm,← subjects_card g ht]
    exact h.event he.le (subjects_trial _ hv hh hs hx ht)
  refine ((fair ι).law.event_union univ event (fun c _ hc => by
    obtain ⟨g,hg⟩ := entries_witness hc; exact ⟨g,mem_univ _,hg⟩)).trans
      ((sum_le_sum (fun g _ => hp g)).trans ?_)
  rw [sum_const,card_univ,nsmul_eq_mul,pow_mul]
  have hc := entries_size M H ℓ.B ℓ.K V
  refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)) ?_
  rw [Nat.cast_pow,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) ho _

end Atlas
end Mott
