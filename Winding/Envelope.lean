module

public import Winding.Oscillation

/-! # Lower envelopes preserve the bound for disjoint increases -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind.Probe
set_option synthInstance.maxSize 512

variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  {f g : Perm α} {e x : α} {A B T : Finset α} {U : Finset (Finset α)}


variable (D : Switches ι α) (R : Finset α → ι → ℝ) {δ : ℝ}
  {ρ : α → ℝ} {C₀ : Finset α}

variable {a b v : Finset α → ℝ} {s t C M : ℝ}

structure Increasing (a : Finset α → ℝ) (C : ℝ) : Prop where
  mono : Monotone a
  steps : Fluctuates a C

theorem Increasing.upper (h : Increasing v C) (f : Perm α) (ha : A ∈ loops f) :
    ∑ B ∈ (loops f).erase A, (v (A ∪ B) - v A) ≤ C :=
  (sum_le_sum fun _ _ => (le_abs_self _).trans_eq (abs_sub_comm _ _)).trans (h.steps f A ha)

theorem increasing_of_steps (h : Monotone v)
    (he : ∀ f : Perm α, ∀ A ∈ loops f, ∑ B ∈ (loops f).erase A, (v (A ∪ B) - v A) ≤ C) :
    Increasing v C := by
  refine ⟨h,fun f A ha => ?_⟩
  refine le_trans (sum_le_sum ?_) (he f A ha)
  intro B _
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (h subset_union_left))]

theorem inc_const (h : 0 ≤ C) (t : ℝ) : Increasing (fun _ : Finset α => t) C :=
  increasing_of_steps monotone_const (fun _ _ _ => by simpa using h)

theorem Increasing.add (ha : Increasing a C) (hb : Increasing b M) :
    Increasing (fun T => a T + b T) (C+M) := by
  refine increasing_of_steps (fun _ _ h => add_le_add (ha.mono h) (hb.mono h)) ?_
  intro f A hx
  refine le_trans ?_ (add_le_add (ha.upper f hx) (hb.upper f hx))
  rw [← sum_add_distrib]
  exact (sum_congr rfl fun _ _ => by ring).le

theorem inc_total {X : Type} {I : Finset X} {a : X → Finset α → ℝ} {b : X → ℝ}
    (he : ∀ i ∈ I, Increasing (a i) (b i)) :
    Increasing (fun T => ∑ i ∈ I, a i T) (∑ i ∈ I, b i) := by
  refine increasing_of_steps (fun _ _ h => sum_le_sum fun i hi => (he i hi).mono h) ?_
  intro f A hA
  simp only [← sum_sub_distrib]
  rw [sum_comm]
  exact sum_le_sum fun i hi => (he i hi).upper f hA

theorem Increasing.ratio (h : Increasing a (s*C)) (hs : 0 < s) (t : ℝ) :
    Increasing (fun T => (a T + t)/s) C := by
  refine increasing_of_steps
    (fun _ _ e => div_le_div_of_nonneg_right (add_le_add_left (h.mono e) _) hs.le) ?_
  intro f A hA
  simp only [← sub_div,add_sub_add_right_eq_sub,← sum_div,div_le_iff₀ hs]
  exact (h.upper f hA).trans_eq (mul_comm s C)

theorem Increasing.ramped (h : Increasing a C) (hs : 0 < s) :
    Increasing (fun T => ramp s (a T)) (C/s) := by
  have hh (T U : Finset α) (ht : T ⊆ U) :
      0 ≤ ramp s (a U) - ramp s (a T) ∧
      ramp s (a U) - ramp s (a T) ≤ (a U - a T)/s := by
    simpa only [add_sub_cancel] using
      ramp_inc (a := a T) hs (sub_nonneg.mpr (h.mono ht))
  refine increasing_of_steps (fun T U ht => sub_nonneg.mp (hh T U ht).1) ?_
  intro f A hA
  refine (sum_le_sum fun B _ => (hh A (A ∪ B) subset_union_left).2).trans ?_
  rw [← sum_div]
  exact div_le_div_of_nonneg_right (h.upper f hA) hs.le

def envelope (G : Set (Finset α → ℝ)) (T : Finset α) :=
  sInf ((fun v => v T) '' G)

variable {G : Set (Finset α → ℝ)}

omit [Fintype α] in
theorem envelope_le (hG : ∀ v ∈ G, ∀ T, 0 ≤ v T)
    (h : v ∈ G) (T : Finset α) : envelope G T ≤ v T := by
  refine csInf_le ⟨0,?_⟩ ⟨v,h,rfl⟩
  rintro _ ⟨w,hw,rfl⟩
  exact hG w hw T

omit [Fintype α] in
theorem le_envelope (hG : G.Nonempty) (he : ∀ v ∈ G, s ≤ v T) : s ≤ envelope G T := by
  refine le_csInf (hG.image _) ?_
  rintro _ ⟨v,hv,rfl⟩
  exact he v hv

theorem inc_envelope (hn : G.Nonempty) (hG : ∀ v ∈ G, ∀ T, 0 ≤ v T)
    (he : ∀ v ∈ G, Increasing v C) : Increasing (envelope G) C := by
  refine increasing_of_steps (fun T U ht => le_envelope hn fun v hv =>
    (envelope_le hG hv T).trans ((he v hv).mono ht)) ?_
  intro f A ha
  let S := (loops f).erase A
  have hh (v) (hv : v ∈ G) :
      ∑ B ∈ S, envelope G (A ∪ B) - (S.card:ℝ) * v A ≤ C := by
    have h := (he v hv).upper f ha
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at h
    exact (sub_le_sub (sum_le_sum fun _ _ => envelope_le hG hv _) le_rfl).trans h
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
  by_cases hs : S.card = 0
  · obtain ⟨v,hv⟩ := hn
    change ∑ B ∈ S, envelope G (A ∪ B) - (S.card:ℝ) * envelope G A ≤ C
    simpa only [hs,Nat.cast_zero,zero_mul] using hh v hv
  have hp : 0 < (S.card:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs)
  rw [sub_le_comm, mul_comm]
  apply (div_le_iff₀ hp).mp
  refine le_envelope hn fun v hv => ?_
  rw [div_le_iff₀ hp,mul_comm (v A),sub_le_comm]
  exact hh v hv

end Mott.Wind.Probe
