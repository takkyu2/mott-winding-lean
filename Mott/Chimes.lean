module

public import Mott.Words
public import Mott.TripWeight
public import Mott.DistanceFilm

/-! # Uniform edge clocks, unordered meetings and fair transpositions -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

variable {ρ : ℝ}


abbrev Chime (L : ℕ) := Option (Edge L)

def Full (P : PM (Chime L)) (ρ : ℝ) := ∀ e, P.p (some e) = ρ

def EdgeBound (P : PM (Chime L)) (ρ : ℝ) := ∀ e, P.p (some e) ≤ ρ

namespace Chime
variable {x y : Site L} {P : PM (Chime L)}

def meets : Chime L → Site L → Prop
  | none, _ => False
  | some e, x => src e = x ∨ dst e = x

def exchange : Chime L → Perm (Site L)
  | none => 1
  | some e => swap (src e) (dst e)

def act (c : Chime L) (b : Bool) := if b then exchange c else 1

theorem act_self (c : Chime L) (b : Bool) (x : Site L) :
    act c b (act c b x) = x := by
  cases c <;> cases b <;> simp [act,exchange]

theorem stay {c : Chime L} (hx : ¬meets c x) (b : Bool) : act c b x = x := by
  cases c with
  | none => simp [act,exchange]
  | some e =>
    rw [meets] at hx
    cases b
    · rfl
    exact swap_apply_of_ne_of_ne (Ne.symm (not_or.mp hx).1) (Ne.symm (not_or.mp hx).2)

theorem near (c : Chime L) (b : Bool) (x : Site L) :
    act c b x ∈ (cubicGraph L).hood x := by
  by_cases h : meets c x
  · cases c with
    | none => contradiction
    | some e =>
      cases b with
      | false => exact (cubicGraph L).self x
      | true =>
        change swap (src e) (dst e) x ∈ _
        rcases h with rfl|rfl
        · rw [swap_apply_left]; exact cubicGraph_edge e
        rw [swap_apply_right]; exact (cubicGraph L).flip (cubicGraph_edge e)
  rw [stay h]; exact (cubicGraph L).self _

def toll (c : Chime L) (x : Site L) : ℕ := if meets c x then 1 else 0

theorem moved (c : Chime L) (b : Bool) (x : Site L) :
    separation x (act c b x) ≤ toll c x := by
  by_cases h : meets c x
  · have hh := (cubic_sep x (near c b x)).2
    rwa [sep_self,zero_add,← show toll c x = 1 from ite_eq_left h] at hh
  simp [toll,h,stay h]

theorem toll_same (c : Chime L) (b : Bool) (x : Site L) :
    toll c (act c b x) = toll c x := by
  by_cases h : meets c x
  · cases c with
    | none => contradiction
    | some e =>
      cases b
      · rfl
      rcases h with rfl|rfl <;> simp [act,exchange,toll,meets]
  rw [stay h]

theorem incidence (hρ : 0 ≤ ρ) (hp : EdgeBound P ρ) (x : Site L) :
    P.law.event (fun c => meets c x) ≤ 12*ρ := by
  rw [Weighted.event_flag,Weighted.eval,PM.law]
  simp only [Fintype.sum_option,meets,flag_zero (id : ¬False),mul_zero,zero_add]
  let A := univ.filter fun e : Edge L => src e = x
  let B := univ.filter fun e : Edge L => dst e = x
  have hh : (A ∪ B).card ≤ 12 :=
    (card_union_le _ _).trans (Nat.add_le_add (src_six L x) (dst_six L x))
  calc
    _ = ∑ e ∈ A ∪ B, P.p (some e) := by
      have he : univ.filter (fun e : Edge L => src e = x ∨ dst e = x) = A ∪ B := by
        ext; simp [A,B]
      rw [← he,sum_filter]
      refine sum_congr rfl fun e _ => ?_
      by_cases he : src e = x ∨ dst e = x <;> simp [flag,he]
    _ ≤ ∑ _e ∈ A ∪ B, ρ := sum_le_sum fun e _ => hp e
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hh) hρ

theorem one_mark (hp : Full P ρ) (e : Edge L) :
    P.law.event (fun c => c = some e) = ρ := by
  simp [Weighted.event,Weighted.eval,PM.law,hp e]

end Chime
end Mott
