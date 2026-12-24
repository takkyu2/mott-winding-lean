module

public import Mott.Fugacity

/-! # Telescoping arbitrary site potentials along the directed legs -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace Mott

variable {S : Type} [Fintype S] [DecidableEq S] {K n m : ℕ}
  {B : Matrix S S ℝ} {h t w : ℝ} {z : Film S K n m} {G : Vicinity S}

def chargeMoment (φ : S → ℝ) (v : S → ℕ) := ∑ x, (v x : ℝ) * φ x

def flux (φ : S → ℝ) (u : Draw S K) :=
  ∑ x, ∑ k, (φ ((u x).2 k) - φ x)

theorem draw_moment (φ : S → ℝ) (u : Draw S K) :
    chargeMoment φ (arrive u) = ∑ x, ∑ k, φ ((u x).2 k) := by
  simp only [chargeMoment,arrive,send,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
    sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => by rw [sum_comm]; simp

theorem flux_eq (φ : S → ℝ) (u : Draw S K) :
    flux φ u = chargeMoment φ (arrive u) - chargeMoment φ (input u) := by
  rw [draw_moment]
  simp only [flux,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    chargeMoment,input]

theorem film_flux (hv : Valid z) (φ : S → ℝ) :
    ∑ j, ∑ i, flux φ (z j i) =
      chargeMoment φ (finalCount z) - chargeMoment φ (initial z) := by
  simp only [flux_eq]
  exact hv.telescopes _

theorem open_balance {u v : S → ℕ} {a b : S} (ho : openJoin a b v u ≠ 0) :
    ∀ x, u x + (if a = x then 1 else 0) = v x + (if b = x then 1 else 0) := by
  unfold openJoin at ho
  split at ho
  · assumption
  contradiction

theorem open_flux {a b : S} (hz : filmWeight B h t (openJoin a b) z ≠ 0) (φ : S → ℝ) :
    ∑ j, ∑ i, flux φ (z j i) = φ a - φ b := by
  rw [film_flux (film_linked hz)]
  have he := open_balance (right_ne_zero_of_mul hz)
  have hq (x : S) : ((initial z x : ℝ) * φ x + if a = x then φ x else 0) =
      ((finalCount z x : ℝ) * φ x + if b = x then φ x else 0) := by
    have h' := congrArg (fun k : ℕ => (k:ℝ) * φ x) (he x)
    simpa [add_mul,ite_mul] using h'
  have ht := sum_congr (s₁ := univ) rfl fun x _ => hq x
  simp only [sum_add_distrib,sum_ite_eq,mem_univ,ite_true] at ht
  unfold chargeMoment
  linarith

theorem flux_plateau {a b : S} (hz : filmWeight B h t (openJoin a b) z ≠ 0)
    {φ : S → ℝ} (he : ∀ j i x k, φ ((z j i x).2 k) = φ x) : φ a = φ b := by
  have hh := open_flux hz φ
  simp only [flux,he,sub_self,sum_const_zero] at hh
  exact sub_eq_zero.mp hh.symm

end Mott
