module

public import Mott.Short
public import Mott.Counting

/-! # Occupation of an arc before its first arrival and a short-cycle bound -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

variable {p t r : ℕ} {f g : Wiring p} {i j a b : Fin p}


@[simp] theorem mem_orbit : j ∈ orbit f i ↔ f.SameCycle i j := by simp [orbit]

theorem orbit_eq (h : f.SameCycle i j) : orbit f i = orbit f j :=
  (orbit_const (mem_orbit.mpr h)).symm

theorem orbit_positive (f : Wiring p) (i : Fin p) : 0 < (orbit f i).card :=
  card_pos.mpr ⟨i,orbit_self f i⟩

theorem power_order (hr : (f^r) i = j)
    (hf : ∀ n : ℕ, n < r → (f^n) i ≠ j) :
    Set.InjOn (fun n : ℕ => (f^n) i) ↑(range (r+1)) := by
  have ht (a b : ℕ) (hab : a < b) (hb : b ≤ r) (h : (f^a) i = (f^b) i) : False := by
    apply hf (r-b+a) (by omega)
    rw [pow_add,Perm.mul_apply,h,← Perm.mul_apply,← pow_add,Nat.sub_add_cancel hb,hr]
  intro a ha b hb h
  have := mem_range.mp ha
  have := mem_range.mp hb
  rcases lt_trichotomy a b with he|he|he
  · exact (ht a b he (by omega) h).elim
  · exact he
  exact (ht b a he (by omega) h.symm).elim

theorem orbit_distance (h : f.SameCycle i j) :
    ∃ r : ℕ, r < (orbit f i).card ∧ (f^r) i = j ∧
      ∀ n : ℕ, n < r → (f^n) i ≠ j := by
  obtain ⟨u,hu⟩ := h.exists_nat_pow_eq
  obtain ⟨r,_,hr,hf⟩ := (show Short f u i j from ⟨u,le_rfl,hu⟩).first
  refine ⟨r,?_,hr,hf⟩
  have he := card_le_card_of_injOn (fun n : ℕ => (f^n) i)
    (t := orbit f i) (fun n _ => mem_orbit.mpr (Perm.sameCycle_pow_right.mpr .rfl))
    (power_order hr hf)
  rwa [card_range] at he

theorem orbit_short (h : f.SameCycle i j) (ht : (orbit f i).card ≤ t) : Short f t i j := by
  obtain ⟨r,hr,he,_⟩ := orbit_distance h
  exact ⟨r,hr.le.trans ht,he⟩

theorem orbit_round (f : Wiring p) (i : Fin p) :
    ∃ r : ℕ, r+1 ≤ (orbit f i).card ∧ (f^(r+1)) i = i := by
  obtain ⟨r,hr,he,_⟩ := orbit_distance
    (show f.SameCycle (f i) i from Perm.sameCycle_apply_left.mpr .rfl)
  rw [orbit_eq (show f.SameCycle (f i) i from Perm.sameCycle_apply_left.mpr .rfl)] at hr
  exact ⟨r,hr,by rwa [pow_succ,Perm.mul_apply]⟩

theorem live_short {α : Type} [Finite α] {u : Fin p → α} {σ : Perm α} {P : Finset α}
    (hl : ∀ a, (σ^n) (u a) = u (f a)) (hn : 0 < n)
    (h : Live σ P (u i)) (ht : (orbit f i).card ≤ t) :
    u i ∈ shadow σ (t*n) P := by
  obtain ⟨r,hr,he⟩ := orbit_round f i
  have hh (k : ℕ) : (σ^(k*n)) (u i) = u ((f^k) i) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul,Nat.add_comm,pow_add,Perm.mul_apply,ih,hl,pow_succ',Perm.mul_apply]
  let D := (r+1)*n
  have hp : 0 < D := by unfold D; positivity
  have h₀ : (σ^D) (u i) = u i := (hh _).trans (congrArg u he)
  obtain ⟨z,hz,hz'⟩ := h
  obtain ⟨m,hm⟩ := hz'.symm.exists_nat_pow_eq
  have hh' (l : ℕ) : (σ^(D*l)) (u i) = u i := by
    induction l with
    | zero => simp
    | succ l ih => rw [Nat.mul_succ,pow_add,Perm.mul_apply,h₀,ih]
  refine shadow_later ((Nat.mod_lt m hp).le.trans
    (Nat.mul_le_mul_right _ (hr.trans ht))) ?_
  rw [← hh' (m/D),← Perm.mul_apply,← pow_add,Nat.mod_add_div,hm]
  exact hz

end Mott
