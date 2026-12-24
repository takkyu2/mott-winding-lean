module

public import Winding.CertRep

/-! # A bounded pseudometric for transporting representations through detours -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind.Cert
set_option synthInstance.maxSize 512

variable {ι Ω : Type} [Fintype ι] {P Q : Ω → Prop} {W : Ω → ι → ℝ}
  {J K : Finset ι} {m n c : ℕ} {j : ι} {f g h u v : Ω → ℝ}


theorem exists_cost (P : Ω → Prop) (W : Ω → ι → ℝ) (J : Finset ι) (c : ℕ) (f g : Ω → ℝ) :
    ∃ n, n = c ∨ Rep P W J n f g := ⟨c,Or.inl rfl⟩

def dist (P : Ω → Prop) (W : Ω → ι → ℝ) (J : Finset ι) (c : ℕ) (f g : Ω → ℝ) :=
  Nat.find (exists_cost P W J c f g)

theorem dist_le : dist P W J c f g ≤ c :=
  Nat.find_min' (exists_cost P W J c f g) (Or.inl rfl)

theorem dist_self : dist P W J c f f = 0 :=
  Nat.eq_zero_of_le_zero (Nat.find_min' (exists_cost P W J c f f) (Or.inr (Rep.same _ _ _ _ _)))

theorem of_dist (h : dist P W J (n+1) f g ≤ n) : Rep P W J n f g := by
  have hh : dist P W J (n+1) f g = n+1 ∨ Rep P W J (dist P W J (n+1) f g) f g :=
    Nat.find_spec (exists_cost _ _ _ _ _ _)
  exact (hh.resolve_left (by omega)).bound h

theorem Rep.tri (hf : Rep P W J n f g) (c : ℕ) (h : Ω → ℝ) :
    dist P W J c f h ≤ n + dist P W J c g h := by
  have hh : dist P W J c g h = c ∨ Rep P W J (dist P W J c g h) g h :=
    Nat.find_spec (exists_cost _ _ _ _ _ _)
  rcases hh with hc|hh
  · rw [hc]; exact dist_le.trans (Nat.le_add_left ..)
  exact Nat.find_min' (exists_cost _ _ _ _ _ _) (Or.inr (hf.trans hh))

theorem Rep.lip (hf : Rep P W J n f g) (c : ℕ) (h : Ω → ℝ) :
    |(dist P W J c f h : ℝ) - (dist P W J c g h : ℝ)| ≤ n := by
  have h₁ : (dist P W J c f h : ℝ) ≤ n + (dist P W J c g h : ℝ) := by exact_mod_cast hf.tri c h
  have h₂ : (dist P W J c g h : ℝ) ≤ n + (dist P W J c f h : ℝ) := by exact_mod_cast hf.symm.tri c h
  exact abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩

def price (n a b : ℕ) := 6*n*(2*(256*a)+1)*b

open Chime in
theorem detour {L k a b : ℕ} [NeZero L] {w : List (Ringing L)}
    {I : Site L → Prop} {F : Site L → Ω → ℝ} {x y : Site L} {A : Finset (Site L)}
    (hall : Every L k a (1024*a) w) (hs : Slow (w.map Prod.fst) n)
    (hb : ∀ x y, I x → I y → Contact w x y → Rep P W J b (F x) (F y))
    (hA : A.card + 2 ≤ k) (hi : ∀ z, separation x z ≤ 8*n → z ∉ A → I z)
    (hx : x ∉ A) (hy : y ∉ A) (hd : separation x y ≤ n) :
    Rep P W J (price n a b) (F x) (F y) := by
  let q := price n a b + 1
  let φ := fun z => (dist P W J q (F z) (F y) : ℝ)
  have hn : Bound w I φ b := fun u v hu hv ht => (hb u v hu hv ht).lip q (F y)
  have hh := hall.detour hs (Nat.cast_nonneg _) hn hA hi hx hy hd
  dsimp only [φ] at hh
  rw [dist_self,Nat.cast_zero,sub_zero,abs_of_nonneg (Nat.cast_nonneg _)] at hh
  apply of_dist
  rw [amplification] at hh
  unfold q price at *
  exact_mod_cast hh

end Mott.Wind.Cert
