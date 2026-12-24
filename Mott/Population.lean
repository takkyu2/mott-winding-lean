module

public import Mott.Scarce

/-! # Retaining one marked site in at least half the children at each generation -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

namespace BoxGrid



variable {b c : ℕ} {i j : Axis} {x y z : Point} {u v : Site b}

variable {d : ℕ}

variable {r j' t : ℕ} {X Y : Point} {V U W : Finset Point}

variable {A A' : Point → Prop} {G G' : ℕ → Point → Prop} {o : Point}
variable {H : ℕ} {f : Point → ℝ}

theorem Layered.half (hl : Layered b d G) (hb : 3 ≤ b) (hk : k < d) (hx : G (k+1) x) :
    (b:ℝ)^3 ≤ 2*((standing b G k x).card:ℝ) := by
  have hs := hl k hk x hx
  have hh := card_add_card_compl (standing b G k x)
  rw [site_card] at hh
  have ht := Nat.pow_le_pow_left hb 3
  exact_mod_cast (show b^3 ≤ 2*(standing b G k x).card by omega)

theorem Layered.population (hl : Layered b d G) (hb : 3 ≤ b) (hh : 0 < H)
    (hf : ∀ y, 0 ≤ f y) (ha : ∀ Y, G 0 Y → 1 ≤ ∑ y ∈ tiles H Y, f y)
    (hk : k ≤ d) (hx : G k x) :
    ((↑(H*b^k:ℕ)):ℝ)^3 ≤ (H:ℝ)^3 * 2^k * ∑ y ∈ tiles (H*b^k) x, f y := by
  induction k generalizing x with
  | zero =>
    simp only [pow_zero,mul_one]
    exact le_mul_of_one_le_right (by positivity) (ha x hx)
  | succ k ih =>
    have hp : 0 < b := by omega
    let T := standing b G k x
    let e := fun v => ∑ y ∈ tiles (H*b^k) (child b x v), f y
    have hu : ((T.card:ℝ) * ((↑(H*b^k:ℕ)):ℝ)^3) ≤
        (H:ℝ)^3 * 2^k * ∑ v, e v := by
      rw [← nsmul_eq_mul,← sum_const]
      refine (sum_le_sum (fun v hv => ih (by omega) (mem_standing.mp hv))).trans ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun v _ _ => sum_nonneg fun _ _ => hf _)) (by positivity)
    have hm := mul_le_mul_of_nonneg_left (hl.half hb hk hx)
      (by positivity : 0 ≤ ((↑(H*b^k:ℕ)):ℝ)^3)
    rw [pow_succ b,← Nat.mul_assoc,Nat.cast_mul,mul_pow,
      sum_tiles_mul (by positivity) hp,sum_tiles b,pow_succ (2:ℝ)]
    refine hm.trans ?_
    change _ ≤ (H:ℝ)^3 * (2^k * 2) * ∑ v, e v
    unfold T at hu
    linarith only [hu]

theorem layer_pair (hb : 0 < b) (d : ℕ) (o : Point) (A A' : Point → Prop) :
    Layered b d (meet (spine b d o (ready b A)) (ready b A')) := by
  intro k hk X h
  refine le_trans (card_le_card ?_)
    (two_holes b d A A' k hk X ⟨spine.now h.1,h.2⟩)
  intro u hu
  rw [mem_compl,mem_standing] at hu ⊢
  exact fun he => hu ⟨spine.child hb hk h.1 he.1,he.2⟩

end BoxGrid
end Mott
