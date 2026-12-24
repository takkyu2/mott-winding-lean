module

public import Winding.Transport

/-! # Concatenation of routed records with second moments -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix
namespace Mott.Wind
set_option synthInstance.maxSize 512

variable {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] {K p n m : ℕ}

variable {A' : Type} [Fintype A']

theorem swap_sums {X Y : Type} [Fintype X] [Fintype Y] (f : X → Y → A → A' → ℝ) :
    (∑ x, ∑ y, ∑ a, ∑ b, f x y a b) = ∑ a, ∑ b, ∑ x, ∑ y, f x y a b := by
  let g : X × Y → A × A' → ℝ := fun v w => f v.1 v.2 w.1 w.2
  simpa only [Fintype.sum_prod_type,g] using sum_comm (s := univ) (t := univ) (f := g)

omit [DecidableEq S] in
theorem transfer_mul (R : Record S A) (M : Record S A')
    (π : A → Wiring p) (σ : A' → Wiring p)
    (d : A → Vector p) (e : A' → Vector p) (C : Finset (Fin p))
    (u v : Occ S p) (τ υ : Wiring p) (i j : Three) :
    (transfer R π d C * transfer M σ e C) ((u,τ),i) ((v,υ),j) =
      ∑ a, ∑ b, (∑ r, R.part u r a * M.part r v b) *
        (if σ b * π a * τ = υ then jet (tagged C τ (d a) + tagged C (π a * τ) (e b)) i j
          else 0) := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [transfer,of_apply,sum_mul_sum]
  have hh (r : Occ S p) :
      (∑ ρ, ∑ k, ∑ a, ∑ b,
        R.part u r a * factor C (π a) (d a) τ ρ i k *
        (M.part r v b * factor C (σ b) (e b) ρ υ k j)) =
      ∑ a, ∑ b, R.part u r a * M.part r v b *
        (if σ b * π a * τ = υ then jet (tagged C τ (d a) + tagged C (π a * τ) (e b)) i j
          else 0) := by
    rw [swap_sums]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [← factor_mul,mul_sum]
    refine sum_congr rfl fun ρ _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun k _ => by ring
  simp only [hh,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_comm

omit [DecidableEq S] in
theorem transfer_block {R : Record S A} (hr : R.Preserves)
    (π : A → Wiring p) (d : A → Vector p) (C : Finset (Fin p)) (n : ℕ) :
    transfer (R.block n) (fun w => cascade (π ∘ w)) (paths π d) C =
      transfer R π d C ^ (n+1) := by
  induction n with
  | zero =>
    ext ⟨⟨u,τ⟩,i⟩ ⟨⟨v,υ⟩,j⟩
    rw [pow_one,transfer,of_apply,← (Equiv.funUnique (Fin 1) A).symm.sum_comp]
    simp [transfer,Record.part,Record.block,Record.Match,paths_one]
  | succ n ih =>
    ext ⟨⟨u,τ⟩,i⟩ ⟨⟨v,υ⟩,j⟩
    rw [pow_succ',← ih,transfer_mul,transfer,of_apply,
      ← (Fin.consEquiv (fun _ : Fin (n+2) => A)).sum_comp,Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => sum_congr rfl fun w _ => ?_
    change (R.block (n+1)).part u v (Fin.cons a w) *
      factor C (cascade (π ∘ Fin.cons a w)) (paths π d (Fin.cons a w)) τ υ i j = _
    rw [factor,tagged_cons,cons_comp,cascade_cons]
    exact congrArg (· * _) (Record.join_sum hr u v a w).symm

/-- The three-dimensional block over the initial and final configurations. -/
def raw (p : ℕ) (δ : S → S → ℝ) (C : Finset (Fin p))
    (x y : Config S p) := ∑ j ∈ C, δ (x j) (y j)

def addJet (δ : S → S → ℝ) (C : Finset (Fin p)) (K : LabelKernel S p) :
    Matrix (Store S p) (Store S p) ℝ :=
  Matrix.of fun x y => K x.1 y.1 * jet (raw p δ C x.1 y.1) x.2 y.2

def framed (K : Matrix (Store S p) (Store S p) ℝ) : Matrix (JetFrame S p) (JetFrame S p) ℝ :=
  Matrix.of fun x y => K (place x.1.1 ∘ x.1.2,x.2) (place y.1.1 ∘ y.1.2,y.2) / seamFactor y.1.1

theorem framed_mul (K J : Matrix (Store S p) (Store S p) ℝ) :
    framed (K*J) = framed K * framed J := by
  ext ⟨⟨u,τ⟩,i⟩ ⟨⟨v,υ⟩,j⟩
  rw [framed,of_apply,Matrix.mul_apply,Matrix.mul_apply,Fintype.sum_prod_type,
    Fintype.sum_prod_type,Fintype.sum_prod_type,sum_places]
  rw [sum_div]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_div]
  refine sum_congr rfl fun ρ _ => ?_
  rw [sum_div,sum_div]
  exact sum_congr rfl fun k _ => by simp only [framed,of_apply]; ring

theorem framed_pow (K : Matrix (Store S p) (Store S p) ℝ) (n : ℕ) :
    framed (K^(n+1)) = framed K ^ (n+1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',framed_mul,ih,← pow_succ']

end Mott.Wind
