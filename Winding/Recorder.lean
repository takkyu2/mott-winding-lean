module

public import Winding.MeshLimit

/-! # Recording a finite-dimensional additive representation along every routed path -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix
namespace Mott.Wind
set_option synthInstance.maxSize 512

structure Recorder where
  read : ℝ → Matrix Three Three ℝ
  zero : read 0 = 1
  add : ∀ x y : ℝ, read (x+y) = read x * read y

namespace Recorder

def squares : Recorder := ⟨jet,jet_zero,jet_add⟩

variable (P : Recorder)
variable {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] {K p n m : ℕ}
variable {A' : Type} [Fintype A']

def factor (C : Finset (Fin p)) (π : Wiring p) (d : Vector p)
    (τ σ : Wiring p) (i j : Three) : ℝ :=
  if π * τ = σ then P.read (tagged C τ d) i j else 0

theorem factor_mul (C : Finset (Fin p)) (π σ : Wiring p) (d e : Vector p)
    (τ υ : Wiring p) (i j : Three) :
    (∑ ρ : Wiring p, ∑ k, factor P C π d τ ρ i k * factor P C σ e ρ υ k j) =
      if σ * π * τ = υ then P.read (tagged C τ d + tagged C (π * τ) e) i j else 0 := by
  rw [sum_eq_single_of_mem (π*τ) (mem_univ _)]
  · simp only [factor,ite_true,P.add,mul_assoc,Matrix.mul_apply]
    split <;> simp_all
  intro ρ _ hρ
  simp only [factor,ite_eq_right (Ne.symm hρ),zero_mul,sum_const_zero]

def transfer (R : Record S A) (π : A → Wiring p) (d : A → Vector p) (C : Finset (Fin p)) :
    Matrix (JetFrame S p) (JetFrame S p) ℝ :=
  Matrix.of fun x y => ∑ a, R.part x.1.1 y.1.1 a *
    factor P C (π a) (d a) x.1.2 y.1.2 x.2 y.2


omit [DecidableEq S] in
theorem transfer_mul (R : Record S A) (M : Record S A')
    (π : A → Wiring p) (σ : A' → Wiring p)
    (d : A → Vector p) (e : A' → Vector p) (C : Finset (Fin p))
    (u v : Occ S p) (τ υ : Wiring p) (i j : Three) :
    (transfer P R π d C * transfer P M σ e C) ((u,τ),i) ((v,υ),j) =
      ∑ a, ∑ b, (∑ r, R.part u r a * M.part r v b) *
        (if σ b * π a * τ = υ then P.read (tagged C τ (d a) + tagged C (π a * τ) (e b)) i j
          else 0) := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [transfer,of_apply,sum_mul_sum]
  have hh (r : Occ S p) :
      (∑ ρ, ∑ k, ∑ a, ∑ b,
        R.part u r a * factor P C (π a) (d a) τ ρ i k *
        (M.part r v b * factor P C (σ b) (e b) ρ υ k j)) =
      ∑ a, ∑ b, R.part u r a * M.part r v b *
        (if σ b * π a * τ = υ then P.read (tagged C τ (d a) + tagged C (π a * τ) (e b)) i j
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
    transfer P (R.block n) (fun w => cascade (π ∘ w)) (paths π d) C =
      transfer P R π d C ^ (n+1) := by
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
      factor P C (cascade (π ∘ Fin.cons a w)) (paths π d (Fin.cons a w)) τ υ i j = _
    rw [factor,tagged_cons,cons_comp,cascade_cons]
    exact congrArg (· * _) (Record.join_sum hr u v a w).symm


def addJet (δ : S → S → ℝ) (C : Finset (Fin p)) (K : LabelKernel S p) :
    Matrix (Store S p) (Store S p) ℝ :=
  Matrix.of fun x y => K x.1 y.1 * P.read (raw p δ C x.1 y.1) x.2 y.2


theorem packet_jet (hp : p ≤ K) (δ : S → S → ℝ) (C : Finset (Fin p))
    (B : Matrix S S ℝ) (h t : ℝ) :
    transfer P (packet hp B h t) Prod.snd (packetValue hp δ) C =
      framed (addJet P δ C (slice p h B t)) := by
  ext ⟨⟨u,τ⟩,i⟩ ⟨⟨v,υ⟩,j⟩
  rw [transfer,of_apply,Fintype.sum_prod_type,sum_comm]
  simp only [packet_part,ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true,packetValue,
    legValue_seat]
  rw [sum_eq_single_of_mem (υ * τ⁻¹) (mem_univ _)]
  · have hs := slice_anonymous p h t B (place u) (place v ∘ (υ * τ⁻¹ : Wiring p)) τ
    have he : (place v ∘ (υ * τ⁻¹ : Wiring p)) ∘ τ = place v ∘ υ := by
      ext a; simp
    rw [he] at hs
    rw [wire,← hs,framed,of_apply,addJet,of_apply,factor,mul_assoc,inv_mul_cancel,mul_one,
      ite_eq_left rfl]
    simp [tagged,raw]
    ring
  intro σ _ hn
  have he : σ * τ ≠ υ := fun h => hn (eq_mul_inv_iff_mul_eq.mpr h)
  rw [factor,ite_eq_right he,mul_zero]


theorem show_jet (hp : p ≤ K) (δ : S → S → ℝ) (C : Finset (Fin p))
    (B : Matrix S S ℝ) (h t : ℝ) (n m : ℕ) :
    transfer P (showRecord hp n m B h t) (fun w => Mott.turn (windTogether.symm w).2)
      (fun w => routeD hp δ (windTogether.symm w).1 (windTogether.symm w).2) C =
      framed (((addJet P δ C (slice p h B t)) ^ (n+1)) ^ (m+1)) := by
  have he : (fun w : Rewound S K p n m =>
        routeD hp δ (windTogether.symm w).1 (windTogether.symm w).2) =
      paths (fun w => cascade (Prod.snd ∘ w)) (paths Prod.snd (packetValue hp δ)) := by
    funext w
    obtain ⟨⟨z,π⟩,rfl⟩ := windTogether.surjective w
    rw [symm_apply_apply,paths_route]
  rw [he,framed_pow,framed_pow,← packet_jet P hp,
    ← transfer_block P (packet_preserves hp B h t),
    ← transfer_block P ((packet_preserves hp B h t).block n)]
  rfl

end Recorder
end Mott.Wind
