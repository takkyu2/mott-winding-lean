module

public import Mott.Winding
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # A common U(1) twist for all labels -/

@[expose] public section
noncomputable section
open Classical Matrix NormedSpace Finset
open scoped ComplexConjugate

namespace Mott

variable {L : ℕ}

def phase (a : ℝ) (d : ℤ) : ℂ := Complex.exp ((↑(a * d : ℝ) : ℂ) * Complex.I)

/-- The total twist is φ. The phase per forward hop along i is φ / L. -/
def twistedH (L : ℕ) (r : ℝ) (i : Axis) (φ : ℝ) : Matrix (States L) (States L) ℂ :=
  diagonal (fun u => (potential u : ℂ)) -
    (r : ℂ) • ∑ e : Edge L, phase (φ / L) (step e i) •
      (boson (L ^ 3) (src e) (dst e)).map Complex.ofRealHom

def twistedNamed (L : ℕ) (r : ℝ) (i : Axis) (φ : ℝ) : Matrix (Named L) (Named L) ℂ :=
  diagonal (fun x => (potential (occupation x) : ℂ)) -
    (r : ℂ) • ∑ e : Edge L, phase (φ / L) (step e i) •
      (move (L ^ 3) (src e) (dst e)).map Complex.ofRealHom

def twistedZ (L : ℕ) (r β : ℝ) (i : Axis) (φ : ℝ) : ℂ :=
  trace (exp (-β • twistedH L r i φ))

def twistGen (L : ℕ) (r β : ℝ) (i : Axis) (φ : ℝ) : Matrix (Named L) (Named L) ℂ :=
  -β • twistedNamed L r i φ + offset L β • (1 : Matrix (Named L) (Named L) ℂ)

@[simp] theorem phase_zero (a : ℝ) : phase a 0 = 1 := by simp [phase]

theorem phase_add (a : ℝ) (d d' : ℤ) : phase a (d + d') = phase a d * phase a d' := by
  unfold phase
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

theorem phase_re (a : ℝ) (d : ℤ) : (phase a d).re = Real.cos (a * d) := by
  simp [phase, Complex.exp_re]

theorem phase_conj (a : ℝ) (d : ℤ) : conj (phase a d) = phase a (-d) := by
  simp [phase, ← Complex.exp_conj]

theorem twist_intertwines (L : ℕ) (r : ℝ) (i : Axis) (φ : ℝ) :
    twistedNamed L r i φ * (inclusion (Site L) (L ^ 3)).map Complex.ofRealHom =
    (inclusion (Site L) (L ^ 3)).map Complex.ofRealHom * twistedH L r i φ := by
  let B := (inclusion (Site L) (L ^ 3)).map Complex.ofRealHom
  have hd : diagonal (fun x : Named L => (potential (occupation x) : ℂ)) * B =
      B * diagonal (fun u => (potential u : ℂ)) := by
    ext x u
    rw [diagonal_mul, mul_diagonal]
    simp only [B, Matrix.map_apply, inclusion, of_apply]
    split
    · subst u; exact mul_comm _ _
    · simp
  have hm (e : Edge L) :
      (move (L ^ 3) (src e) (dst e)).map Complex.ofRealHom * B =
        B * (boson (L ^ 3) (src e) (dst e)).map Complex.ofRealHom := by
    simp only [B, ← Matrix.map_mul, move_intertwines]
  unfold twistedNamed twistedH
  rw [Matrix.sub_mul, Matrix.mul_sub, hd, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.sum_mul, Matrix.mul_sum]
  simp only [Matrix.smul_mul, Matrix.mul_smul, hm, B]

theorem complex_trace {S : Type} [Fintype S] [DecidableEq S] {N : ℕ}
    {K : Matrix (Config S N) (Config S N) ℂ} {A : Matrix (Occ S N) (Occ S N) ℂ}
    (h : K * (inclusion S N).map Complex.ofRealHom =
      (inclusion S N).map Complex.ofRealHom * A) :
    (∑ σ : Wiring N, ∑ x, K x (x ∘ σ)) / (N.factorial : ℂ) = trace A := by
  let B := (inclusion S N).map Complex.ofRealHom
  have ho : Bᵀ * B = 1 := by
    change ((inclusion S N)ᵀ).map Complex.ofRealHom * (inclusion S N).map Complex.ofRealHom = _
    rw [← Matrix.map_mul, inclusion_orthonormal]
    simp
  have hp : B * Bᵀ = (symmetrizer S N).map Complex.ofRealHom := by
    change (inclusion S N).map Complex.ofRealHom * ((inclusion S N)ᵀ).map Complex.ofRealHom = _
    rw [← Matrix.map_mul, projection_is_average]
  have hu : (∑ σ : Wiring N, ∑ x, K x (x ∘ σ)) / (N.factorial : ℂ) =
      trace ((symmetrizer S N).map Complex.ofRealHom * Kᵀ) := by
    simp only [trace, diag_apply, Matrix.mul_apply, Matrix.map_apply, symmetrizer,
      of_apply, transpose_apply]
    rw [sum_comm, sum_div]
    refine sum_congr rfl fun x _ => ?_
    rw [← Fintype.sum_fiberwise (fun σ : Wiring N => x ∘ σ) (fun σ => K x (x ∘ σ)), sum_div]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_congr rfl (g := fun _ => K x y) (fun σ _ => congrArg (K x) σ.2),
      sum_const, card_univ, nsmul_eq_mul]
    simp only [Complex.ofRealHom_eq_coe, Complex.ofReal_div, Complex.ofReal_natCast, Seam]
    ring
  change K * B = B * A at h
  rw [hu, ← hp, ← trace_transpose, transpose_mul, transpose_transpose, transpose_mul,
    transpose_transpose, ← Matrix.mul_assoc, h, trace_mul_cycle, ho, Matrix.one_mul]

theorem twisted_named_trace (L : ℕ) (r β : ℝ) (i : Axis) (φ : ℝ) :
    (∑ σ : Wiring (L ^ 3), ∑ x, exp (-β • twistedNamed L r i φ) x (x ∘ σ)) /
      ((L ^ 3).factorial : ℂ) = twistedZ L r β i φ := by
  apply complex_trace
  apply exp_intertwine
  rw [Matrix.smul_mul, Matrix.mul_smul, twist_intertwines]

def reverseEdge (L : ℕ) : Equiv.Perm (Edge L) where
  toFun e := (e.1, e.2.1, !e.2.2)
  invFun e := (e.1, e.2.1, !e.2.2)
  left_inv := by intro e; simp
  right_inv := by intro e; simp

theorem reverse_edge (e : Edge L) (i : Axis) :
    src (reverseEdge L e) = dst e ∧ dst (reverseEdge L e) = src e ∧
    step (reverseEdge L e) i = -(step e i) := by
  rcases e with ⟨x, a, b⟩
  by_cases h : a = i <;> cases b <;> simp [reverseEdge, src, dst, step, h]

theorem boson_reverse (a b : Site L) (u v : States L) :
    boson (L ^ 3) a b u v = boson (L ^ 3) b a v u := by
  have e : Moves a b u v ↔ Moves b a v u := ⟨Moves.symm, Moves.symm⟩
  simp only [boson, of_apply, e, mul_comm]

theorem twisted_hermitian (L : ℕ) (r : ℝ) (i : Axis) (φ : ℝ) :
    (twistedH L r i φ).IsHermitian := by
  apply Matrix.ext
  intro u v
  simp only [conjTranspose_apply, twistedH, Matrix.sub_apply, diagonal_apply, star_sub,
    Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, star_mul', star_sum, map_apply,
    Complex.ofRealHom_eq_coe, Complex.star_def, Complex.conj_ofReal, phase_conj]
  congr 1
  · by_cases h : u = v
    · subst v; simp
    · simp [h, Ne.symm h]
  · congr 1
    refine Fintype.sum_equiv (reverseEdge L) _ _ ?_
    intro e
    obtain ⟨ha, hb, hc⟩ := reverse_edge e i
    rw [ha, hb, hc, boson_reverse]

theorem twistedZ_real (L : ℕ) (r β : ℝ) (i : Axis) (φ : ℝ) :
    ((twistedZ L r β i φ).re : ℂ) = twistedZ L r β i φ := by
  have h : (-β • twistedH L r i φ).IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, star_trivial, (twisted_hermitian L r i φ).eq]
  have hc : conj (twistedZ L r β i φ) = twistedZ L r β i φ := by
    rw [twistedZ, ← Complex.star_def, ← trace_conjTranspose, h.exp.eq]
  exact Complex.conj_eq_iff_re.mp hc

end Mott
