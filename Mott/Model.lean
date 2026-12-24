module

public import Mott.Geodesic
public import Mott.Gain

/-! # Checks on the physical domain, cycle convention and twisted trace -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix NormedSpace

namespace Mott

variable {N L : ℕ} {r β : ℝ}

/-- All the particles can occupy any chosen site. -/
theorem pile (N : ℕ) (a : Site L) : ∃ u : Occ (Site L) N, number u a = N := by
  refine ⟨⟨fun x => if a = x then N else 0, by simp⟩, ?_⟩
  simp [number]

/-- Every permutation has positive probability, already from paths staying at one site. -/
theorem prob_pos (hL : 3 ≤ L) (hr : 0 ≤ r) (hb : 0 ≤ β) (σ : Wiring (L^3)) :
    0 < prob L r β σ := by
  let x : Named L := fun _ _ => ⟨0,by omega⟩
  apply div_pos _ (mul_pos (by positivity) (Z_pos _ hr hb))
  exact sum_pos' (fun _ _ => labelled_nonneg hr hb _ _)
    ⟨x,mem_univ x,show 0 < labelledThermal L r β x x from labelled_diag_pos hr hb x⟩

/-- Exactly one directed edge for each ordered nearest-neighbor pair. -/
theorem nearest_iff (hL : 3 ≤ L) (x y : Site L) :
    separation x y = 1 ↔ ∃! e : Edge L, src e = x ∧ dst e = y := by
  let : NeZero L := ⟨by omega⟩
  constructor
  · intro h
    have hn : x ≠ y := fun he => by rw [he,sep_self] at h; contradiction
    obtain ⟨e,he,hs,_⟩ := step_toward hn
    have ht : dst e = y := sep_zero_iff.mp (by omega)
    exact ⟨e,⟨he,ht⟩,fun f hf => edge_unique hL (hf.1.trans he.symm) (hf.2.trans ht.symm)⟩
  rintro ⟨e,⟨rfl,rfl⟩,_⟩
  have hn : separation (src e) (dst e) ≠ 0 := mt sep_zero_iff.mp (edge_ne (by omega) e)
  have he := (cubic_sep (src e) (cubicGraph_edge e)).2
  rw [sep_self] at he
  omega

/-- Sum over the distinct, nonempty orbits. Fixed points contribute zero. -/
theorem pair_by_cycles (σ : Wiring N) :
    pair σ = (∑ C ∈ univ.image (orbit σ), (C.card : ℝ) * (C.card - (1:ℝ))) /
      (N * ((N:ℝ) - 1)) := by
  have hm : ∀ i ∈ univ, orbit σ i ∈ univ.image (orbit σ) :=
    fun i hi => mem_image_of_mem _ hi
  unfold pair
  rw [← sum_fiberwise_of_maps_to hm]
  congr 1
  refine sum_congr rfl fun C hc => ?_
  have he : univ.filter (fun i => orbit σ i = C) = C := by
    ext i
    simp only [mem_filter,mem_univ,true_and]
    constructor
    · rintro rfl
      exact orbit_self σ i
    · intro hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hc
      exact orbit_const hi
  calc
    _ = ∑ _i ∈ univ.filter (fun i => orbit σ i = C), ((C.card:ℝ) - 1) := by
      refine sum_congr rfl fun i hi => ?_
      rw [← (mem_filter.mp hi).2]
      exact eq_sub_of_add_eq (by exact_mod_cast card_erase_add_one (orbit_self σ i))
    _ = _ := by rw [he,sum_const,nsmul_eq_mul]

/-- Strict positivity for every real twist, by factoring the thermal matrix
at half the time. In particular, the real logarithm always has positive input. -/
theorem twistedZ_pos (L : ℕ) (r β : ℝ) (i : Axis) (φ : ℝ) :
    0 < (twistedZ L r β i φ).re := by
  let : Nonempty (States L) := ⟨unitState L⟩
  let A := (-β / 2) • twistedH L r i φ
  have hh : A.IsHermitian := by
    unfold A
    rw [IsHermitian,conjTranspose_smul,star_trivial,
      (twisted_hermitian L r i φ).eq]
  have ha : -β • twistedH L r i φ = A + A := by
    unfold A
    rw [← add_smul,add_halves]
  have hn : ∃ x y, exp A x y ≠ 0 := by
    by_contra! h
    exact (Matrix.isUnit_exp A).ne_zero (Matrix.ext fun x y => h x y)
  obtain ⟨x,y,he⟩ := hn
  have hm : exp (A+A) = exp A * (exp A)ᴴ := by
    rw [hh.exp.eq,Matrix.exp_add_of_commute _ _ (Commute.refl _)]
  rw [twistedZ,ha,hm]
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply,conjTranspose_apply,Complex.star_def,
    Complex.mul_conj,Complex.re_sum,Complex.ofReal_re]
  exact sum_pos' (fun _ _ => sum_nonneg fun _ _ => Complex.normSq_nonneg _)
    ⟨x,mem_univ _,sum_pos' (fun _ _ => Complex.normSq_nonneg _)
      ⟨y,mem_univ _,Complex.normSq_pos.mpr he⟩⟩

end Mott
