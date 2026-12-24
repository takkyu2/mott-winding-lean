module

public import Winding.Packets
public import Winding.Lift

/-! # One-step crossings on tori of side at least three -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix NormedSpace Filter
open scoped Topology Matrix.Norms.Operator
namespace Mott.Wind
set_option synthInstance.maxSize 512

variable {L K n m : ℕ} {r B t : ℝ}

def seam (i : Axis) (x y : Site L) : ℝ :=
  if (y i).val + 1 < (x i).val then 1 else if (x i).val + 1 < (y i).val then -1 else 0

@[simp] theorem seam_diag (i : Axis) (x : Site L) : seam i x x = 0 := by simp [seam]

theorem seam_edge (hL : 3 ≤ L) (i : Axis) (e : Edge L) :
    seam i (src e) (dst e) = (across e i : ℝ) := by
  obtain ⟨x,a,b⟩ := e
  by_cases h : a = i
  · subst a
    have hh := rotate_lift (x i)
    cases b <;> simp only [src,dst,ahead,across,seam,step,Function.update_self,
      Bool.false_eq_true,↓reduceIte] <;> split_ifs at * <;> first | norm_num; done | omega
  cases b <;> simp [src,dst,ahead,across,seam,step,h,Ne.symm h]

theorem seam_event (hL : 3 ≤ L) (i : Axis) (x : Named L)
    (e : Event L) (he : rate r B x e ≠ 0) (j : Particle L) :
    seam i (x j) (advance x e j) = (part (fun e => crossing e i) j e : ℝ) := by
  cases e with
  | none => simp [advance,part]
  | some z =>
    have hx : x z.2 = src z.1 := by
      by_contra hn; exact he (by simp [rate,hn])
    by_cases h : j = z.2
    · subst j; simp [advance,part,crossing,hx,seam_edge hL]
    simp [advance,part,h]

def atomD (C : Finset (Particle L)) (i : Axis) (e : Event L) :=
  ∑ j ∈ C, (part (fun e => crossing e i) j e : ℝ)

theorem raw_event (hL : 3 ≤ L) (C : Finset (Particle L)) (i : Axis)
    (x : Named L) (e : Event L) (he : rate r B x e ≠ 0) :
    raw (L^3) (seam i) C x (advance x e) = atomD C i e :=
  sum_congr rfl fun j _ => seam_event hL i x e he j

theorem turn_cons (C : Finset (Particle L)) (i : Axis)
    (e : Event L) (w : Word L n) :
    (turn (Fin.cons e w) i C : ℝ) = atomD C i e + turn w i C := by
  simp only [turn,seamHops,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,sum_add_distrib,
    Int.cast_add,Int.cast_sum,atomD]

end Mott.Wind
