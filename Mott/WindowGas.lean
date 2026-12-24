module

public import Mott.Clearance

/-! # Transfer of any finite-window schedule tests to the interacting film gas -/

@[expose] public section
noncomputable section
open Classical Finset
namespace Mott
set_option synthInstance.maxSize 512

variable {L K n m : ℕ} [NeZero K] {r w h : ℝ}
open Equiv
variable {d : ℕ} {e f : Edge L} {j l : Fin (m+1)}

variable {ι : Type} {I : Finset ι} {X Y : Finset (Site L)} {W : ι → Finset (Site L)}
  {R : ℕ} {s : ℝ}

open Catalogue

variable {J : Finset (Fin (m+1))}

omit [NeZero K] in
theorem launches_inj (hk : 2 ≤ K) (hL : 3 ≤ L) {E : Finset (Edge L)}
    (hJ : ∀ j ∈ J, room d j) :
    Set.InjOn (fun p : Fin (m+1) × Edge L × Detail n d => ringFilm hk p.2.1 p.1 p.2.2)
      ↑(J ×ˢ E ×ˢ (univ : Finset (Detail n d))) := by
  intro p hp q hq he
  obtain ⟨ha,hb,hc⟩ := ring_inj hk hL (hJ _ (mem_product.mp hp).1) (hJ _ (mem_product.mp hq).1) he
  exact Prod.ext hb (Prod.ext ha hc)

omit [NeZero K] in
theorem launches_sum (hk : 2 ≤ K) (hL : 3 ≤ L) (E : Finset (Edge L))
    (hJ : ∀ j ∈ J, room d j) (n : ℕ) (r w h : ℝ) :
    ∑ z ∈ launches hk n d J E, localRate r w h z =
      J.card * (E.card * bellRate n d r w) := by
  rw [launches,sum_image (launches_inj hk hL hJ),sum_product]
  simp only [sum_product]
  calc
    _ = ∑ _j ∈ J, ∑ _e ∈ E, bellRate n d r w :=
      sum_congr rfl fun j hj => sum_congr rfl fun e _ => ring_rate_sum hk hL e (hJ j hj) _ _ _ _
    _ = _ := by simp [nsmul_eq_mul]

omit [NeZero K] in
theorem disjoint_launches (hk : 2 ≤ K) (hL : 3 ≤ L)
    (hJ : ∀ j ∈ J, room d j) {E U : Finset (Edge L)} (he : Disjoint E U) :
    Disjoint (launches hk n d J E) (launches hk n d J U) := by
  refine disjoint_left.mpr fun z hz hu => ?_
  obtain ⟨j,hj,e,he',u,rfl⟩ := mem_launches.mp hz
  obtain ⟨l,hl,f,hf,v,h⟩ := mem_launches.mp hu
  exact disjoint_left.mp he ((ring_inj hk hL (hJ l hl) (hJ j hj) h).1.symm ▸ he') hf

theorem ring_ban (hk : 2 ≤ K) (hL : 3 ≤ L) (e : Edge L) (hj : room d j) (u : Detail n d) :
    ((particles L K n m).ban (ringFilm hk e j u)).card ≤ (d+1)*18 := by
  have hp := bell_valid hL e hj u
  have hc : (support (ringFilm hk e j u)).card ≤ (d+1)*2 := by
    rw [ringFilm,(Trip.film_fits hp hk).support_eq hp,Trip.area_size hp]
    have hn : (bell e j u).a.1 = j := rfl
    rw [hn]
    have hl := bell_within e hj u
    omega
  exact ((particles L K n m).graph.near_card cylinder_card _).trans
    ((Nat.mul_le_mul_right 9 hc).trans_eq (by ring))

namespace Thin
variable (H : Thin L r w h)
include H

theorem sparse : (particles L K n m).Sparse (localRate r w h) (intensity m r) := by
  refine ⟨H.nonneg,by unfold intensity; positivity,fun D x => ?_⟩
  exact (sum_le_sum fun z _ => H.cost_ge z).trans (H.dilute D x)

def lossFactor (m d : ℕ) (r : ℝ) := (((d+1)*18:ℕ):ℝ) * intensity m r

theorem windows (hk : 2 ≤ K) (hd : d ≤ m+1) (h₀ : 0 ∉ J)
    (hJ : ∀ j ∈ J, room d j) (hsep : spaced R I W) (hr : 1 ≤ R)
    (hs : 0 ≤ s) (hs' : 2*s ≤ R)
    (test : ι → Finset (Film (Site L) K n m) → Prop)
    (free : ∀ i ∈ I, Real.exp (2*s) *
      proposal (localRate r w h) (launches hk n d J (touches (W i))) (fun B => flag (test i B)) ≤
      freeZ (localRate r w h) (launches hk n d J (touches (W i))))
    (hcost : ∀ i ∈ I, lossFactor m d r *
      (J.card * ((touches (W i)).card * bellRate n d r w)) ≤ 1)
    (hstray : ∀ i ∈ I, Real.exp (2*s) *
      ((W i).card * omitted m n d (Jᶜ).card r w) ≤ 1) :
    (particles L K n m).Windows univ (localRate r w h) (intensity m r)
      (lossFactor m d r) s I (fun i => launches hk n d J (touches (W i)))
      (fun i => strays hk n d J (W i)) test := by
  refine ⟨hs,H.sparse,?_,?_,?_,?_,free,?_,?_⟩
  · exact fun i hi j hj he =>
      disjoint_launches hk H.large hJ ((hsep i hi j hj he).edges hr)
  · intro i _ z hz
    obtain ⟨j,hj,e,_,u,rfl⟩ := mem_launches.mp hz
    exact ring_object hk H.large e (hJ _ hj) u
  · intro i _ z hz
    obtain ⟨j,hj,e,_,u,rfl⟩ := mem_launches.mp hz
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (ring_ban hk H.large e (hJ _ hj) u))
      (by unfold intensity; positivity)
  · intro i hi
    rw [launches_sum hk H.large _ hJ]
    exact hcost i hi
  · intro p hp
    have ha := ((Catalogue.mem_objects _).mp hp).2
    exact hsep.budget (A := support p) ha (fun i => p ∈ strays hk n d J (W i))
      (fun i _ hi => (mem_filter.mp hi).2.1) (mul_nonneg (by norm_num) hs) hs'
  intro i hi
  exact (mul_le_mul_of_nonneg_left (H.strays_bound hk (W i) hd h₀)
    (Real.exp_pos _).le).trans (hstray i hi)

end Thin
end Mott
