module

public import Mott.Coarse

/-! # Stratified sampling, with a common offset for every cell of the sample -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {S U V ι α : Type} [Fintype S] [Fintype U] [Fintype V] [Fintype ι]
  {p : ℕ} [NeZero p] {n : Occ S p} {q : Tip S p} {ok : S → Prop}
  {e : Fin p ↪ α} {f : Perm α} {g : U → S} {T : Finset α}

namespace Tip

theorem cross_square (q : Tip S p) (k : ℕ) (A : Weighted S) :
    q.cross k A A = ∑ C, (A.eval (fun x => q.entry k x C))^2 := by
  simp only [sq,← A.eval_right,← A.eval_mul,← A.eval_sum,by_cycles,cross]

omit [Fintype V] in
theorem cross_mix (q : Tip S p) (k : ℕ) {A : Weighted S} {μ : Weighted V} (h : μ.total = 1)
    {B : V → Weighted S} (hm : ∀ f, A.eval f = μ.eval (fun v => (B v).eval f)) :
    q.cross k A A ≤ μ.eval (fun v => q.cross k (B v) (B v)) := by
  simp only [cross_square,hm,Weighted.eval_sum]
  exact sum_le_sum fun C _ => μ.square_mean h _

end Tip

namespace Samplers
variable [DecidableEq α]

def draw (n : Occ S p) (ok : S → Prop) (e : Fin p ↪ α) (g : U → S) :=
  (univ.filter fun a => ok (g a)).image fun a => e (resident n (g a))

theorem mem_draw {u : α} :
    u ∈ draw n ok e g ↔ ∃ a, ok (g a) ∧ e (resident n (g a)) = u := by
  simp [draw]

theorem draw_section (n : Occ S p) (ok : S → Prop) (e : Fin p ↪ α) (g : U → S) :
    draw n ok e g ⊆ univ.image e := by
  intro u hu
  obtain ⟨a,_,rfl⟩ := mem_draw.mp hu
  exact mem_image_of_mem _ (mem_univ _)

theorem draw_size (n : Occ S p) (ok : S → Prop) (e : Fin p ↪ α) (g : U → S) :
    (draw n ok e g).card ≤ Fintype.card U :=
  card_image_le.trans (card_le_univ _)

theorem joins (ho : ∀ x, ok x → number q.1 x = 1)
    (hg : Function.Injective g) (hs : SectionOf f q.2 e) :
    collisions f (draw q.1 ok e g) =
      ∑ a, ∑ b, flag (ok (g a) ∧ ok (g b) ∧
        q.2.SameCycle (resident q.1 (g a)) (resident q.1 (g b))) := by
  let W := univ.filter fun a => ok (g a)
  have hi : Set.InjOn (fun a => e (resident q.1 (g a))) W := by
    intro a ha b hb he
    have hx := congrArg (place q.1) (e.injective he)
    rw [place_resident (ho _ (mem_filter.mp ha).2),place_resident (ho _ (mem_filter.mp hb).2)] at hx
    exact hg hx
  unfold collisions overlap draw
  rw [sum_image hi,sum_filter]
  refine sum_congr rfl fun a _ => ?_
  by_cases ha : ok (g a)
  · rw [ite_eq_left ha,sum_image hi,sum_filter]
    refine sum_congr rfl fun b _ => ?_
    by_cases hb : ok (g b) <;> simp [flag,hs _ _,ha,hb]
  simp [ha,flag]

theorem paid (ho : ∀ x, ok x → number q.1 x = 1)
    (hg : Function.Injective g) (hs : SectionOf f q.2 e) (k : ℕ) :
    (∑ a, ∑ b, q.coupled k (g a) (g b)) ≤ collisions f (draw q.1 ok e g) +
      2 * Fintype.card U * ∑ a, flag (¬ok (g a)) := by
  rw [joins ho hg hs]
  have hu (a b : U) : q.coupled k (g a) (g b) ≤
      flag (ok (g a) ∧ ok (g b) ∧ q.2.SameCycle (resident q.1 (g a)) (resident q.1 (g b))) +
        (flag (¬ok (g a)) + flag (¬ok (g b))) := by
    by_cases ha : ok (g a)
    · by_cases hb : ok (g b)
      · exact (flag_mono (fun h => ⟨ha,hb,h.2.2.2⟩)).trans
          (le_add_of_nonneg_right (add_nonneg (flag_nonneg _) (flag_nonneg _)))
      rw [flag_one hb]
      exact (flag_unit _).2.trans ((le_add_of_nonneg_left (flag_nonneg _)).trans
        (le_add_of_nonneg_left (flag_nonneg _)))
    rw [flag_one ha]
    exact (flag_unit _).2.trans ((le_add_of_nonneg_right (flag_nonneg _)).trans
      (le_add_of_nonneg_left (flag_nonneg _)))
  refine (sum_le_sum fun a _ => sum_le_sum fun b _ => hu a b).trans_eq ?_
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum]
  ring

end Samplers
end Mott
