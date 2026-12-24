module

public import Mott.Watch

/-! # Changes of the particle at a fixed site are paid by meetings -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

variable {ρ : ℝ}

namespace Chime
variable {P : PM (Chime L)} {a b d j r : ℕ} {u v w : List (Ringing L)}
  {X : Fin k → Site L}

variable {I : Site L → Prop} {f : Site L → ℝ} {δ : ℝ} {x y z : Site L}
  {s t : List (Ringing L)}


def owner (w : List (Ringing L)) (x : Site L) := (ride w).symm x

@[simp] theorem ride_owner (w : List (Ringing L)) (x : Site L) :
    ride w (owner w x) = x := (ride w).apply_symm_apply _

@[simp] theorem owner_ride (w : List (Ringing L)) (x : Site L) :
    owner w (ride w x) = x := (ride w).symm_apply_apply _

theorem owner_append (u v : List (Ringing L)) (x : Site L) :
    owner (u++v) x = owner u (owner v x) := by rw [owner,ride_append]; rfl

theorem owner_next (u : List (Ringing L)) (a : Ringing L) (x : Site L) :
    owner (u++[a]) x = owner u (ringAct a x) := by
  apply (ride (u++[a])).injective
  rw [ride_owner,ride_append,Perm.mul_apply,ride_owner]
  exact (act_self _ _ _).symm

theorem ring_meets (a : Ringing L) (h : meets a.1 x) : meets a.1 (ringAct a x) := by
  obtain ⟨_|e,_|_⟩ := a <;> try contradiction
  · exact h
  rcases h with hx|hx <;> subst x <;> simp [meets,ringAct,act,exchange]

def Contact (w : List (Ringing L)) (x y : Site L) : Prop :=
  ∃ u a v, w = u ++ a::v ∧ meets a.1 (ride u x) ∧ meets a.1 (ride u y)

def Bound (w : List (Ringing L)) (I : Site L → Prop) (f : Site L → ℝ) (δ : ℝ) :=
  ∀ x y, I x → I y → Contact w x y → |f x - f y| ≤ δ

def Clear (I : Site L → Prop) (u v : List (Ringing L)) (x : Site L) :=
  ∀ l r, v = l ++ r → I (owner (u++l) x)

theorem Clear.initial (h : Clear I u v x) : I (owner u x) := by
  simpa using h [] v rfl

theorem Clear.stop (h : Clear I u v x) : I (owner (u++v) x) :=
  h v [] (List.append_nil _).symm

theorem Clear.tail (a : Ringing L) (h : Clear I u (a::v) x) : Clear I (u++[a]) v x := by
  intro l r he
  simpa only [List.append_assoc,List.singleton_append] using h (a::l) r (by rw [he]; rfl)

theorem Clear.left (h : Clear I u (v++w) x) : Clear I u v x :=
  fun l r he => h l (r++w) (by rw [he,List.append_assoc])

theorem change_owner (a : Ringing L) (h : Clear I u (a::v) x)
    (hb : Bound (u++a::v++w) I f δ) :
    |f (owner u x) - f (owner (u++[a]) x)| ≤ toll a.1 x * δ := by
  by_cases hm : meets a.1 x
  · rw [toll,ite_eq_left hm,Nat.cast_one,one_mul]
    refine hb _ _ h.initial (h.tail a).initial ⟨u,a,v++w,by simp,?_,?_⟩
    · rwa [ride_owner]
    rw [owner_next,ride_owner]; exact ring_meets a hm
  simp [owner_next,ringAct,stay hm,toll,hm]

theorem changes (h : Clear I u v x) (hb : Bound (u++v++w) I f δ) :
    ∃ j, Travels (v.map Prod.fst) x x j ∧
      |f (owner u x) - f (owner (u++v) x)| ≤ j * δ := by
  induction v generalizing u with
  | nil => exact ⟨0,.nil _,by simp⟩
  | cons a v ih =>
    obtain ⟨j,hj,hd⟩ := ih (h.tail a) (by simpa [List.append_assoc] using hb)
    refine ⟨_,Travels.step false hj,?_⟩
    have he := change_owner a h hb
    rw [Nat.cast_add,add_mul]
    simp only [List.append_assoc,List.singleton_append] at hd
    exact (abs_sub_le _ (f (owner (u++[a]) x)) _).trans (add_le_add he hd)

theorem slow_left (h : Slow (s.map Prod.fst) k) (hs : s = u++v) : Slow (u.map Prod.fst) k := by
  rw [hs,List.map_append] at h
  exact h.short ⟨[],v.map Prod.fst,rfl⟩

theorem visitors (hδ : 0 ≤ δ) (hv : Slow (v.map Prod.fst) n)
    (h : Clear I u v x) (hb : Bound (u++v++w) I f δ) :
    |f (owner u x) - f (owner (u++v) x)| ≤ n * δ := by
  obtain ⟨j,hj,he⟩ := changes h hb
  exact he.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hv _ _ _ hj)) hδ)

theorem seen_edge (hδ : 0 ≤ δ) (hv : Slow (v.map Prod.fst) n)
    (hb : Bound (u++v++w) I f δ) (e : Edge L) (he : some e ∈ v.map Prod.fst)
    (hx : Clear I u v (src e)) (hy : Clear I u v (dst e)) :
    |f (owner u (src e)) - f (owner u (dst e))| ≤ (2*n+1)*δ := by
  obtain ⟨a,ha,hmark⟩ := List.mem_map.mp he
  obtain ⟨l,r,rfl⟩ := List.append_of_mem ha
  have hs := slow_left (u := l) (v := a::r) hv rfl
  have hh : Bound (u++l++(a::r++w)) I f δ := by simpa [List.append_assoc] using hb
  have h₁ := visitors hδ hs hx.left hh
  have h₂ := visitors hδ hs hy.left hh
  have h₃ := hb _ _ hx.left.stop hy.left.stop
    (show Contact _ (owner (u++l) (src e)) (owner (u++l) (dst e)) from
      ⟨u++l,a,r++w,by simp,by rw [ride_owner,hmark]; exact Or.inl rfl,
        by rw [ride_owner,hmark]; exact Or.inr rfl⟩)
  rw [abs_le] at h₁ h₂ h₃ ⊢
  constructor <;> linarith

end Chime
end Mott
