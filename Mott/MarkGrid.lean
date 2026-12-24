module

public import Mott.ArrayLaw
public import Mott.Proposal

/-! # A time grid of possible mutually distinct marked objects -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {ι E U Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype E] [Fintype U]

open Catalogue

def offer (a : ℝ) : Option E → ℝ
  | none => 1
  | some _ => a

def load (E : Type) [Fintype E] (a : ℝ) : ℝ := Fintype.card E * a

theorem load_nonneg (E : Type) [Fintype E] {a : ℝ} (ha : 0 ≤ a) : 0 ≤ load E a :=
  mul_nonneg (Nat.cast_nonneg _) ha

def lottery (E : Type) [Fintype E] {a : ℝ} (ha : 0 ≤ a) : PM (Option E) where
  p e := offer a e / (1 + load E a)
  nonneg e := div_nonneg (by cases e <;> simp [offer,ha]) (add_nonneg one_pos.le (load_nonneg E ha))
  mass := by
    have hh := add_pos_of_pos_of_nonneg one_pos (load_nonneg E ha)
    rw [← sum_div,Fintype.sum_option]
    simpa [offer,nsmul_eq_mul,load] using div_self hh.ne'

theorem lottery_scale {a : ℝ} (ha : 0 ≤ a) (g : (ι → Option E) → ℝ) :
    (1+load E a)^Fintype.card ι * ((lottery E ha).rows ι).law.eval g =
    ∑ x, weightOf (fun _ => offer a) x * g x := by
  have hh : (1+load E a)^Fintype.card ι ≠ 0 :=
    pow_ne_zero _ (add_pos_of_pos_of_nonneg one_pos (load_nonneg E ha)).ne'
  simp only [PM.law,PM.rows,lottery,Weighted.eval,weightOf,prod_div_distrib,prod_const,
    card_univ,mul_sum]
  exact sum_congr rfl fun x _ => by rw [← mul_assoc,mul_div_cancel₀ _ hh]

/-- No identification of two different details, even when their visible edge agrees. -/
structure MarkGrid (ι E U Ω : Type) where
  build : ι → E → U → Ω
  inj : ∀ {i j e f u v}, build i e u = build j f v → i = j ∧ e = f ∧ u = v

namespace MarkGrid
variable [DecidableEq Ω] (G : MarkGrid ι E U Ω) {w : Ω → ℝ} {a : ℝ}

def pool : Finset Ω :=
  univ.image fun z : ι × E × U => G.build z.1 z.2.1 z.2.2

def one (i : ι) : Option (E × U) → Finset Ω
  | none => ∅
  | some x => {G.build i x.1 x.2}

def draw (x : ι → Option (E × U)) := univ.biUnion fun i => G.one i (x i)

def forget (x : ι → Option (E × U)) : ι → Option E := fun i => (x i).map Prod.fst

def hit (w : Ω → ℝ) (i : ι) : Option (E × U) → ℝ
  | none => 1
  | some x => w (G.build i x.1 x.2)

omit [Fintype E] [Fintype U] [DecidableEq ι] in
theorem mem_draw {x : ι → Option (E × U)} {p : Ω} :
    p ∈ G.draw x ↔ ∃ i e u, x i = some (e,u) ∧ G.build i e u = p := by
  rw [draw,mem_biUnion]
  constructor
  · rintro ⟨i,_,hi⟩
    cases he : x i with
    | none => simp [he,one] at hi
    | some y =>
      obtain ⟨e,u⟩ := y
      simp only [he,one,mem_singleton] at hi
      exact ⟨i,e,u,he,hi.symm⟩
  rintro ⟨i,e,u,he,rfl⟩
  exact ⟨i,mem_univ _,by simp [he,one]⟩

omit [Fintype E] [Fintype U] [DecidableEq ι] in
theorem installed {x : ι → Option (E × U)} {i : ι} {e : E} {u : U} :
    G.build i e u ∈ G.draw x ↔ x i = some (e,u) := by
  rw [mem_draw]
  constructor
  · rintro ⟨j,f,v,he,hh⟩
    obtain ⟨rfl,rfl,rfl⟩ := G.inj hh
    exact he
  exact fun h => ⟨i,e,u,h,rfl⟩

omit [Fintype E] [Fintype U] [DecidableEq ι] in
theorem draw_inj : Function.Injective G.draw := by
  intro x y he
  funext i
  cases hx : x i with
  | some p =>
    exact ((G.installed (x := y)).mp (by rw [← he,G.installed]; exact hx)).symm
  | none =>
    cases hy : y i with
    | none => rfl
    | some p =>
      have hh := (G.installed (x := x) (i := i) (e := p.1) (u := p.2)).mp
        (by rw [he,G.installed]; exact hy)
      simp [hx] at hh

omit [DecidableEq ι] in
theorem draw_subset (x : ι → Option (E × U)) : G.draw x ⊆ G.pool := by
  intro p hp
  obtain ⟨i,e,u,_,rfl⟩ := G.mem_draw.mp hp
  exact mem_image.mpr ⟨(i,e,u),mem_univ _,rfl⟩

omit [Fintype E] [Fintype U] [DecidableEq ι] in
theorem draw_prod (w : Ω → ℝ) (x : ι → Option (E × U)) :
    ∏ p ∈ G.draw x, w p = weightOf (G.hit w) x := by
  have hd (i : ι) (_ : i ∈ univ) (j : ι) (_ : j ∈ univ) (hn : i ≠ j) :
      Disjoint (G.one i (x i)) (G.one j (x j)) := by
    cases x i <;> cases x j <;> simp [one]
    exact fun h => hn (G.inj h).1
  rw [draw,prod_biUnion hd]
  exact prod_congr rfl fun i _ => by cases x i <;> simp [one,hit]

def Level (w : Ω → ℝ) (a : ℝ) := ∀ i e, ∑ u, w (G.build i e u) = a

omit [DecidableEq ι] in
theorem pool_sum (h : G.Level w a) :
    ∑ p ∈ G.pool, w p = Fintype.card ι * load E a := by
  have he : Function.Injective (fun z : ι × E × U => G.build z.1 z.2.1 z.2.2) := by
    rintro ⟨i,e,u⟩ ⟨j,f,v⟩ hh
    obtain ⟨rfl,rfl,rfl⟩ := G.inj hh
    rfl
  rw [pool,sum_image he.injOn]
  unfold Level at h
  simp only [Fintype.sum_prod_type,h,sum_const,nsmul_eq_mul,card_univ,load]

omit [DecidableEq Ω] [Fintype ι] [DecidableEq ι] in
theorem hit_observe (h : G.Level w a) (i : ι) (e : Option E) :
    ∑ v, G.hit w i v * flag (v.map Prod.fst = e) = offer a e := by
  rw [Fintype.sum_option,Fintype.sum_prod_type]
  cases e with
  | none => simp [hit,flag,offer]
  | some e =>
    have he (f : E) : ∑ u, G.hit w i (some (f,u)) * flag ((some (f,u)).map Prod.fst = some e)
        = if f = e then a else 0 := by
      by_cases hf : f = e <;> simp [hit,flag,hf,h i]
    simp only [he,sum_ite_eq',mem_univ,ite_true]
    simp [hit,flag,offer]

end MarkGrid
end Mott
