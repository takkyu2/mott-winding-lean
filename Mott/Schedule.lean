module

public import Mott.DegreeWeight

/-! # A fixed type of marks recording all moving slots -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {S : Type} [Fintype S] [DecidableEq S] {K n m : ℕ} {z : Film S K n m}


abbrev Jump (S : Type) (n m : ℕ) := Stamp n m × S × ℕ × S

def codeLeg (e : LegOf z) : Jump S n m := (e.1,fromSite e,e.2.2.val,toSite e)

omit [Fintype S] [DecidableEq S] in
theorem codeLeg_inj : Function.Injective (codeLeg (z := z)) := by
  rintro ⟨a,x,i⟩ ⟨b,y,j⟩ he
  simp only [codeLeg,fromSite,Prod.mk.injEq] at he
  obtain ⟨rfl,rfl,h,_⟩ := he
  rw [Fin.ext h]

def schedule (z : Film S K n m) : Finset (Jump S n m) := (moving z).image codeLeg

@[simp] theorem schedule_card : (schedule z).card = (moving z).card :=
  card_image_of_injective _ codeLeg_inj

theorem mem_schedule {a : Stamp n m} {x y : S} {i : ℕ} :
    (a,x,i,y) ∈ schedule z ↔ y ≠ x ∧
      ∃ hi : i < input (atTime z a) x, (atTime z a x).2 ⟨i,hi⟩ = y := by
  constructor
  · intro h
    obtain ⟨⟨b,v,k⟩,hk,he⟩ := mem_image.mp h
    simp only [codeLeg,fromSite,Prod.mk.injEq] at he
    obtain ⟨rfl,rfl,rfl,rfl⟩ := he
    exact ⟨mem_moving.mp hk,k.isLt,rfl⟩
  · rintro ⟨hn,hi,rfl⟩
    exact mem_image.mpr ⟨⟨a,x,⟨i,hi⟩⟩,mem_moving.mpr hn,rfl⟩

theorem edge_schedule (x : S) (a : Stamp n m) (i : Fin (atTime z a x).1.val) {y : S}
    (hy : y ≠ x) : (a,x,i.val,y) ∈ schedule z ↔ (atTime z a x).2 i = y := by
  rw [mem_schedule]
  exact ⟨fun h => h.2.choose_spec,fun h => ⟨hy,i.isLt,h⟩⟩

theorem film_ext {u : Film S K n m} (he : schedule z = schedule u)
    (hh : ∀ a, input (atTime z a) = input (atTime u a)) : z = u := by
  funext j i x
  let a : Stamp n m := (j,i)
  have hc : (atTime z a x).1 = (atTime u a x).1 := Fin.ext (congrFun (hh a) x)
  have hd : ∀ k : Fin (atTime z a x).1.val, ∀ l : Fin (atTime u a x).1.val,
      k.val = l.val → (atTime z a x).2 k = (atTime u a x).2 l := by
    intro k l hk
    by_cases hs : (atTime z a x).2 k = x
    · rw [hs]
      by_contra hn
      have ht := (edge_schedule (z := u) x a l (Ne.symm hn)).mpr rfl
      rw [← he,← hk,edge_schedule x a k (Ne.symm hn),hs] at ht
      exact hn ht
    have ht := (edge_schedule (z := z) x a k hs).mpr rfl
    rw [he,hk,edge_schedule x a l hs] at ht
    exact ht.symm
  change atTime z a x = atTime u a x
  generalize atTime z a x = s, atTime u a x = t at hc hd ⊢
  obtain ⟨b,f⟩ := s
  obtain ⟨c,g⟩ := t
  change b = c at hc
  subst c
  exact congrArg (fun f => Sigma.mk b f) (funext fun k => hd k k rfl)

def prefixCount (z : Film S K n m) (a : Stamp n m) (p : Jump S n m → S) (x : S) :=
  ∑ e ∈ schedule z, if serial e.1 < serial a ∧ p e = x then (1:ℕ) else 0

def priorFrom (e : Jump S n m) := e.2.1
def priorTo (e : Jump S n m) := e.2.2.2

theorem prefix_balance (hz : Closed z) (a : Stamp n m) (x : S) :
    input (atTime z a) x + prefixCount z a priorFrom x =
      initial z x + prefixCount z a priorTo x := by
  simp only [prefixCount,schedule,sum_image codeLeg_inj.injOn]
  exact timeline hz a x

theorem closed_ext {u : Film S K n m} (hz : Closed z) (hu : Closed u)
    (he : schedule z = schedule u) (hi : initial z = initial u) : z = u := by
  refine film_ext he fun a => funext fun x => ?_
  have h := prefix_balance hz a x
  have hh := prefix_balance hu a x
  unfold prefixCount at h hh
  rw [he,hi] at h
  omega

theorem step_check (a : Stamp n m) (x : S) :
    arrive (atTime z a) x +
      (∑ e ∈ schedule z, if e.1 = a ∧ priorFrom e = x then (1:ℕ) else 0) =
    input (atTime z a) x +
      (∑ e ∈ schedule z, if e.1 = a ∧ priorTo e = x then (1:ℕ) else 0) := by
  simp only [schedule,sum_image codeLeg_inj.injOn,codeLeg,priorFrom,priorTo]
  have hh := balance x (atTime z a)
  rw [← moving_from,← moving_to] at hh
  exact hh

theorem closed_of_tick (h : ∀ a : Stamp n m,
    arrive (atTime z a) = input (atTime z (tick n m a))) : Closed z := by
  refine ⟨⟨fun j => ?_,fun j i => ?_⟩,?_⟩
  · simpa only [tick_edge,rotate_mid] using! h (j.castSucc,Fin.last n)
  · simpa only [tick_middle] using! h (j,i.castSucc)
  · simpa only [tick_edge,finRotate_last] using! h (Fin.last m,Fin.last n)

theorem scheduled_weight {B : Matrix S S ℝ} (hb : ∀ x, B x x = 0) (h t : ℝ)
    (hz : Closed z) :
    closedW B h t z = Real.exp (-t * inputEnergy h z) *
      ∏ e ∈ schedule z, t * B (priorFrom e) (priorTo e) := by
  rw [schedule,prod_image codeLeg_inj.injOn]
  exact weight_grade hb h t hz

end Mott
