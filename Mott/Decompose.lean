module

public import Mott.Merge

/-! # The exact gas on full routing data
No multiplicities are discarded. An object still records every source slot and destination. -/

@[expose] public section
noncomputable section
open Classical Matrix Finset

namespace Mott

variable {S : Type} [Fintype S] [DecidableEq S] {K n m : ℕ} [NeZero K]
  {B : Matrix S S ℝ} {h t : ℝ} {p q u z : Film S K n m} {G : Vicinity S}
  {A : Finset (Film S K n m)} {D : Finset (Cell S m)}

theorem pieces_blank (G : Vicinity S) :
    pieces G (blank (K := K) (n := n) (m := m)) = ∅ := by simp [pieces]

theorem eq_blank (hz : support z = ∅) : z = blank := by
  funext j i x
  exact vacant_row (by simp [hz]) i

theorem split_piece (hs : Supported G B) (hb : ∀ x, B x x = 0) (hz : closedW B h t z ≠ 0)
    {x} (hx : x ∈ support z) :
    ∃ p u : Film S K n m, closedW B h t p ≠ 0 ∧ closedW B h t u ≠ 0 ∧
      p ∈ (catalog G K n m).objects (support z) ∧
      support u ⊆ support z \ (catalog G K n m).ban p ∧
      support u ⊂ support z ∧ joinFilm p u = z := by
  let A := (G.cylinder m).component (support z) x
  let p := restrictTo A z
  let u := restrictTo Aᶜ z
  have ha : (G.cylinder m).Sealed (support z) A := (G.cylinder m).comp_sealed _ _
  have hsub : A ⊆ support z := (G.cylinder m).comp_subset _ _
  have hp : support p = A := split_support (film_routed hs hz) ha hsub
  have hu : support u = support z \ A := split_rest (film_routed hs hz) ha
  have hw : closedW B h t p * closedW B h t u ≠ 0 := (closedW_split ha hs hb hz).symm ▸ hz
  refine ⟨p,u,left_ne_zero_of_mul hw,right_ne_zero_of_mul hw,?_,?_,?_,?_⟩
  · rw [Catalogue.mem_objects]
    change support p ⊆ _ ∧ (G.cylinder m).Connected (support p)
    rw [hp]
    exact ⟨hsub,(G.cylinder m).comp_connected hx⟩
  · change support u ⊆ _ \ (G.cylinder m).near (support p)
    rw [hp,hu]; exact (G.cylinder m).comp_rest _ _
  · rw [hu]
    exact ⟨sdiff_subset,fun hi => (mem_sdiff.mp (hi hx)).2 ((G.cylinder m).comp_self hx)⟩
  · rw [joinFilm,hp]
    exact reconstruct A z

theorem decompose (hs : Supported G B) (hb : ∀ x, B x x = 0) (hz : closedW B h t z ≠ 0)
    (hd : support z ⊆ D) :
    pieces G z ∈ (catalog G K n m).bags D ∧
    (∏ p ∈ pieces G z, closedW B h t p) = closedW B h t z ∧
    (∑ p ∈ pieces G z, excess p) = excess z := by
  let F := catalog G K n m
  suffices haux : ∀ E : Finset (Cell S m), ∀ u : Film S K n m, closedW B h t u ≠ 0 →
      support u = E → pieces G u ∈ F.bags E ∧
      (∏ p ∈ pieces G u, closedW B h t p) = closedW B h t u ∧
      (∑ p ∈ pieces G u, excess p) = excess u by
    obtain ⟨ha,he⟩ := haux _ _ hz rfl
    exact ⟨F.bags_mono hd ha,he⟩
  intro E
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    intro v hv he
    subst E
    rcases (support v).eq_empty_or_nonempty with he|⟨x,hx⟩
    · rw [eq_blank he, pieces_blank, prod_empty, sum_empty, excess_blank, closedW_blank hb]
      exact ⟨F.empty_mem _,rfl,rfl⟩
    obtain ⟨a,b,ha,hb',hc,hd',hlt,hjoin⟩ := split_piece hs hb hv hx
    obtain ⟨hm,hw,hq⟩ := ih _ hlt b hb' rfl
    have hm' := F.bags_mono hd' hm
    have fresh := F.fresh hc hm'
    have hsep : Disjoint ((G.cylinder m).near (support a)) (support b) :=
      disjoint_left.mpr fun _ hh hi => (mem_sdiff.mp (hd' hi)).2 hh
    have hp : pieces G v = insert a (pieces G b) := hjoin ▸
      pieces_join hsep (film_routed hs ha) (film_routed hs hb') (F.mem_objects.mp hc).2
    rw [hp, prod_insert fresh, sum_insert fresh, hw,hq]
    exact ⟨F.bags_insert hc hm', (joinFilm_weight hs hb hsep ha hb').symm.trans
      (congrArg _ hjoin), (joinFilm_excess hsep).symm.trans (congrArg _ hjoin)⟩

theorem assemble (hs : Supported G B) (hb : ∀ x, B x x = 0)
    (ha : A ∈ (catalog G K n m).bags D) (hw : (∏ p ∈ A, closedW B h t p) ≠ 0) :
    ∃ z : Film S K n m, closedW B h t z ≠ 0 ∧ support z ⊆ D ∧ pieces G z = A := by
  let F := catalog G K n m
  induction A using Finset.induction_on generalizing D with
  | empty => exact ⟨blank,by rw [closedW_blank hb]; exact one_ne_zero,
      by simp, pieces_blank G⟩
  | @insert p A hp ih =>
    rw [prod_insert hp] at hw
    have hc := (F.mem_bags.mp ha).1 (mem_insert_self _ _)
    have hr := F.bags_erase ha (mem_insert_self _ _)
    rw [erase_insert hp] at hr
    obtain ⟨z,hz,hsub,he⟩ := ih hr (right_ne_zero_of_mul hw)
    have hd : Disjoint ((G.cylinder m).near (support p)) (support z) :=
      disjoint_left.mpr fun _ hh hi => (mem_sdiff.mp (hsub hi)).2 hh
    have hw' := left_ne_zero_of_mul hw
    have rp := film_routed hs hw'
    have rz := film_routed hs hz
    obtain ⟨hsp,hcp⟩ := F.mem_objects.mp hc
    exact ⟨joinFilm p z, by rw [joinFilm_weight hs hb hd hw' hz]; exact mul_ne_zero hw' hz,
      by rw [joinFilm_support hd rp rz]; exact union_subset hsp (hsub.trans sdiff_subset),
      by rw [pieces_join hd rp rz hcp,he]⟩

theorem film_gas (hs : Supported G B) (hb : ∀ x, B x x = 0)
    (D : Finset (Cell S m)) (f : Finset (Film S K n m) → ℤ → ℝ) :
    (∑ z : Film S K n m, if support z ⊆ D then
      closedW B h t z * f (pieces G z) (excess z) else 0) =
      (catalog G K n m).massOn (closedW B h t) D (fun A => f A (∑ p ∈ A, excess p)) := by
  unfold Catalogue.massOn
  rw [← sum_filter, ← sum_filter_of_ne (p := fun z => closedW B h t z ≠ 0)
      (fun _ _ h => left_ne_zero_of_mul h)]
  conv_rhs =>
    rw [← sum_filter_of_ne (p := fun A => (∏ z ∈ A, closedW B h t z) ≠ 0)
      (fun _ _ h => left_ne_zero_of_mul h)]
  refine sum_bij (fun z _ => pieces G z) ?_ ?_ ?_ ?_
  · intro z hz
    obtain ⟨hd,hw⟩ := mem_filter.mp hz
    obtain ⟨ha,he,_⟩ := decompose hs hb hw (mem_filter.mp hd).2
    exact mem_filter.mpr ⟨ha,he.symm ▸ hw⟩
  · intro z hz u hu he
    exact pieces_inj (film_routed hs (mem_filter.mp hz).2)
      (film_routed hs (mem_filter.mp hu).2) he
  · intro A ha
    obtain ⟨z,hw,hd,he⟩ := assemble hs hb (mem_filter.mp ha).1 (mem_filter.mp ha).2
    exact ⟨z,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hd⟩,hw⟩,he⟩
  · intro z hz
    obtain ⟨hd,hw⟩ := mem_filter.mp hz
    obtain ⟨_,he,hq⟩ := decompose hs hb hw (mem_filter.mp hd).2
    rw [he,hq]

end Mott
