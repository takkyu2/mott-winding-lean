module

public import Mott.Core
public import Mott.Coefficient

/-! # Removing all disconnected background from a canonical insertion -/

@[expose] public section
noncomputable section
open Classical Matrix Finset
namespace Mott

variable {S : Type} [Fintype S] [DecidableEq S] {K n m : ℕ}
  {B : Matrix S S ℝ} {h t w : ℝ} {z : Film S K n m} {G : Vicinity S}


theorem sum_inject {α β : Type} [Fintype α] [Fintype β] {f : α → ℝ} {g : β → ℝ}
    (i : α → β) (j : β → α) (hj : ∀ x, f x ≠ 0 → j (i x) = x)
    (hg : ∀ y, 0 ≤ g y) (he : ∀ x, f x ≠ 0 → f x ≤ g (i x)) :
    ∑ x, f x ≤ ∑ y, g y := by
  let U := univ.filter (fun x => f x ≠ 0)
  have hi : Set.InjOn i U := by
    intro x hx y hy eq
    exact (hj _ (mem_filter.mp hx).2).symm.trans
      ((congrArg j eq).trans (hj _ (mem_filter.mp hy).2))
  calc
    _ = ∑ x ∈ U, f x := (sum_filter_of_ne (fun _ _ h => h)).symm
    _ ≤ ∑ x ∈ U, g (i x) := sum_le_sum fun x hx => he x (mem_filter.mp hx).2
    _ = ∑ y ∈ U.image i, g y := (sum_image hi).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => hg y

variable [NeZero K] {a b : S}

def extractOpen (G : Vicinity S) (a b : S) (z : Film S K n m) :=
  let A := (G.cylinder m).reach (support z) (rim m a b)
  (restrictTo A z, restrictTo Aᶜ z)

theorem extractOpen_inv (rz : Routed G z) (a b : S) :
    joinFilm (extractOpen G a b z).1 (extractOpen G a b z).2 = z := by
  unfold extractOpen
  dsimp only
  rw [joinFilm,split_support rz ((G.cylinder m).reach_sealed _ _)
    ((G.cylinder m).reach_subset _ _),reconstruct]

def attached (G : Vicinity S) (B : Matrix S S ℝ) (h t : ℝ) (a b : S) (z : Film S K n m) :=
  if (G.cylinder m).Rooted (support z) (rim m a b)
    then filmWeight B h t (openJoin a b) z else 0

omit [NeZero K] in
theorem open_nonneg_film (hb : ∀ x y, 0 ≤ B x y) (ht : 0 ≤ t) (h : ℝ)
    (a b : S) (z : Film S K n m) : 0 ≤ filmWeight B h t (openJoin a b) z :=
  filmWeight_nonneg hb ht (fun _ _ => (openJoin_mild a b _ _).1) z

theorem attached_nonneg (G : Vicinity S) (hb : ∀ x y, 0 ≤ B x y) (ht : 0 ≤ t) (h : ℝ)
    (a b : S) (z : Film S K n m) : 0 ≤ attached G B h t a b z := by
  unfold attached
  split
  · exact open_nonneg_film hb ht h a b z
  exact le_rfl

theorem open_pair (hs : Supported G B) (hd : ∀ x, B x x = 0)
    (hz : filmWeight B h t (openJoin a b) z ≠ 0) (hq : excess z = 0) :
    let p := extractOpen G a b z
    filmWeight B h t (openJoin a b) z =
      attached G B h t a b p.1 * (closedW B h t p.2 * flag (excess p.2 = -excess p.1)) := by
  let A := (G.cylinder m).reach (support z) (rim m a b)
  have he : (G.cylinder m).Sealed (support z) A := (G.cylinder m).reach_sealed _ _
  have hh : Holds A z a b := fun _ hu hr => (G.cylinder m).reach_seed hu hr
  have hr : (G.cylinder m).Rooted (support (restrictTo A z)) (rim m a b) := by
    rw [split_support (film_routed hs hz) he ((G.cylinder m).reach_subset _ _)]
    exact (G.cylinder m).reach_rooted _ _
  have hc : excess (restrictTo Aᶜ z) = -excess (restrictTo A z) := by
    have := excess_split A z; omega
  dsimp only [extractOpen]
  rw [attached,ite_eq_left hr,flag_one hc,mul_one,open_factor hs hd he hh hz]

set_option synthInstance.maxSize 512 in
theorem open_sum (hs : Supported G B) (hd : ∀ x, B x x = 0)
    (hb : ∀ x y, 0 ≤ B x y) (ht : 0 ≤ t) (a b : S) :
    (∑ z : Film S K n m, if excess z = 0 then filmWeight B h t (openJoin a b) z else 0) ≤
      ∑ z : Film S K n m, attached G B h t a b z * sector K n m B h t (-excess z) := by
  let f (z : Film S K n m) := if excess z = 0 then filmWeight B h t (openJoin a b) z else 0
  let g (p : Film S K n m × Film S K n m) :=
    attached G B h t a b p.1 * (closedW B h t p.2 * flag (excess p.2 = -excess p.1))
  have hn (z : Film S K n m) (hz : f z ≠ 0) :
      excess z = 0 ∧ filmWeight B h t (openJoin a b) z ≠ 0 := by
    unfold f at hz
    split at hz
    · exact ⟨by assumption,hz⟩
    contradiction
  calc
    _ ≤ ∑ p, g p := by
      refine sum_inject (f := f) (extractOpen G a b) (fun p => joinFilm p.1 p.2)
        (fun z hz => extractOpen_inv (film_routed hs (hn z hz).2) _ _)
        (fun p => mul_nonneg (attached_nonneg _ hb ht _ _ _ _)
          (mul_nonneg (closedW_nonneg hb ht _) (flag_nonneg _))) ?_
      intro z hz
      obtain ⟨hq,he⟩ := hn z hz
      dsimp only [f]
      rw [ite_eq_left hq]
      exact le_of_eq (open_pair hs hd he hq)
    _ = _ := by simp only [Fintype.sum_prod_type,g,sector,mul_sum]

theorem open_sector_bound (hs : Supported G B) (hd : ∀ x, B x x = 0)
    (hb : ∀ x y, 0 ≤ B x y) (hw : 0 ≤ w) (a b : S) {C : ℝ}
    (hc : ∀ q, sector K n m B h (w / ((n+1:ℕ):ℝ)) q ≤
      C * sector K n m B h (w / ((n+1:ℕ):ℝ)) 0) :
    boardSum K n m (Fintype.card S) B h w (openJoin a b) ≤
      (∑ z : Film S K n m, attached G B h (w / ((n+1:ℕ):ℝ)) a b z) *
        (C * boardSum K n m (Fintype.card S) B h w glue) := by
  have ht : 0 ≤ w / ((n+1:ℕ):ℝ) := by positivity
  rw [← sector_board,boardSum,sum_mul]
  simp only [board_eq,← excess_zero]
  exact (open_sum hs hd hb ht a b).trans
    (sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hc _) (attached_nonneg _ hb ht _ _ _ z))

end Mott
