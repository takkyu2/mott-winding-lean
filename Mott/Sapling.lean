module

public import Mott.Spawn

/-! # Binary failure propagation and the intersection of two surviving trees -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott

variable {E U Ω : Type} {n m k L : ℕ}

namespace BoxGrid



variable {b c : ℕ} {i j : Axis} {x y z : Point} {u v : Site b}

variable {d : ℕ}

variable {r j' t : ℕ} {X Y : Point} {V U W : Finset Point}

variable {A A' : Point → Prop} {G G' : ℕ → Point → Prop} {o : Point}


noncomputable def ready (b : ℕ) (A : Point → Prop) : ℕ → Point → Prop
  | 0 => A
  | k+1 => fun X => ¬double b (fun y => ¬ready b A k y) X

@[simp] theorem ready_zero : ready b A 0 X ↔ A X := by rw [ready]

theorem unready : ¬ready b A (k+1) X ↔ double b (fun y => ¬ready b A k y) X := by
  rw [ready,not_not]

def meet (G G' : ℕ → Point → Prop) (k : ℕ) (x : Point) := G k x ∧ G' k x

theorem one_hole (h : ready b A (k+1) X) :
    (standing b (ready b A) k X)ᶜ.card ≤ 1 := by
  apply card_le_one.mpr
  intro u hu v hv
  rw [mem_compl,mem_standing] at hu hv
  rw [ready] at h
  exact by_contra fun hn => h ⟨u,v,hn,hu,hv⟩

theorem two_holes (b d : ℕ) (A A' : Point → Prop) :
    Layered b d (meet (ready b A) (ready b A')) := by
  intro k _ X h
  have hs : (standing b (meet (ready b A) (ready b A')) k X)ᶜ ⊆
      (standing b (ready b A) k X)ᶜ ∪ (standing b (ready b A') k X)ᶜ := by
    intro u hu
    simp only [mem_compl,mem_union,mem_standing,meet] at hu ⊢
    exact not_and_or.mp hu
  exact (card_le_card hs).trans (card_union_le _ _ |>.trans
    (Nat.add_le_add (one_hole h.1) (one_hole h.2)))

theorem Layered.double (h : Layered b d G) (hb : 3 ≤ b) (hk : k < d)
    (hx : G (k+1) x) : BoxGrid.double b (G k) x := by
  have hs := h k hk x hx
  have hn : 1 < (standing b G k x).card := by
    have hh := card_add_card_compl (standing b G k x)
    rw [site_card] at hh
    have ht := Nat.pow_le_pow_left hb 3
    omega
  obtain ⟨u,v,hu,hv,he⟩ := one_lt_card_iff.mp hn
  exact ⟨u,v,he,mem_standing.mp hu,mem_standing.mp hv⟩

theorem Layered.plant (h : Layered b d G) (hb : 3 ≤ b)
    (hk : k ≤ d) (hx : ∀ x ∈ U, G k x) (hu : Spread b n 1 U) :
    ∃ V, Spread b (n+k) 1 V ∧ V.card = U.card * 2^k ∧
      ∀ y ∈ V, parent (b^k) y ∈ U ∧ G 0 y := by
  induction k generalizing n U with
  | zero => exact ⟨U,by simpa,by simp,fun y hy => by simp [hy,hx y hy]⟩
  | succ k ih =>
    obtain ⟨g,hg,hg'⟩ := all_double fun x hx' => h.double hb hk (hx x hx')
    obtain ⟨V,hV,he,hm⟩ := ih (by omega) hg' (hu.branch g)
    refine ⟨V,by rwa [show n+(k+1) = n+1+k by omega],?_,?_⟩
    · rw [he,branch_card hg,pow_succ',Nat.mul_assoc]
    intro y hy
    rw [pow_succ,parent_mul]
    exact ⟨branch_parent (hm y hy).1,(hm y hy).2⟩

theorem Layered.binary (h : Layered b d G) (hb : 3 ≤ b)
    (hk : k ≤ d) (hx : G k X) :
    ∃ V, Spread b k 1 V ∧ V.card = 2^k ∧ V ⊆ tiles (b^k) X ∧ ∀ y ∈ V, G 0 y := by
  obtain ⟨V,hV,he,hm⟩ := h.plant hb hk (U := {X})
    (fun x h' => (mem_singleton.mp h').symm ▸ hx) (spread_one 0 b X)
  have h₀ : 0 < b := by omega
  exact ⟨V,by simpa using hV,by simpa using he,fun y hy =>
    (mem_tiles (by positivity)).mpr (mem_singleton.mp (hm y hy).1),fun y hy => (hm y hy).2⟩

end BoxGrid
end Mott
