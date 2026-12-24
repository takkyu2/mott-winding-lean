module

public import Mott.Sapling

/-! # Retaining precisely those nodes with a surviving chain to the root -/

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


def spine (b d : ℕ) (o : Point) (G : ℕ → Point → Prop) (k : ℕ) (X : Point) :=
  X ∈ tiles (b^(d-k)) o ∧ ∀ j ≤ d-k, G (k+j) (parent (b^j) X)

@[simp] theorem spine_zero : spine b d o G 0 X ↔ Inside b d o G X := by
  simp [spine,Inside]

theorem spine.now (h : spine b d o G k X) : G k X := by
  simpa using h.2 0 (Nat.zero_le _)

theorem spine.and (h : spine b d o G k X) (h' : spine b d o G' k X) :
    spine b d o (meet G G') k X :=
  ⟨h.1,fun j hj => ⟨h.2 j hj,h'.2 j hj⟩⟩

theorem Inside.and (h : Inside b d o G X) (h' : Inside b d o G' X) :
    Inside b d o (meet G G') X :=
  ⟨h.1,fun j hj => ⟨h.2 j hj,h'.2 j hj⟩⟩

theorem spine.up (hb : 0 < b) (h : spine b d o G k X) (hj : j' ≤ d-k) :
    spine b d o G (k+j') (parent (b^j') X) := by
  constructor
  · rw [show d-(k+j') = d-k-j' by omega]
    exact tiles_up hb hj h.1
  intro i hi
  rw [Nat.add_assoc,← parent_mul,← pow_add]
  exact h.2 _ (by omega)

theorem spine.child (hb : 0 < b) (hk : k < d) (h : spine b d o G (k+1) X)
    (hc : G k (BoxGrid.child b X u)) : spine b d o G k (BoxGrid.child b X u) := by
  constructor
  · rw [mem_tiles (by positivity),show d-k = d-(k+1)+1 by omega,pow_succ',parent_mul,parent_child]
    exact (mem_tiles (by positivity)).mp h.1
  intro j hj
  cases j with
  | zero => simpa
  | succ j =>
    rw [pow_succ',parent_mul,parent_child,show k+(j+1) = k+1+j by omega]
    exact h.2 _ (by omega)

theorem Layered.spine (h : Layered b d G) (hb : 0 < b) (o : Point) :
    Layered b d (BoxGrid.spine b d o G) := by
  intro k hk X hx
  have hs : standing b G k X ⊆ standing b (BoxGrid.spine b d o G) k X :=
    fun _ hu => mem_standing.mpr (hx.child hb hk (mem_standing.mp hu))
  refine le_trans (card_le_card ?_) (h k hk X hx.now)
  exact fun _ hu => mem_compl.mpr fun hv => mem_compl.mp hu (hs hv)

theorem Inside.spine (h : Inside b d o G X) (hb : 0 < b) :
    Inside b d o (BoxGrid.spine b d o G) X :=
  ⟨h.1,fun j hj => by
    simpa using (spine_zero.mpr h).up hb (show j ≤ d-0 by omega)⟩

def topClear (b d n : ℕ) (o : Point) (A : Point → Prop) :=
  ∀ X ∈ tiles (b^(d-n)) o, ready b A n X

theorem topClear.above (h : topClear b d n o A) (hb : 0 < b) (hn : n ≤ k)
    (hk : k ≤ d) (hx : X ∈ tiles (b^(d-k)) o) : ready b A k X := by
  induction hn generalizing X with
  | refl => exact h _ hx
  | @step k hn ih =>
    rw [ready]
    rintro ⟨u,v,hne,hu,hv⟩
    refine hu (ih (by omega) ?_)
    rw [mem_tiles (by positivity),show d-k = d-(k+1)+1 by omega,pow_succ',parent_mul,parent_child]
    exact (mem_tiles (by positivity)).mp hx

theorem topClear.chain (h : topClear b d n o A) (hb : 0 < b) (hn : n ≤ k)
    (hk : k ≤ d) (hx : X ∈ tiles (b^(d-k)) o) : spine b d o (ready b A) k X := by
  refine ⟨hx,?_⟩
  intro j hj
  apply h.above hb (by omega) (by omega)
  rw [show d-(k+j) = d-k-j by omega]
  exact tiles_up hb hj hx

end BoxGrid
end Mott
