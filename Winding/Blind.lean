module

public import Winding.ArcGram

/-! # A finite set of labels separates a long uninterrupted segment

The partition consists of the half-open arcs between successive pins,
and one class per cycle containing no pin. -/

@[expose] public section
noncomputable section
open Classical Equiv Finset
namespace Mott.Wind

variable {p : ℕ} {f g : Wiring p} {i j x y a b : Fin p} {E : Finset (Fin p)}

def slit (E : Finset (Fin p)) (f : Wiring p) (i j : Fin p) :=
  together f E i j ∨ (¬Live f E i ∧ f.SameCycle i j)

def ahead (f : Wiring p) (t : ℕ) (i : Fin p) :=
  (range t).image (fun j => (f^j) (f i))

def blind (E : Finset (Fin p)) (f : Wiring p) (t : ℕ) (i : Fin p) :=
  t ≤ (ahead f t i).card ∧ Disjoint E (ahead f t i)

def openTo (E : Finset (Fin p)) (f : Wiring p) (i j : Fin p) :=
  ∃ r : ℕ, (f^r) i = j ∧ ∀ m : ℕ, m < r → (f^(m+1)) i ∉ E

theorem slit.path (h : slit E f i j) : openTo E f i j ∨ openTo E f j i := by
  have go {x i j : Fin p} {n m : ℕ} (hn : (f^n) x = i) (hm : (f^m) x = j)
      (hp : ∀ r : ℕ, r < m → (f^(r+1)) x ∉ E) (hle : n ≤ m) : openTo E f i j := by
    subst i
    refine ⟨m-n,by rw [← Perm.mul_apply,← pow_add,Nat.sub_add_cancel hle,hm],?_⟩
    intro a ha
    rw [← Perm.mul_apply,← pow_add,show a+1+n=a+n+1 by omega]
    exact hp _ (by omega)
  rcases h with ⟨x,hx,hy⟩|⟨hd,hs⟩
  · obtain ⟨n,hn,hp⟩ := hx.length
    obtain ⟨m,hm,hq⟩ := hy.length
    exact (le_total n m).imp (go hn hm hq) (go hm hn hp)
  obtain ⟨n,hn⟩ := hs.exists_nat_pow_eq
  exact .inl ⟨n,hn,fun a _ ha => hd ⟨_,ha,Perm.sameCycle_pow_left.mpr .rfl⟩⟩

theorem openTo.split (h : openTo E f i j) (t : ℕ) :
    Short f t i j ∨ blind E f t i := by
  obtain ⟨n,hn,hq⟩ := h
  by_cases ht : Short f t i j
  · exact .inl ht
  have htn : t < n := lt_of_not_ge fun hu => ht ⟨_,hu,hn⟩
  have hi : Set.InjOn (fun k : ℕ => (f^k) (f i)) ↑(range t) := by
    let v := n-1
    have hv : (f^v) (f i) = j := by
      rw [← Perm.mul_apply,← pow_succ,show v+1 = n by unfold v; omega,hn]
    obtain ⟨r,_,he,hf⟩ := (show Short f v (f i) j from ⟨_,le_rfl,hv⟩).first
    have hr : t ≤ r := le_of_not_gt fun hr => ht ⟨r+1,hr,
      by rw [pow_succ,Perm.mul_apply,he]⟩
    exact (power_order he hf).mono (range_mono (by omega))
  right
  refine ⟨by rw [ahead,card_image_of_injOn hi,card_range],?_⟩
  refine disjoint_right.mpr ?_
  intro x hx
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hx
  rw [← Perm.mul_apply,← pow_succ]
  exact hq _ ((mem_range.mp hr).trans htn)

theorem slit.cover (h : slit E f i j) (t : ℕ) :
    (Short f t i j ∨ blind E f t i) ∨ (Short f t j i ∨ blind E f t j) :=
  h.path.imp (fun h => h.split t) (fun h => h.split t)

end Mott.Wind
