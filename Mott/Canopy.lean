module

public import Mott.Rare

/-! # Stopping the binary probability estimate below the top level -/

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

variable {P : Weighted Ω} {D θ : ℝ} {test : Ω → Point → Prop}


def upperLoss (b d n : ℕ) (D θ : ℝ) :=
  ((b^(d-n))^3:ℕ) * (D*θ^(2^n))

def blown (b d n : ℕ) (o : Point) (test : Ω → Point → Prop) (ω : Ω) :=
  ¬ topClear b d n o (test ω)

def dropped (b d : ℕ) (o : Point) (test : Ω → Point → Prop) (k : ℕ)
    (X : Point) (ω : Ω) := ¬spine b d o (ready b (test ω)) k X

theorem parent_node (hb : 0 < b) (hk : k < d) (hx : X ∈ tiles (b^(d-k)) o) :
    parent b X ∈ tiles (b^(d-(k+1))) o := by
  rw [mem_tiles (by positivity),← parent_mul,← pow_succ',show d-(k+1)+1 = d-k by omega]
  exact (mem_tiles (by positivity)).mp hx

theorem dropped_step (hb : 0 < b) (hk : k < d) (ω : Ω)
    (h : dropped b d o test k X ω) :
    ¬ready b (test ω) k X ∨ dropped b d o test (k+1) (parent b X) ω := by
  refine or_iff_not_imp_left.mpr fun hs hp => h ?_
  have hu : ready b (test ω) k (child b (parent b X) (digit hb X)) := by
    rw [child_parent]; exact by_contra hs
  simpa only [child_parent] using spine.child hb hk hp hu

theorem spike (ht : 0 ≤ θ) (hs : θ ≤ 1/2) (k : ℕ) :
    2*θ^(2^(k+1)) ≤ θ^(2^k) := by
  have hh : θ^(2^k) ≤ θ :=
    pow_le_of_le_one ht (by linarith) (by positivity)
  rw [pow_succ,pow_mul,sq,← mul_assoc]
  exact mul_le_of_le_one_left (by positivity) (by linarith)

namespace Rare
variable (h : Rare b n 1 P test D θ)
include h

theorem top (d : ℕ) (o : Point) : P.event (blown b d n o test) ≤ upperLoss b d n D θ := by
  refine (P.event_union (tiles (b^(d-n)) o) (fun X ω => ¬ready b (test ω) n X)
    (fun ω _ hw => by unfold blown topClear at hw; push Not at hw; exact hw)).trans ?_
  refine (sum_le_sum (fun X _ => h.one le_rfl X)).trans_eq ?_
  rw [sum_const,tiles_card,nsmul_eq_mul]; rfl

theorem chain (hs : θ ≤ 1/2) (hn : n ≤ d) (hk : k ≤ n)
    (hx : X ∈ tiles (b^(d-k)) o) :
    P.event (dropped b d o test k X) ≤ upperLoss b d n D θ + 2*D*θ^(2^k) := by
  induction hk using Nat.decreasingInduction generalizing X with
  | self =>
    have ht := h.top d o
    refine le_trans (P.event_mono (B := blown b d n o test)
      (fun _ _ hd hg => hd (hg.chain h.positive le_rfl hn hx))) ?_
    exact ht.trans (le_add_of_nonneg_right (mul_nonneg (mul_nonneg zero_le_two h.scale)
      (pow_nonneg h.rate _)))
  | of_succ k hk ih =>
    have hk' := hk.trans_le hn
    have hl := ih (parent_node h.positive hk' hx)
    have hh := P.event_or (fun ω => ¬ready b (test ω) k X)
      (dropped b d o test (k+1) (parent b X))
    refine (P.event_mono (fun ω _ => dropped_step h.positive hk' ω)).trans
      (hh.trans ((add_le_add (h.one hk.le X) hl).trans ?_))
    linarith only [mul_le_mul_of_nonneg_left (spike h.rate hs k) h.scale]

theorem leaf (hs : θ ≤ 1/2) (hn : n ≤ d) (hx : X ∈ tiles (b^d) o) :
    P.event (fun ω => ¬Inside b d o (ready b (test ω)) X) ≤
      upperLoss b d n D θ + 2*D*θ := by
  have he := h.chain hs hn (Nat.zero_le _) (by simpa using hx : X ∈ tiles (b^(d-0)) o)
  unfold dropped at he; simpa using he

end Rare
end BoxGrid
end Mott
