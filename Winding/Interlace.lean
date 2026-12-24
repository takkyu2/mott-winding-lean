module

public import Winding.GateIncrement

/-! # Interlaced pairs cancel by a change of both binary choices -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind.Probe
set_option synthInstance.maxSize 512

variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  {f g : Perm α} {e x : α} {A B T : Finset α} {U : Finset (Finset α)}


variable (D : Switches ι α) {a : Toss ι} {i j : ι}
  {k : Perm α} {y u v : α}

variable (n : Finset α → Finset α → ℝ)

theorem value_at (hx : x ∈ loop f y) :
    value n T f x = value n T f y := by
  rw [value,value,identify (listed _ _) hx]

theorem span_either (h : T = spanAt D f i) (hj : j ∈ gates D T) (hs : SplitAt D f j) :
    let p := value n T f
    difference D p j = difference D p i ∨ difference D p j = -difference D p i := by
  rw [h] at hj
  obtain ⟨hl,hr⟩ := (mem_gates D).mp hj
  have hn {x : α} (hx : D.left j ∈ loop f x) : D.right j ∉ loop f x :=
    fun hy => hs ((mem_loop.mp hx).symm.trans (mem_loop.mp hy))
  dsimp only [difference]
  rcases mem_union.mp hl with hx|hx
  · left
    rw [value_at n hx,value_at n ((mem_union.mp hr).resolve_left (hn hx))]
  right
  rw [value_at n hx,value_at n ((mem_union.mp hr).resolve_right (hn hx))]
  ring

theorem interlaced (hb : D.Built) (hij : i ≠ j)
    (hi : i ∈ gates D T) (hj : j ∈ gates D T)
    (ha : T ∈ loops (D.run a)) (hk : T ∈ loops (D.run (turn i (turn j a)))) :
    increment D n T a i * increment D n T a j +
      increment D n T (turn i (turn j a)) i * increment D n T (turn i (turn j a)) j = 0 := by
  let p := value n T (D.run (turn i a))
  let q := value n T (D.run (turn j a))
  have hz := complementary_differences D hb hij p q
    (value_fixed n _ _ ) (value_fixed n _ _)
  have hs := cut_apart D hb hk hj
  rw [turn_comm i j a,turn_twice] at hs
  have h := ((span_flip D a i).trans (span_whole D ha hi)).symm
  have hr : turn j (turn i (turn j a)) = turn i a := by rw [turn_comm i j a,turn_twice]
  simp only [increment,turn_twice,hr]
  change difference D p i * difference D q j +
    difference D q i * difference D p j = 0
  rcases span_either D n h hj hs with he|he
  · change difference D p j = difference D p i at he
    rw [he] at hz ⊢
    linarith only [hz]
  change difference D p j = -difference D p i at he
  rw [he] at hz ⊢
  linarith only [hz]

def crossed (T : Finset α) (i j : ι) (a : Toss ι) :=
  if T ∈ loops (D.run a) ∧ T ∈ loops (D.run (turn i (turn j a))) then
    increment D n T a i * increment D n T a j else 0

theorem interlaced_mean (hb : D.Built) (hij : i ≠ j)
    (hi : i ∈ gates D T) (hj : j ∈ gates D T) :
    (fair ι).law.eval (crossed D n T i j) = 0 := by
  have ht (a : Toss ι) : turn i (turn j (turn i (turn j a))) = a := by
    rw [turn_comm i j a,turn_twice,turn_twice]
  let F := crossed D n T i j
  have h (a : Toss ι) : F a + F (turn i (turn j a)) = 0 := by
    simp only [F,crossed,ht]
    by_cases he : T ∈ loops (D.run a) ∧ T ∈ loops (D.run (turn i (turn j a)))
    · rw [ite_eq_left he,ite_eq_left (And.symm he)]
      exact interlaced D n hb hij hi hj he.1 he.2
    rw [ite_eq_right he,ite_eq_right (mt And.symm he),add_zero]
  have hz : (fair ι).law.eval (fun a => F a + F (turn i (turn j a))) = 0 := by
    simp only [h,Weighted.eval_const,zero_mul]
  rw [Weighted.eval_add,turns_avg] at hz
  exact (show (fair ι).law.eval F = 0 by linarith only [hz])

end Mott.Wind.Probe
