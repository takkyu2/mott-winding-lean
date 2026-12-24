module

public import Mott.TripSupport

/-! # Short strictly positive trips starting in a chosen layer -/

@[expose] public section
noncomputable section
open Classical Finset
namespace Mott
set_option synthInstance.maxSize 512

variable {L K n m : ℕ} [NeZero K] {r w h : ℝ}
open Equiv
variable {d : ℕ} {e f : Edge L} {j l : Fin (m+1)}


def stampOf (n m i : ℕ) : Stamp n m :=
  if h : i < (m+1)*(n+1) then finProdFinEquiv.symm ⟨i,h⟩ else (0,0)

theorem serial_stampOf {i : ℕ} (h : i < (m+1)*(n+1)) :
    serial (stampOf n m i) = i := by
  simp [stampOf,h,serial,Nat.mod_add_div]

@[simp] theorem stampOf_serial (a : Stamp n m) :
    stampOf n m (serial a) = a :=
  serial_injective (serial_stampOf (finProdFinEquiv a).isLt)

def tripOn (e : Edge L) (a : Stamp n m) (g k : ℕ) : Trip (Site L) n m :=
  ⟨src e,dst e,a,stampOf n m (serial a + g),k⟩

abbrev Detail (n d : ℕ) := Fin (n+1) × Fin (d*(n+1)) × Fin 2

def bell (e : Edge L) (j : Fin (m+1)) (u : Detail n d) :=
  tripOn e (j,u.1) (u.2.1.val+1) u.2.2.val

def ringFilm (hk : 2 ≤ K) (e : Edge L) (j : Fin (m+1)) (u : Detail n d) :=
  (bell e j u).film hk

def room (d : ℕ) (j : Fin (m+1)) := j.val + d ≤ m

theorem bell_end (e : Edge L) (hj : room d j) (u : Detail n d) :
    serial (bell e j u).b = serial (j,u.1) + (u.2.1.val+1) := by
  apply serial_stampOf
  have ht := Nat.mul_le_mul_left (n+1) (show j.val+d+1 ≤ m+1 from Nat.add_le_add_right hj 1)
  rw [Nat.mul_succ,Nat.mul_add,Nat.mul_comm (n+1) d,Nat.mul_comm (n+1) (m+1)] at ht
  rw [serial_val]
  have hg := u.2.1.isLt
  have hi := u.1.isLt
  dsimp only
  omega

theorem bell_later (e : Edge L) (hj : room d j) (u : Detail n d) :
    serial (bell e j u).a < serial (bell e j u).b := by
  rw [bell_end e hj]
  exact Nat.lt_add_of_pos_right (Nat.succ_pos _)

theorem bell_valid (hL : 3 ≤ L) (e : Edge L) (hj : room d j) (u : Detail n d) :
    (bell e j u).Valid := by
  have hn : (bell e j u).x ≠ (bell e j u).y := edge_ne (by omega) e
  have hi : (bell e j u).inside (bell e j u).b := ⟨bell_later e hj u,le_rfl⟩
  refine ⟨hn,(bell_later e hj u).le,?_⟩
  rw [Trip.count,ite_eq_left hi,ite_eq_right hn,ite_eq_left rfl]
  exact u.2.2.isLt

theorem bell_duration (e : Edge L) (hj : room d j) (u : Detail n d) :
    (bell e j u).duration = u.2.1.val + 1 := by
  rw [Trip.duration,bell_end e hj]
  exact Nat.add_sub_cancel_left _ _

theorem bell_within (e : Edge L) (hj : room d j) (u : Detail n d) :
    (bell e j u).b.1.val ≤ j.val + d := by
  by_contra! he
  have ht := Nat.mul_le_mul_left (n+1)
    (show j.val + d + 1 ≤ (bell e j u).b.1.val from he)
  rw [Nat.mul_succ,Nat.mul_add,Nat.mul_comm (n+1) d] at ht
  have hh := bell_end e hj u
  rw [serial_val,serial_val] at hh
  have hg := u.2.1.isLt
  have hi := u.1.isLt
  dsimp only at hh
  omega

theorem ring_object (hk : 2 ≤ K) (hL : 3 ≤ L) (e : Edge L)
    (hj : room d j) (u : Detail n d) :
    ringFilm hk e j u ∈ (particles L K n m).objects univ :=
  (Trip.film_fits (bell_valid hL e hj u) hk).object (bell_valid hL e hj u) (cubicGraph_edge e)

theorem ring_support (hk : 2 ≤ K) (hL : 3 ≤ L) (e : Edge L)
    (hj : room d j) (u : Detail n d) :
    support (ringFilm hk e j u) =
      Icc j (bell e j u).b.1 ×ˢ {src e,dst e} :=
  (Trip.film_fits (bell_valid hL e hj u) hk).support_eq (bell_valid hL e hj u)

omit [NeZero K] in
theorem ring_rate (hk : 2 ≤ K) (hL : 3 ≤ L) (e : Edge L)
    (hj : room d j) (u : Detail n d) (r w h : ℝ) :
    localRate r w h (ringFilm hk e j u) =
      Trip.price r (w / ((n+1:ℕ):ℝ)) (u.2.1.val+1) := by
  have hv := bell_valid hL e hj u
  rw [← bell_duration e hj u]
  exact (Trip.film_fits hv hk).cubic_price hv hL (e := e) rfl rfl r h _

omit [NeZero K] in
theorem ring_inj (hk : 2 ≤ K) (hL : 3 ≤ L) (hj : room d j) (hl : room d l)
    {u v : Detail n d} (he : ringFilm hk e j u = ringFilm hk f l v) :
    e = f ∧ j = l ∧ u = v := by
  have hh := Trip.film_inj hk (bell_valid hL e hj u) (bell_valid hL f hl v) (bell_later e hj u) he
  have hs : src e = src f := congrArg Trip.x hh
  have ht : dst e = dst f := congrArg Trip.y hh
  have ha : (j,u.1) = (l,v.1) := congrArg Trip.a hh
  have hg := congrArg Trip.duration hh
  rw [bell_duration e hj u,bell_duration f hl v] at hg
  have hc : u.2.2.val = v.2.2.val := congrArg Trip.k hh
  exact ⟨edge_unique hL hs ht,congrArg Prod.fst ha,
    Prod.ext (congrArg Prod.snd ha) (Prod.ext (Fin.ext (Nat.succ.inj hg)) (Fin.ext hc))⟩

end Mott
