module

public import Winding.FockFrame

/-! # Composing projections in an arbitrary observation order -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Fock
set_option synthInstance.maxSize 512

open Probe
variable {κ : Type} [Fintype κ] [LinearOrder κ] {ι : Type}
variable (F : Frame ι κ) {i j : ι}

def half (a : Toss ι) (i : ι) : Operator κ :=
  (1/2:ℝ) • (LinearMap.id + sign (a i) • read F i)

theorem half_at (a : Toss ι) (i : ι) (X : State κ) :
    half F a i X = (1/2:ℝ) • (X + sign (a i) • read F i X) := rfl

theorem read_half (a : Toss ι) (i j : ι) (X : State κ) :
    read F i (half F a j X) = half F a j (read F i X) := by
  rw [half_at,half_at,map_smul,map_add,map_smul,read_comm]

theorem half_eigen (a : Toss ι) (i : ι) (X : State κ) :
    read F i (half F a i X) = sign (a i) • half F a i X := by
  rw [read_half,half_at,half_at,read_sq]
  cases h : a i <;> norm_num [sign] <;> module

theorem half_self (a : Toss ι) (i : ι) (X Y : State κ) :
    ip (half F a i X) Y = ip X (half F a i Y) := by
  rw [ip_swap,half_at,half_at,ip_smul,ip_smul,ip_add,ip_add,ip_smul,ip_smul,
    ip_swap Y X,ip_swap Y,read_self]

def sieve (a : Toss ι) : List ι → Operator κ
  | [] => LinearMap.id
  | j :: s => (half F a j).comp (sieve a s)

theorem sieve_cons (a : Toss ι) (j : ι) (s : List ι) (X : State κ) :
    sieve F a (j :: s) X = half F a j (sieve F a s X) := rfl

theorem read_sieve (a : Toss ι) (i : ι) (s : List ι) (X : State κ) :
    read F i (sieve F a s X) = sieve F a s (read F i X) := by
  induction s with
  | nil => rfl
  | cons j s ih => rw [sieve_cons,sieve_cons,read_half,ih]

theorem sieve_eigen (a : Toss ι) (s : List ι) (hi : i ∈ s) (X : State κ) :
    read F i (sieve F a s X) = sign (a i) • sieve F a s X := by
  induction s with
  | nil => simp at hi
  | cons j s ih =>
    rw [sieve_cons]
    rcases List.mem_cons.mp hi with rfl|h
    · exact half_eigen F a _ _
    rw [read_half,ih h,map_smul]

end Mott.Wind.Fock
