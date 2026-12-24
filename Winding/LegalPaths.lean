module

public import Winding.OrderedTime

/-! # Every legal closed list of real hops has positive Gibbs mass at positive hopping -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind.Time
open Spec
set_option synthInstance.maxSize 512

variable {L : ℕ} {r B β U t : ℝ} {x y : Named L} {v w : List (Hop L)}

theorem concatenate (h : legal x v) (k : legal (endpoint x v) w) : legal x (v ++ w) := by
  induction v generalizing x with
  | nil => exact k
  | cons e v ih =>
    rw [legal] at h
    exact ⟨h.1,ih h.2 k⟩

theorem end_append (x : Named L) (v w : List (Hop L)) :
    endpoint x (v ++ w) = endpoint (endpoint x v) w := by
  simp [endpoint]

theorem realize_steps (hr : 0 < r) (hb : 0 < B) (hv : legal x v) :
    ∃ n : ℕ, ∃ w : Word L n, steps w = v ∧ 0 < weight r B x w := by
  induction v generalizing x with
  | nil =>
    exact ⟨0,fun _ => none,steps_nil _,by rw [weight_nil]; norm_num⟩
  | cons e v ih =>
    obtain ⟨he,hv⟩ := hv
    obtain ⟨n,w,hw,hz⟩ := ih hv
    refine ⟨n+1,Fin.cons (some e) w,by rw [steps_hop,hw],?_⟩
    rw [weight_cons]
    exact mul_pos (by simpa [rate,he] using mul_pos hb hr) hz

theorem closed_sample (hr : 0 < r) (hb : 0 < B)
    {σ : Wiring (L^3)} (hv : legal x v) (hc : endpoint x v = x ∘ σ) :
    ∃ z : Sample L, 0 < density r B z ∧ record z = (σ,x,v) := by
  obtain ⟨n,w,hw,hp⟩ := realize_steps hr hb hv
  have hh : finish x w = x ∘ σ := by rw [← endpoint_steps,hw,hc]
  refine ⟨⟨n,σ,x,w⟩,?_,by simp [record,hw]⟩
  change 0 < mass r B (σ,x,w)
  simp only [mass,raw,hh,↓reduceIte]
  exact div_pos (mul_pos (Real.exp_pos _) (mul_pos (by positivity) hp))
    (mul_pos (by positivity) (Z_pos _ hr.le hb.le))

theorem reachable [NeZero L] (x y : Named L) :
    ∃ v, legal x v ∧ endpoint x v = y := by
  suffices ∀ n : ℕ, ∀ z : Named L, (∑ a, separation (z a) (y a)) ≤ n →
      ∃ v, legal z v ∧ endpoint z v = y from this _ x le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro z hn
    by_cases hz : z = y
    · exact ⟨[],trivial,hz⟩
    obtain ⟨a,ha⟩ := Function.ne_iff.mp hz
    obtain ⟨e,hs,ht,_⟩ := step_toward ha
    let b : Hop L := (e,a)
    let z' := updateLabel z b
    have hlt : (∑ j, separation (z' j) (y j)) < n := by
      apply lt_of_lt_of_le _ hn
      rw [← add_sum_erase _ (fun j => separation (z' j) (y j)) (mem_univ a),
        ← add_sum_erase _ (fun j => separation (z j) (y j)) (mem_univ a)]
      refine add_lt_add_of_lt_of_le ?_ (le_of_eq (sum_congr rfl fun j hj => ?_))
      · simpa [z',updateLabel,b] using (show separation (dst e) (y a) <
          separation (z a) (y a) by omega)
      simp [z',updateLabel,b,(mem_erase.mp hj).1]
    obtain ⟨v,hv,he⟩ := ih _ hlt z' le_rfl
    exact ⟨b::v,⟨hs.symm,hv⟩,he⟩

end Mott.Wind.Time
