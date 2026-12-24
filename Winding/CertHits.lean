module

public import Winding.CertRead

/-! # Counting all mergers visible to a local rule -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind.Cert
set_option synthInstance.maxSize 512

variable {ι Ω : Type} [Fintype ι] {P Q : Ω → Prop} {W : Ω → ι → ℝ}
  {J K : Finset ι} {m n c : ℕ} {j : ι} {f g h u v : Ω → ℝ}


variable {α β : Type} [Fintype α] {A B S T : Finset α} {C : ℝ}

theorem hits (f : Perm α) (A K : Finset α) (q : Finset α → ℝ)
    (hc : 0 ≤ C) (hq : ∀ B, q B ≤ C) (hz : ∀ B, Disjoint B K → q B = 0) :
    ∑ B ∈ (loops f).erase A, q B ≤ K.card * C := by
  let F := fun x => if x ∈ K then C else 0
  have hf (x) : 0 ≤ F x := by unfold F; split <;> first | exact hc | exact le_rfl
  have he (B : Finset α) : q B ≤ ∑ x ∈ B, F x := by
    by_cases h : Disjoint B K
    · rw [hz B h]; exact sum_nonneg (fun _ _ => hf _)
    obtain ⟨x,hx,hx'⟩ := not_disjoint_iff.mp h
    exact (hq B).trans ((show C = F x by simp [F,hx']).trans_le
      (single_le_sum (fun x _ => hf x) hx))
  refine (sum_le_sum (fun B _ => he B)).trans ?_
  refine (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun B _ _ =>
    sum_nonneg (fun x _ => hf x))).trans ?_
  rw [Probe.participant_sum f (fun _ x => F x)]
  simp [F]

omit [Fintype α] in
theorem hidden [DecidableEq α] (h : Disjoint B T) (hK : S ⊆ T) (A : Finset α) :
    (A ∪ B) ∩ S = A ∩ S := by
  ext x
  simp only [mem_inter,mem_union]
  exact ⟨fun h' => ⟨h'.1.resolve_right (fun hx => disjoint_left.mp h hx (hK h'.2)),h'.2⟩,
    fun h' => ⟨Or.inl h'.1,h'.2⟩⟩

omit [Fintype α] in
theorem union_size [DecidableEq α] (s : Finset β) (u : β → Finset α)
    (h : ∀ b, ((u b).card : ℝ) ≤ C) :
    ((s.biUnion u).card : ℝ) ≤ s.card * C := by
  refine (Nat.cast_le.mpr (show (s.biUnion u).card ≤ ∑ i ∈ s, (u i).card from card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  exact (sum_le_sum (fun i _ => h i)).trans_eq (by simp)

def merge (A B : Finset α) := A ∪ B

omit [Fintype α] in
theorem merge_eq [DecidableEq α] (A B : Finset α) : merge A B = A ∪ B := by
  ext x
  simp only [merge,mem_union]

end Mott.Wind.Cert
