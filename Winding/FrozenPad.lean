module

public import Winding.FrozenCross

/-! # Fair resampling using only the free coordinates -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Filter
namespace Mott.Wind.Freeze
set_option synthInstance.maxSize 512

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J K F : Finset ι} {x y : Toss ι}

def pad (J : Finset ι) (x : Toss ι) (b : Toss J) : Toss ι :=
  fun i => if hi : i ∈ J then b ⟨i,hi⟩ else x i

def slice (J : Finset ι) (x : Toss ι) : Toss J := fun i => x i.val

omit [Fintype ι] in
@[simp] theorem pad_in (x : Toss ι) (b : Toss J) {i : ι} (hi : i ∈ J) :
    pad J x b i = b ⟨i,hi⟩ := dite_eq_left hi

omit [Fintype ι] in
theorem pad_out (x : Toss ι) (b : Toss J) {i : ι} (hi : i ∉ J) :
    pad J x b i = x i := dite_eq_right hi

omit [Fintype ι] in
theorem pad_apart (J : Finset ι) (x : Toss ι) (b : Toss J) : Apart J x (pad J x b) :=
  fun _ hi => (pad_out _ _ hi).symm

omit [Fintype ι] in
@[simp] theorem pad_slice (J : Finset ι) (x : Toss ι) : pad J x (slice J x) = x := by
  funext i
  by_cases hi : i ∈ J <;> simp [pad,slice,hi]

omit [Fintype ι] in
theorem pad_mix (J : Finset ι) (x y : Toss ι) (b : Toss J) :
    mix J x (pad J y b) = pad J x b := by
  funext i
  by_cases hi : i ∈ J <;> simp [mix,pad,hi]

def interchange (J : Finset ι) : Perm (Toss ι × Toss J) :=
  let t := fun z : Toss ι × Toss J => (pad J z.1 z.2, slice J z.1)
  have ht : Function.Involutive t := by
    rintro ⟨x,b⟩
    apply Prod.ext
    · change pad J (pad J x b) (slice J x) = x
      funext i
      by_cases hi : i ∈ J <;> simp [pad,slice,hi]
    change slice J (pad J x b) = b
    funext i
    exact pad_in _ _ i.property
  ⟨t,t,ht,ht⟩

theorem resample (J : Finset ι) (x : Toss ι) (W : Toss ι → ℝ) :
    (fair ι).avg J W x = (fair J).law.eval (fun b => W (pad J x b)) := by
  let h := fun z : Toss ι × Toss J =>
    (fair ι).law.w z.1 * ((fair J).law.w z.2 * W (mix J x z.1))
  have he := Equiv.sum_comp (interchange J) h
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at he
  have e₁ (a : Toss ι) (b : Toss J) :
      h (interchange J (a,b)) =
      (fair ι).law.w a * ((fair J).law.w b * W (pad J x b)) := by
    change (fair ι).law.w a * ((fair J).law.w b * W (mix J x (pad J a b))) = _
    rw [pad_mix]
  have e₂ (a : Toss ι) (b : Toss J) :
      h (a,b) = (fair ι).law.w a * ((fair J).law.w b * W (mix J x a)) := rfl
  have ht : (∑ a, (fair ι).law.w a) = 1 := (fair ι).total
  have hu : (∑ b, (fair J).law.w b) = 1 := (fair J).total
  simp only [e₁,e₂,← mul_sum] at he
  simp only [← sum_mul,ht,hu,one_mul] at he
  exact he.symm

end Mott.Wind.Freeze
