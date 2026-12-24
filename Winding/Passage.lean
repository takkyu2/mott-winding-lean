module

public import Winding.Transit

/-! # One retained trajectory per box for comparing successive row levels -/

@[expose] public section
noncomputable section
open Classical Finset Equiv
namespace Mott.Wind
open BoxGrid Chime
open scoped Fin.NatCast
set_option synthInstance.maxSize 512

variable {E : Type} {ι : Type} [DecidableEq ι] {p N M H B R W a d b K S : ℕ}
  {x y X Z : Point} {z v : Port p N M} {i : Fin (M+1)}
  {T E₀ P : Finset (Port p N M)} {c : Toss ι} {Y : Survey (Port p N M)}

open Atlas
variable {F : Atlas ι p N M H} {A : Point → Prop}
  {ℓ : Layout H} {G : ℕ → Point → Prop} {U : Finset Point}
  {C : ℕ} {ε q δ : ℝ}


def cluster (B : ℕ) (x : Point) := univ.image (fun u : Fin (B+1) => fun j => x j + u.val)

theorem cluster_card (B : ℕ) (x : Point) : (cluster B x).card = B+1 := by
  have hf : Function.Injective (fun u : Fin (B+1) => fun j => x j + u.val) :=
    fun _ _ he => Fin.ext (Nat.add_left_cancel (congrFun he 0))
  rw [cluster,card_image_of_injective _ hf,card_univ,Fintype.card_fin]

theorem cluster_near (hy : y ∈ cluster B x) : Near B x y := by
  obtain ⟨u,_,rfl⟩ := mem_image.mp hy
  intro j; dsimp only; have := u.isLt; omega

theorem two_few {α β : Type} {V : Finset α} {L : Finset α} {D : Finset β} {g : α → β}
    (hi : Set.InjOn g V) (hh : L.card + D.card < V.card) :
    ∃ t ∈ V, t ∉ L ∧ g t ∉ D := by
  by_contra! h
  have hu : (V \ L).image g ⊆ D := by
    intro y hy
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hy
    exact h t (mem_sdiff.mp ht).1 (mem_sdiff.mp ht).2
  have hb := card_le_card hu
  rw [card_image_of_injOn (hi.mono (sdiff_subset))] at hb
  have hc := card_le_card (show V ⊆ (V \ L) ∪ L from by
    intro v hv; by_cases he : v ∈ L
    · exact mem_union_right _ he
    exact mem_union_left _ (mem_sdiff.mpr ⟨hv,he⟩))
  have hd := card_union_le (V \ L) L
  omega

theorem interior_exists (hH : 80*B ≤ H) (hp : 0 < B) (X : Point) :
    ∃ x, Deep H (36*B) X x :=
  ⟨fun i => X i * H + 36*B,fun i => ⟨le_rfl,by dsimp only; omega⟩⟩

theorem Frame.usable (h : Frame F ℓ Y P c G) (i : Fin (M+1)) (ht : ℓ.trace G X)
    (hx : Deep H (36*ℓ.B) X x) : (F.lost Y P c i ℓ.B x).card ≤ 54*ℓ.K :=
  h.inspect.deleted' h.place (h.fit i)
    (fun _ hy => hx.safe ht.bottom _ (hy.mono (by omega)))

variable [Fintype ι] (I : Current Y F.machine P c)

def Leg (ℓ : Layout H) (G : ℕ → Point → Prop) (i : Fin (M+1)) (X x y : Point) :=
  parent H x = X ∧ parent H y = X ∧
    F.sampleAt ℓ Y P c G i x ∧ F.sampleAt ℓ Y P c G (finRotate _ i) y ∧
    F.value I (finRotate _ i) y - F.value I i x ≤
      Real.sqrt (flight ℓ.B * F.bill I i x)

theorem passage (h : Frame F ℓ Y P c G) (hh : 80*ℓ.B ≤ H) (i : Fin (M+1))
    (ht : ℓ.trace G X) (hx : X ∉ Y.starts.image F.box) :
    ∃ x y, Leg I ℓ G i X x y := by
  have hs := ℓ.speed
  have hr := ℓ.room
  obtain ⟨o,ho⟩ := interior_exists hh (by omega) X
  have hg := h.fit i X ht.bottom
  obtain ⟨w,hw,_⟩ := hg.test
  let A := filmWord (F.time X) i w
  have ha : Slow (A.map Prod.fst) ℓ.B := by
    unfold A; rw [filmWord,realized_marks]; exact hg.sound.speed i
  have hi (x) (h' : x ∈ cluster ℓ.B o) : ∃ u, Interior u H ∧ venue H X u = x :=
    venue_at (ho.shift (cluster_near h') (d := 35*ℓ.B) (by omega)).mem hg.sound.pad
  let : NeZero (3*H) := ⟨by omega⟩
  choose! u hu hv using hi
  let g := fun x => venue H X (ride A (u x))
  have hin : Set.InjOn g (cluster ℓ.B o) := by
    intro x h' y h'' he
    exact (hv x h').symm.trans ((congrArg (venue H X)
      ((ride A).injective (venue_inj H X he))).trans (hv y h''))
  have hb : (F.lost Y P c i ℓ.B o).card + (F.lost Y P c (finRotate _ i) ℓ.B o).card <
      (cluster ℓ.B o).card := by
    rw [cluster_card]
    have := h.usable i ht ho
    have := h.usable (finRotate _ i) ht ho
    omega
  obtain ⟨x,hx',hx₁,hy₁⟩ := two_few hin hb
  have hn := cluster_near hx'
  have hn' : Near ℓ.B x (g x) := by
    have hj := Interior_near (X := X) (hu x hx') (slow_ride ha (u x)) (by omega)
    rw [hv x hx'] at hj
    exact hj
  have hd := ho.shift hn (d := 32*ℓ.B) (by omega)
  have hd' := ho.shift (hn.trans hn') (d := 32*ℓ.B) (by omega)
  have hx₂ : F.stays Y P c i x := by_contra fun hm => hx₁
    (mem_filter.mpr ⟨mem_ball.mpr (hn.mono (by omega)),hm⟩)
  have hy₂ : F.stays Y P c (finRotate _ i) (g x) := by_contra fun hm => hy₁
    (mem_filter.mpr ⟨mem_ball.mpr ((hn.trans hn').mono (by omega)),hm⟩)
  refine ⟨x,g x,hd.owner,hd'.owner,⟨by rwa [hd.owner],hd.safe ht.bottom,hx₂⟩,
    ⟨by rwa [hd'.owner],hd'.safe ht.bottom,hy₂⟩,?_⟩
  have he : F.mark (finRotate _ i) (g x) ∉ Y.starts := fun h' =>
    hx (mem_image.mpr ⟨_,h',(hg.sound.label hd'.mem _).2.2⟩)
  have ht' := travel hg.sound.view F.clock I h.cuts hw (hg.sound.speed i)
    ((hu x hx').mono (by omega)) he
  rw [bill,ite_eq_left (hg.sound.read_at hd.mem)]
  simp only [seats,Function.comp_apply,hv x hx'] at ht'
  exact ht'

end Mott.Wind
