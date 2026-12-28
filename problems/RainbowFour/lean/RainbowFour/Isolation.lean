import RainbowFour.Punctured
import RainbowFour.Upper

/-! Isolated colours in a short interval after an affine permutation.
The projected labels of such points in one half of the original interval
avoid both equations defining a punctured progression. -/

namespace RainbowFour.Restriction
open Finset
open scoped Classical
noncomputable section

variable {V C : Type*} {n m p : ℕ} {f : ℕ → C}

/-- Four consecutive terms of an ordinary progression, in either order. -/
def Avoids (f : ℕ → C) (n : ℕ) : Prop :=
  ∀ x < n, ∀ y < n, ∀ z < n, ∀ w < n, x+z = 2*y → y+w = 2*z →
    ¬ Different (f x) (f y) (f z) (f w)

theorem avoids_on_line {H : SimpleGraph V} {v : ℕ → V} {c : V → C}
    (h : ¬ Rainbow H c) (line : OnLine H v n) : Avoids (c ∘ v) n := by
  intro x hx y hy z hz w hw h₁ h₂ hd
  refine h ⟨v x,v y,v z,v w,hd,?_,?_⟩
  · rw [line x hx y hy,line y hy z hz]
    unfold gap
    omega
  · rw [line y hy z hz,line z hz w hw]
    unfold gap
    omega

variable [Fact p.Prime]
abbrev Map (p : ℕ) := ZMod p × ZMod p

def mark (g : Map p) (x : ℕ) : ZMod p := g.1*x + g.2
def pos (g : Map p) (x : ℕ) : ℕ := (mark g x).val
def label (g : Map p) (m x : ℕ) : ℕ := pos g x - (m-1)

structure Hit (f : ℕ → C) (n m : ℕ) (g : Map p) (x : ℕ) : Prop where
  input : x < n
  lo : m-1 ≤ pos g x
  hi : pos g x ≤ 2*(m-1)
  unique : ∀ y < n, pos g y ≤ 3*(m-1) → f x = f y → x = y

variable {g : Map p} {x y z w : ℕ}

theorem cast_inj {a b : ℕ} (ha : a < p) (hb : b < p)
    (he : (a : ZMod p) = b) : a = b :=
  (ZMod.val_natCast_of_lt ha).symm.trans ((congrArg ZMod.val he).trans
    (ZMod.val_natCast_of_lt hb))

@[simp] theorem pos_cast (g : Map p) (x : ℕ) : (pos g x : ZMod p) = mark g x :=
  ZMod.natCast_zmod_val _

theorem mark_inj (hp : n ≤ p) (ha : g.1 ≠ 0) (hx : x < n) (hy : y < n)
    (he : mark g x = mark g y) : x = y :=
  cast_inj (hx.trans_le hp) (hy.trans_le hp) (mul_left_cancel₀ ha (add_right_cancel he))

theorem Hit.label_inj (hx : Hit f n m g x) (hy : Hit f n m g y)
    (hp : n ≤ p) (ha : g.1 ≠ 0) (e : label g m x = label g m y) : x = y := by
  have := hx.lo
  have := hy.lo
  unfold label at e
  exact mark_inj hp ha hx.input hy.input (ZMod.val_injective p
    (show pos g x = pos g y by omega))

/-- Affine relations modulo p lift to exact equalities on the source interval. -/
private theorem lift_weight {b : ℕ} (hb : b = 1 ∨ b = 2) (hp : 3*n < p) (ha : g.1 ≠ 0)
    (hx : Hit f n m g x) (hy : Hit f n m g y) (hz : Hit f n m g z)
    (he : label g m x + b*label g m y = (b+1)*label g m z) : x+b*y = (b+1)*z := by
  have hl : pos g x + b*pos g y = (b+1)*pos g z := by
    have := hx.lo
    have := hy.lo
    have := hz.lo
    unfold label at he
    rcases hb with rfl|rfl <;> omega
  have he' : ((pos g x + b*pos g y : ℕ) : ZMod p) = ((b+1:ℕ)*pos g z : ℕ) := by rw [hl]
  push_cast at he'
  simp only [pos_cast,mark] at he'
  have h₁ := hx.input
  have h₂ := hy.input
  have h₃ := hz.input
  apply cast_inj (p := p) (by rcases hb with rfl|rfl <;> omega)
    (by rcases hb with rfl|rfl <;> omega)
  apply mul_left_cancel₀ ha
  push_cast
  linear_combination he'

/-- The fourth label belongs to the enlarged interval, even if it falls
outside the interval used for the three selected labels. -/
theorem in_margin (hm : 3*(m-1) < p) (hx : Hit f n m g x)
    (hy : Hit f n m g y) (hz : Hit f n m g z) (he : w+z = x+y) :
    pos g w ≤ 3*(m-1) := by
  have h₁ := hx.lo
  have h₂ := hx.hi
  have h₃ := hy.lo
  have h₄ := hy.hi
  have h₅ := hz.lo
  have h₆ := hz.hi
  let d := pos g x + pos g y - pos g z
  have hd : d + pos g z = pos g x + pos g y := by unfold d; omega
  have hb : d ≤ 3*(m-1) := by unfold d; omega
  have he' := congrArg (Nat.cast : ℕ → ZMod p) he
  have hd' := congrArg (Nat.cast : ℕ → ZMod p) hd
  push_cast at he' hd'
  simp only [pos_cast,mark] at hd'
  have hu : mark g w = (d : ZMod p) := by
    unfold mark
    linear_combination g.1 * he' - hd'
  unfold pos
  rw [hu,ZMod.val_natCast_of_lt (hb.trans_lt hm)]
  exact hb

private theorem Hit.fresh (hx : Hit f n m g x) (hy : Hit f n m g y)
    (h : x ≠ y) : f x ≠ f y :=
  fun e => h (hx.unique y hy.input (by have := hy.hi; omega) e)

private theorem extend (h : Avoids f n) (hm : 3*(m-1) < p) (hx : Hit f n m g x)
    (hy : Hit f n m g y) (hz : Hit f n m g z) (he : x+y = 2*z)
    (hw : z ≤ 2*x ∧ 2*x < n+z) : x = z := by
  by_contra hne
  let w := 2*x-z
  have hw' : w < n := by unfold w; omega
  have ew : w+z = x+x := by unfold w; omega
  have hit := in_margin hm hx hx hz ew
  have fresh {i : ℕ} (hi : Hit f n m g i) (h : i ≠ w) : f i ≠ f w :=
    fun e => h (hi.unique _ hw' hit e)
  refine h w hw' x hx.input z hz.input y hy.input (by omega) he
    ⟨(fresh hx (by omega)).symm,(fresh hz (by omega)).symm,(fresh hy (by omega)).symm,
      hx.fresh hz hne,hx.fresh hy (by omega),hz.fresh hy (by omega)⟩

private theorem weighted (h : Avoids f n) (hm : 3*(m-1) < p) (hx : Hit f n m g x)
    (hy : Hit f n m g y) (hz : Hit f n m g z) (he : x+2*y = 3*z) : x = z := by
  by_contra hne
  have := hx.input
  have := hy.input
  let w := x+y-z
  have hw : w < n := by unfold w; omega
  have ew : w+z = x+y := by unfold w; omega
  have hit := in_margin hm hx hy hz ew
  have fresh {i : ℕ} (hi : Hit f n m g i) (h : i ≠ w) : f i ≠ f w :=
    fun e => h (hi.unique _ hw hit e)
  exact h x hx.input w hw z hz.input y hy.input (by omega) (by omega)
    ⟨fresh hx (by omega),hx.fresh hz hne,hx.fresh hy (by omega),
      (fresh hz (by omega)).symm,(fresh hy (by omega)).symm,hz.fresh hy (by omega)⟩

theorem isolated_clean {S : Finset ℕ} (h : Avoids f n) (hp : 3*n < p) (ha : g.1 ≠ 0)
    (hm : 3*(m-1) < p) (hits : ∀ i ∈ S, Hit f n m g i)
    (side : ∀ i ∈ S, ∀ j ∈ S, (2*i < n ↔ 2*j < n)) :
    Clean (S.image (label g m)) := by
  constructor
  · intro a ha' b hb c hc e
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha'
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hc
    have hh := side x hx y hy
    have hx' := hits x hx
    have hy' := hits y hy
    have hz' := hits z hz
    have he : x+y = 2*z := by
      simpa using lift_weight (b := 1) (Or.inl rfl) hp ha hx' hy' hz' (by simpa using e)
    apply congrArg
    have := hx'.input
    have := hy'.input
    have := hz'.input
    by_cases h₁ : z ≤ 2*x ∧ 2*x < n+z
    · exact extend h hm hx' hy' hz' he h₁
    have h₂ := extend h hm hy' hx' hz' (by omega) (by omega)
    omega
  · intro a ha' b hb c hc e
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha'
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hc
    apply congrArg
    exact weighted h hm (hits x hx) (hits y hy) (hits z hz)
      (lift_weight (b := 2) (Or.inr rfl) hp ha (hits x hx) (hits y hy) (hits z hz) e)

theorem isolated_bound {S : Finset ℕ} (h : Avoids f n) (hp : 3*n < p) (ha : g.1 ≠ 0)
    (hm : 3*(m-1) < p) (hm' : 0 < m) (hits : ∀ i ∈ S, Hit f n m g i) :
    S.card ≤ 2 * B m := by
  have half (T : Finset ℕ) (sub : T ⊆ S) (side : ∀ i ∈ T, ∀ j ∈ T, (2*i < n ↔ 2*j < n)) :
      T.card ≤ B m := by
    have hv := fun i hi => hits i (sub hi)
    have hinj : Set.InjOn (label g m) ↑T :=
      fun x hx y hy => (hv x hx).label_inj (hv y hy) (by omega) ha
    rw [← card_image_of_injOn hinj]
    apply (isolated_clean h hp ha hm hv side).le_B
    intro a ham
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ham
    have := (hv x hx).hi
    unfold label
    omega
  have h₁ := half (S.filter (fun x => 2*x < n)) (filter_subset _ _)
    (fun _ hi _ hj => iff_of_true (mem_filter.mp hi).2 (mem_filter.mp hj).2)
  have h₂ := half (S.filter (fun x => ¬ 2*x < n)) (filter_subset _ _)
    (fun _ hi _ hj => iff_of_false (mem_filter.mp hi).2 (mem_filter.mp hj).2)
  have ht := card_filter_add_card_filter_not (s := S) (fun x => 2*x < n)
  omega

end
end RainbowFour.Restriction
