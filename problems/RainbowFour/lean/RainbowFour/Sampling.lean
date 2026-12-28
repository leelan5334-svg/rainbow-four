import RainbowFour.Isolation
import Mathlib.NumberTheory.Bertrand

/-! A finite double count over the affine group. Each colour with frequency
in [t,4t) has a positive absolute chance of being isolated. -/

namespace RainbowFour.Restriction
open Finset
open scoped Classical
noncomputable section
variable {C : Type*} [DecidableEq C] {f : ℕ → C} {n p t m x : ℕ}

def fibre (f : ℕ → C) (n : ℕ) (c : C) := (range n).filter fun y => f y = c

variable [Fact p.Prime]

def slopes (p : ℕ) [Fact p.Prime] := (univ : Finset (ZMod p)).erase 0
def maps (p : ℕ) [Fact p.Prime] := slopes p ×ˢ (univ : Finset (ZMod p))
def aim (x j : ℕ) (a : ZMod p) : Map p := (a,j-a*x)

theorem slopes_card (p : ℕ) [Fact p.Prime] : (slopes p).card = p-1 := by
  rw [slopes,card_erase_of_mem (mem_univ _),card_univ,ZMod.card]

theorem maps_card (p : ℕ) [Fact p.Prime] : (maps p).card = (p-1)*p := by
  rw [maps,card_product,slopes_card,card_univ,ZMod.card]

private theorem aim_pos {j : ℕ} (a : ZMod p) (hj : j < p) : pos (aim x j a) x = j := by
  simp only [pos,mark,aim,add_sub_cancel,ZMod.val_natCast_of_lt hj]

private theorem target_inj {j y : ℕ} (hn : n ≤ p) (hx : x < n) (hy : y < n) (hne : y ≠ x) :
    Function.Injective (fun a : ZMod p => pos (aim x j a) y) := by
  intro a b e
  have he := ZMod.val_injective p (show (mark (aim x j a) y).val = (mark (aim x j b) y).val from e)
  have hxy : (y : ZMod p) ≠ x := fun h => hne (cast_inj (hy.trans_le hn) (hx.trans_le hn) h)
  apply mul_right_cancel₀ (sub_ne_zero.mpr hxy)
  simp only [mark,aim] at he
  linear_combination he

/-- A specified rival rules out at most 3(m-1) nonzero slopes.
The occupied position itself is impossible for a different point. -/
theorem rival_bound {j y : ℕ} (hn : n ≤ p) (hm : 3*(m-1) < p) (hj : j ≤ 3*(m-1))
    (hx : x < n) (hy : y < n) (hne : y ≠ x) :
    ((slopes p).filter fun a => pos (aim x j a) y ≤ 3*(m-1)).card ≤ 3*(m-1) := by
  let T := (range (3*(m-1)+1)).erase j
  have ht : T.card = 3*(m-1) := by
    unfold T
    rw [card_erase_of_mem (mem_range.mpr (by omega)),card_range]
    omega
  refine le_trans ?_ ht.le
  refine card_le_card_of_injOn (fun a => pos (aim x j a) y) ?_
    (target_inj hn hx hy hne).injOn
  intro a ha
  obtain ⟨ha,hv⟩ := mem_filter.mp ha
  refine mem_erase.mpr ⟨?_,mem_range.mpr (Nat.lt_succ_of_le hv)⟩
  intro e
  have h₀ : (aim x j a).1 ≠ 0 := (mem_erase.mp ha).1
  apply hne
  apply mark_inj hn h₀ hy hx
  exact ZMod.val_injective p (e.trans (aim_pos (x := x) a (hj.trans_lt hm)).symm)

/-- Count maps hitting an individual position in the central interval. -/
theorem per_label {j : ℕ} (hn : n ≤ p) (hm : 3*(m-1) < p) (hj : j < m)
    (budget : 24*t*(m-1) ≤ p-1) (hx : x < n) (hf : (fibre f n (f x)).card ≤ 4*t) :
    p-1 ≤ 2 * (((maps p).filter fun g => Hit f n m g x).filter
      (fun g => label g m x = j)).card := by
  let u := m-1+j
  have hu : u ≤ 3*(m-1) := by unfold u; omega
  let rivals := (fibre f n (f x)).erase x
  let badFor := fun y => (slopes p).filter fun a => pos (aim x u a) y ≤ 3*(m-1)
  let bad := rivals.biUnion badFor
  have hb (y : ℕ) (hy : y ∈ rivals) : (badFor y).card ≤ 3*(m-1) :=
    rival_bound hn hm hu hx (mem_range.mp (mem_filter.mp (mem_erase.mp hy).2).1)
      (mem_erase.mp hy).1
  have loss : 2 * bad.card ≤ p-1 := by
    have h₁ : bad.card ≤ rivals.card * (3*(m-1)) :=
      card_biUnion_le.trans ((sum_le_sum hb).trans (by simp))
    have h₂ : rivals.card ≤ 4*t := card_erase_le.trans hf
    calc
      _ ≤ 2 * (4*t * (3*(m-1))) := Nat.mul_le_mul_left _ (h₁.trans (Nat.mul_le_mul_right _ h₂))
      _ = 24*t*(m-1) := by ring
      _ ≤ _ := budget
  let good := slopes p \ bad
  have hg : p-1 ≤ 2 * good.card := by
    have sub : slopes p ⊆ good ∪ bad := by
      intro a ha
      by_cases h : a ∈ bad
      · exact mem_union_right _ h
      exact mem_union_left _ (mem_sdiff.mpr ⟨ha,h⟩)
    have hh := (card_le_card sub).trans (card_union_le _ _)
    rw [slopes_card] at hh
    omega
  refine hg.trans (Nat.mul_le_mul_left _ (card_le_card_of_injOn (aim x u) ?_ ?_))
  · intro a ha
    obtain ⟨ha,hbad⟩ := mem_sdiff.mp ha
    have he : pos (aim x u a) x = u := aim_pos a (hu.trans_lt hm)
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨ha,mem_univ _⟩,?_
      ⟩,by unfold label; rw [he]; unfold u; omega⟩
    refine ⟨hx,by rw [he]; unfold u; omega,by rw [he]; unfold u; omega,?_⟩
    intro y hy hv e
    by_contra hne
    exact hbad (mem_biUnion.mpr ⟨y,mem_erase.mpr ⟨Ne.symm hne,mem_filter.mpr
      ⟨mem_range.mpr hy,e.symm⟩⟩,mem_filter.mpr ⟨ha,hv⟩⟩)
  · exact fun a _ b _ he => congrArg Prod.fst he

theorem per_point (hn : n ≤ p) (hm : 3*(m-1) < p)
    (budget : 24*t*(m-1) ≤ p-1) (hx : x < n) (hf : (fibre f n (f x)).card ≤ 4*t) :
    m*(p-1) ≤ 2 * ((maps p).filter fun g => Hit f n m g x).card := by
  have h := sum_le_sum (s := range m)
    (fun j hj => per_label hn hm (mem_range.mp hj) budget hx hf)
  rw [sum_const,card_range,smul_eq_mul,← mul_sum,
    sum_card_fiberwise_eq_card_filter _ _ (fun g => label g m x)] at h
  exact h.trans (Nat.mul_le_mul_left _ (card_filter_le _ _))

/-- The number of points at this frequency is at most
4 p b / m, by counting incidences in the two orders. -/
theorem double_count_of_cap {S : Finset ℕ} {b : ℕ} (hp : 3*n < p)
    (hm : 3*(m-1) < p) (budget : 24*t*(m-1) ≤ p-1)
    (cap : ∀ (g : Map p), g.1 ≠ 0 → ∀ T : Finset ℕ, (∀ x ∈ T, Hit f n m g x) →
      T.card ≤ 2*b)
    (hs : ∀ x ∈ S, x < n ∧ (fibre f n (f x)).card ≤ 4*t) :
    S.card * m ≤ 4 * p * b := by
  let r := fun x (g : Map p) => Hit f n m g x
  have lo (x : ℕ) (hx : x ∈ S) :
      m*(p-1) ≤ 2*(bipartiteAbove r (maps p) x).card :=
    per_point (by omega) hm budget (hs x hx).1 (hs x hx).2
  have hi (g : Map p) (hg : g ∈ maps p) :
      (bipartiteBelow r S g).card ≤ 2 * b :=
    cap g (mem_erase.mp (mem_product.mp hg).1).1 _ (fun _ hx => (mem_filter.mp hx).2)
  have hh := sum_le_sum lo
  rw [sum_const,smul_eq_mul,← mul_sum,
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r] at hh
  have hu := sum_le_sum hi
  rw [sum_const,smul_eq_mul,maps_card] at hu
  apply Nat.le_of_mul_le_mul_right _ (show 0 < p-1 from Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt)
  calc
    _ = S.card * (m*(p-1)) := by ring
    _ ≤ _ := hh
    _ ≤ 2 * ((p-1)*p * (2 * b)) := Nat.mul_le_mul_left _ hu
    _ = _ := by ring

theorem double_count {S : Finset ℕ} (h : Avoids f n) (hp : 3*n < p)
    (hm : 3*(m-1) < p) (hm' : 0 < m) (budget : 24*t*(m-1) ≤ p-1)
    (hs : ∀ x ∈ S, x < n ∧ (fibre f n (f x)).card ≤ 4*t) :
    S.card * m ≤ 4 * p * B m := by
  exact double_count_of_cap hp hm budget
    (fun _ ha _ hits => isolated_bound h hp ha hm hm' hits) hs

end
end RainbowFour.Restriction
