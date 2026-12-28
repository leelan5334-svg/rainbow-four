import Sharp
import RainbowFour.Comparison
import Diameter

/-! The largest number of private colours is a monotone lower envelope.
It has the same growth order as the unrestricted answer. -/
namespace RainbowFour.Lift
open SimpleGraph Finset
open scoped Classical
noncomputable section
variable {L M : ℕ} {S : Finset (V L)}

def capacity (L : ℕ) :=
  (univ.powerset.filter (fun S : Finset (V L) => ¬ Rainbow (X L) (paint S))).sup card

theorem le_capacity (h : ¬ Rainbow (X L) (paint S)) : S.card ≤ capacity L :=
  le_sup (f := card) (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),h⟩)

theorem optimum (L : ℕ) :
    ∃ S : Finset (V L), ¬ Rainbow (X L) (paint S) ∧ S.card = capacity L := by
  have ne : (univ.powerset.filter (fun S : Finset (V L) => ¬ Rainbow (X L) (paint S))).Nonempty := by
    refine ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),?_⟩⟩
    rintro ⟨a,b,c,d,colors,-⟩
    exact colors.1 (by simp [paint])
  obtain ⟨S,hS,e⟩ := exists_mem_eq_sup _ ne card
  exact ⟨S,(mem_filter.mp hS).2,e.symm⟩

theorem spare_background (hL : 1 ≤ L) (sep : Separated (X L) S) : ∃ v, v ∉ S := by
  by_contra! full
  have d₁ : (X L).dist (P L 0 1 0) (P L 1 1 0) = 2 := by
    rw [dist _ _ hL hL]
    decide
  have d₂ : (X L).dist (P L 1 1 0) (P L 2 1 0) = 2 := by
    rw [dist _ _ hL hL]
    decide
  exact sep.straight _ (full (P L 0 1 0)) _ (full (P L 1 1 0)) _ (full (P L 2 1 0))
    (off (by decide) hL hL (by decide)) (off (by decide) hL hL (by decide))
    (off (by decide) hL hL (by decide)) (d₁.trans d₂.symm)

theorem capacity_le (hL : 1 ≤ L) : capacity L + 2 ≤ a L := by
  obtain ⟨S,hS,he⟩ := optimum L
  rw [← he]
  have sep := separate hL hS
  exact sep.lower (spare_background hL sep)

theorem monotone (hL : 1 ≤ L) (h : L ≤ M) : capacity L ≤ capacity M := by
  rcases h.eq_or_lt with e | le
  · exact e ▸ le_rfl
  obtain ⟨S,hS,he⟩ := optimum L
  by_cases large : 4 ≤ S.card
  · have hh := le_capacity (persistence hL h large hS)
    rwa [card_image_of_injective _ (injective h),he] at hh
  · have hl : 2 ≤ M := by omega
    have hh := le_capacity (paint_avoids (fixed_ok hl))
    rw [fixed_card hl] at hh
    omega

theorem capacity_lower (L : ℕ) : 2*RainbowFour.B ((L+1)/2) ≤ capacity L := by
  let m := (L+1)/2
  obtain ⟨S,hs,hf,he⟩ := B_spec m
  have fit : 2*m ≤ L+1 := by unfold m; omega
  have huv : (0 : Fin 4) ≠ 1 := by decide
  let f := Diameter.point (0 : Fin 4) 1 L m
  let T : Finset Diameter.Label := S ×ˢ univ
  have hi : Set.InjOn f ↑T := by
    intro x hx y hy eq
    have hx' : x.1 < m := hf _ (mem_product.mp hx).1
    have hy' : y.1 < m := hf _ (mem_product.mp hy).1
    have hh := Diameter.metric huv fit (x := x) (y := y) hx' hy'
    change (X L).dist (f x) (f y) = _ at hh
    rw [eq,SimpleGraph.dist_self] at hh
    unfold gap at hh
    exact Prod.ext (by omega) (Fin.ext (by omega))
  have hh := le_capacity (paint_avoids (Diameter.separated huv fit hs hf))
  change (T.image f).card ≤ capacity L at hh
  rw [card_image_of_injOn hi] at hh
  simpa [T,card_product,he,m,mul_comm] using hh

theorem capacity_compare (hL : 1 ≤ L) :
    RainbowFour.B L ≤ capacity L ∧ capacity L + 2 ≤ a L ∧ a L ≤ 1536 * capacity L + 3 := by
  have h := (Diameter.half L).trans (capacity_lower L)
  exact ⟨h,capacity_le hL,(comparison_upper L).trans (by omega)⟩

theorem later_bound (hL : 1 ≤ L) (h : L ≤ M) :
    a L ≤ 1536 * (a M - 2) + 3 := by
  have := (capacity_compare hL).2.2
  have := monotone hL h
  have := capacity_le (hL.trans h)
  omega

theorem obstruction_to_drop (hL : 1 ≤ L) (h : L ≤ M) (drop : a M < a L) :
    capacity L + 2 < a L := by
  have := monotone hL h
  have := capacity_le (hL.trans h)
  omega

#print axioms RainbowFour.Lift.optimum
#print axioms RainbowFour.Lift.capacity_le
#print axioms RainbowFour.Lift.monotone
#print axioms RainbowFour.Lift.capacity_lower
#print axioms RainbowFour.Lift.capacity_compare
#print axioms RainbowFour.Lift.later_bound
#print axioms RainbowFour.Lift.obstruction_to_drop
end
end RainbowFour.Lift
