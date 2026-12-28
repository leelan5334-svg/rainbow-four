import RainbowFour.Digits
import RainbowFour.Metric

/-! The extremal function B(n) for avoiding three out of four terms.
A no-carry product makes the bounds at different scales summable. -/

namespace RainbowFour
open Finset
open scoped Classical
noncomputable section

def B (n : ℕ) : ℕ :=
  ((range n).powerset.filter Clean).sup card

theorem Clean.le_B {s : Finset ℕ} {n : ℕ} (h : Clean s) (hs : ∀ x ∈ s, x < n) :
    s.card ≤ B n :=
  le_sup (f := card) (mem_filter.mpr ⟨mem_powerset.mpr
    (fun x hx => mem_range.mpr (hs x hx)),h⟩)

theorem B_spec (n : ℕ) : ∃ s : Finset ℕ, Clean s ∧ (∀ x ∈ s, x < n) ∧ s.card = B n := by
  have hn : ((range n).powerset.filter Clean).Nonempty := by
    refine ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),?_⟩⟩
    constructor <;> simp
  obtain ⟨s,hs,he⟩ := exists_mem_eq_sup _ hn card
  exact ⟨s,(mem_filter.mp hs).2,fun x hx => mem_range.mp
    (mem_powerset.mp (mem_filter.mp hs).1 hx),he.symm⟩

private theorem split_block {l a b x y : ℕ} (ha : a < l) (hb : b < l)
    (he : a+l*x = b+l*y) : a = b ∧ x = y := by
  have ht := congrArg (· % l) he
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at ht
  have hh : l*x = l*y := by omega
  exact ⟨ht,Nat.eq_of_mul_eq_mul_left (by omega : 0 < l) hh⟩

/-- A clean set in [0,m) can be copied 2^i times in [0,m*4^i). -/
theorem amplification (m i : ℕ) : B m * 2^i ≤ B (m*4^i) := by
  obtain ⟨s,hs,hb,he⟩ := B_spec m
  let f : ℕ × ℕ → ℕ := fun v => v.1 + (3*m)*v.2
  let T := (s ×ˢ binary i).image f
  have hi : Set.InjOn f ↑(s ×ˢ binary i) := by
    rintro ⟨x,u⟩ hx ⟨y,v⟩ hy e
    have := hb x (mem_product.mp hx).1
    have := hb y (mem_product.mp hy).1
    have h := split_block (l := 3*m) (a := x) (b := y) (x := u) (y := v)
      (by omega) (by omega) e
    exact Prod.ext h.1 h.2
  have hT : T.card = B m * 2^i := by
    unfold T
    rw [card_image_of_injOn hi,card_product,binary_card,he]
  have fits (a : ℕ) (ha : a ∈ T) : a < m*4^i := by
    obtain ⟨⟨x,u⟩,hp,rfl⟩ := mem_image.mp ha
    have h₁ := hb x (mem_product.mp hp).1
    have h₂ := Nat.mul_le_mul_left m (binary_fits i u (mem_product.mp hp).2)
    dsimp [f]
    nlinarith
  have ht : Clean T := by
    constructor
    · intro a ha b hb' c hc e
      obtain ⟨⟨x,u⟩,hx,rfl⟩ := mem_image.mp ha
      obtain ⟨⟨y,v⟩,hy,rfl⟩ := mem_image.mp hb'
      obtain ⟨⟨z,w⟩,hz,rfl⟩ := mem_image.mp hc
      obtain ⟨hx,hu⟩ := mem_product.mp hx
      obtain ⟨hy,hv⟩ := mem_product.mp hy
      obtain ⟨hz,hw⟩ := mem_product.mp hz
      have := hb x hx
      have := hb y hy
      have := hb z hz
      dsimp [f] at e ⊢
      have h := split_block (l := 3*m) (a := x+y) (b := 2*z) (x := u+v) (y := 2*w)
        (by omega) (by omega) (by linarith)
      rw [hs.two x hx y hy z hz h.1,(binary_clean i).two u hu v hv w hw h.2]
    · intro a ha b hb' c hc e
      obtain ⟨⟨x,u⟩,hx,rfl⟩ := mem_image.mp ha
      obtain ⟨⟨y,v⟩,hy,rfl⟩ := mem_image.mp hb'
      obtain ⟨⟨z,w⟩,hz,rfl⟩ := mem_image.mp hc
      obtain ⟨hx,hu⟩ := mem_product.mp hx
      obtain ⟨hy,hv⟩ := mem_product.mp hy
      obtain ⟨hz,hw⟩ := mem_product.mp hz
      have := hb x hx
      have := hb y hy
      have := hb z hz
      dsimp [f] at e ⊢
      have h := split_block (l := 3*m) (a := x+2*y) (b := 3*z) (x := u+2*v) (y := 3*w)
        (by omega) (by omega) (by linarith)
      rw [hs.three x hx y hy z hz h.1,(binary_clean i).three u hu v hv w hw h.2]
  rw [← hT]
  exact ht.le_B fits

theorem B_mono {m n : ℕ} (h : m ≤ n) : B m ≤ B n := by
  obtain ⟨s,hs,hb,he⟩ := B_spec m
  exact he.symm.le.trans (hs.le_B fun x hx => (hb x hx).trans_le h)

/-- Divide the most frequent residue class modulo three by the spacing. -/
theorem comparison_lower (L : ℕ) : B L + 6 ≤ 3 * a L := by
  obtain ⟨s,hs,hb,he⟩ := B_spec L
  let R := fun i => s.filter fun x => x%3 = i
  have bound (i : ℕ) (_ : i ∈ range 3) : (R i).card + 2 ≤ a L := by
    let g : ℕ → ℕ := (· / 3)
    have spec {x : ℕ} (h : x ∈ R i) : x ∈ s ∧ x%3 = i := mem_filter.mp h
    have hi : Set.InjOn g ↑(R i) := by
      intro x hx y hy e
      have := (spec hx).2
      have := (spec hy).2
      unfold g at e
      omega
    have hc : Clean ((R i).image g) := by
      constructor
      · intro x hx y hy z hz h
        obtain ⟨x,hx',rfl⟩ := mem_image.mp hx
        obtain ⟨y,hy',rfl⟩ := mem_image.mp hy
        obtain ⟨z,hz',rfl⟩ := mem_image.mp hz
        obtain ⟨hx,he₁⟩ := spec hx'
        obtain ⟨hy,he₂⟩ := spec hy'
        obtain ⟨hz,he₃⟩ := spec hz'
        apply congrArg g
        apply hs.two x hx y hy z hz
        unfold g at h
        omega
      · intro x hx y hy z hz h
        obtain ⟨x,hx',rfl⟩ := mem_image.mp hx
        obtain ⟨y,hy',rfl⟩ := mem_image.mp hy
        obtain ⟨z,hz',rfl⟩ := mem_image.mp hz
        obtain ⟨hx,he₁⟩ := spec hx'
        obtain ⟨hy,he₂⟩ := spec hy'
        obtain ⟨hz,he₃⟩ := spec hz'
        apply congrArg g
        apply hs.three x hx y hy z hz
        unfold g at h
        omega
    rw [← card_image_of_injOn hi]
    apply (main_segment L).transfer hc
    intro x hx
    obtain ⟨x,hx',rfl⟩ := mem_image.mp hx
    have := hb x (spec hx').1
    unfold g
    omega
  have h := sum_le_sum bound
  rw [sum_add_distrib,sum_const,card_range,smul_eq_mul,sum_const,card_range,smul_eq_mul] at h
  have hr : s.card = ∑ i ∈ range 3, (R i).card :=
    card_eq_sum_card_fiberwise (f := fun x => x%3) (fun x _ => mem_range.mpr (Nat.mod_lt _ (by decide)))
  omega

end
end RainbowFour
