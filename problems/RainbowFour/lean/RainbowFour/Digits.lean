import RainbowFour.Core
import Mathlib.Combinatorics.Additive.AP.Three.Behrend

/-! A no-carry encoding for BOTH types of punctured four-term progressions.
The usual two-summand digit condition by itself would not suffice. -/

namespace RainbowFour
open Finset
variable {n d B k q : ℕ}

def encoded (B : ℕ) (F : Finset (Fin n → ℕ)) := F.image (Behrend.map B)

theorem encoded_card {F : Finset (Fin n → ℕ)}
    (digits : ∀ x ∈ F, ∀ i, x i < B) : (encoded B F).card = F.card :=
  card_image_of_injOn (Behrend.map_injOn.mono (fun x hx => digits x hx))

theorem map_fits {x : Fin n → ℕ} (digits : ∀ i, q * x i + 1 ≤ B) :
    q * Behrend.map B x + 1 ≤ B^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Behrend.map_succ',pow_succ]
    have h := ih (x := x ∘ Fin.succ) (fun i => digits i.succ)
    calc
      _ = q * x 0 + 1 + (q * Behrend.map B (x ∘ Fin.succ)) * B := by ring
      _ ≤ B + (q * Behrend.map B (x ∘ Fin.succ)) * B := Nat.add_le_add_right (digits _) _
      _ = (q * Behrend.map B (x ∘ Fin.succ) + 1) * B := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ h

theorem encoded_fits {F : Finset (Fin n → ℕ)}
    (digits : ∀ x ∈ F, ∀ i, q * x i + 1 ≤ B) :
    ∀ a ∈ encoded B F, q * a + 1 ≤ B^n := by
  intro a ha
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  exact map_fits (digits x hx)

theorem encoded_clean {F : Finset (Fin n → ℕ)}
    (digits : ∀ x ∈ F, ∀ i, 3*x i < B)
    (rigid : ∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ F, ∀ m : ℕ, m = 1 ∨ m = 2 →
      (∀ i, x i + m*y i = (m+1)*z i) → x = z) : Clean (encoded B F) := by
  constructor
  · intro a ha b hb c hc he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hc
    have eq : x+y = z+z := by
      apply Behrend.map_injOn (d := B)
      · intro i
        simp only [Pi.add_apply]
        have := digits x hx i
        have := digits y hy i
        omega
      · intro i
        simp only [Pi.add_apply]
        have := digits z hz i
        omega
      · rw [map_add,map_add]
        omega
    apply congrArg (Behrend.map B)
    apply rigid x hx y hy z hz 1 (Or.inl rfl)
    intro i
    have := congrFun eq i
    simp only [Pi.add_apply] at this
    omega
  · intro a ha b hb c hc he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hc
    have eq : x+y+y = z+z+z := by
      apply Behrend.map_injOn (d := B)
      · intro i
        simp only [Pi.add_apply]
        have := digits x hx i
        have := digits y hy i
        omega
      · intro i
        simp only [Pi.add_apply]
        have := digits z hz i
        omega
      · simp only [map_add]
        omega
    apply congrArg (Behrend.map B)
    apply rigid x hx y hy z hz 2 (Or.inr rfl)
    intro i
    have := congrFun eq i
    simp only [Pi.add_apply] at this
    omega

/-- Binary digits in base four give 2^n singleton colours at depths
1 + 3 times an encoded digit string. -/
def binary (n : ℕ) := encoded 4 (Behrend.box n 2)

theorem binary_card (n : ℕ) : (binary n).card = 2^n := by
  unfold binary
  rw [encoded_card,Behrend.card_box]
  intro x hx i
  have := Behrend.mem_box.mp hx i
  omega

theorem binary_fits (n : ℕ) : ∀ a ∈ binary n, 3*a+1 ≤ 4^n := by
  apply encoded_fits
  intro x hx i
  have := Behrend.mem_box.mp hx i
  omega

theorem binary_clean (n : ℕ) : Clean (binary n) := by
  apply encoded_clean
  · intro x hx i
    have := Behrend.mem_box.mp hx i
    omega
  · intro x hx y hy z hz m hm he
    funext i
    have := Behrend.mem_box.mp hx i
    have := Behrend.mem_box.mp hy i
    have := Behrend.mem_box.mp hz i
    specialize he i
    rcases hm with rfl|rfl <;> omega

/-- Strict convexity in one coordinate, with arbitrary positive integral weights. -/
private theorem strict_weight {a b c m : ℕ} (he : a + m*b = (m+1)*c) (hne : a ≠ c) :
    (m+1)*c^2 < a^2 + m*b^2 := by
  zify at he hne ⊢
  have h₁ := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have h₂ := mul_nonneg (Int.natCast_nonneg m) (sq_nonneg ((b : ℤ) - c))
  nlinarith only [h₁,h₂,congrArg (fun r : ℤ => 2*(c : ℤ)*r) he]

theorem sphere_rigid {x y z : Fin n → ℕ}
    (hx : x ∈ Behrend.sphere n d k) (hy : y ∈ Behrend.sphere n d k)
    (hz : z ∈ Behrend.sphere n d k) {m : ℕ} (hm : 0 < m)
    (he : ∀ i, x i + m*y i = (m+1)*z i) : x = z := by
  by_contra h
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  have hle : ∀ j ∈ (univ : Finset (Fin n)), (m+1)*z j^2 ≤ x j^2 + m*y j^2 := by
    intro j _
    by_cases hj : x j = z j
    · have h' := he j
      rw [hj,add_mul,one_mul] at h'
      have hb := Nat.eq_of_mul_eq_mul_left hm (show m*y j = m*z j by omega)
      rw [hj,hb]
      exact le_of_eq (by ring)
    · exact (strict_weight (he j) hj).le
  have hlt := sum_lt_sum hle ⟨i,mem_univ i,strict_weight (he i) hi⟩
  have sx := (mem_filter.mp hx).2
  have sy := (mem_filter.mp hy).2
  have sz := (mem_filter.mp hz).2
  rw [sum_add_distrib,← mul_sum,← mul_sum,sx,sy,sz] at hlt
  nlinarith

theorem sphere_clean (n d k B : ℕ) (h : ∀ u < d, 3*u < B) :
    Clean (encoded B (Behrend.sphere n d k)) := by
  apply encoded_clean
  · intro x hx i
    exact h _ (Behrend.mem_box.mp (Behrend.sphere_subset_box hx) i)
  · intro x hx y hy z hz m hm he
    exact sphere_rigid hx hy hz (by omega : 0 < m) he

/-- At base 2d-1 the unmodified sphere can contain a punctured four-AP.
Here 11, 27, 35 lie in the layer of squared norm 5 for d = 3. -/
theorem carry_example : ¬ Clean (encoded 5 (Behrend.sphere 3 3 5)) := by
  let x : Fin 3 → ℕ := ![1,2,0]
  let y : Fin 3 → ℕ := ![0,2,1]
  let z : Fin 3 → ℕ := ![2,0,1]
  have hx : 11 ∈ encoded 5 (Behrend.sphere 3 3 5) := by
    refine mem_image.mpr ⟨x,?_,?_⟩
    · rw [Behrend.sphere,mem_filter,Behrend.mem_box]
      constructor
      · intro i; fin_cases i <;> decide
      · decide
    · decide
  have hy : 35 ∈ encoded 5 (Behrend.sphere 3 3 5) := by
    refine mem_image.mpr ⟨y,?_,?_⟩
    · rw [Behrend.sphere,mem_filter,Behrend.mem_box]
      constructor
      · intro i; fin_cases i <;> decide
      · decide
    · decide
  have hz : 27 ∈ encoded 5 (Behrend.sphere 3 3 5) := by
    refine mem_image.mpr ⟨z,?_,?_⟩
    · rw [Behrend.sphere,mem_filter,Behrend.mem_box]
      constructor
      · intro i; fin_cases i <;> decide
      · decide
    · decide
  intro hc
  have := hc.three _ hx _ hy _ hz (by decide)
  omega

end RainbowFour
