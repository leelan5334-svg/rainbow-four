import RainbowFour.Digits
import Mathlib.LinearAlgebra.Lagrange

/-! Integer encodings preserve any fixed rational linear relation, provided
the alphabet is a sufficiently small fraction of the base. Positive and
negative coefficients are treated separately before using injectivity. -/

noncomputable section
namespace RainbowFour.Rankin
open Finset Polynomial

lemma clear_denominators (J : Finset ℚ) (c : ℚ → ℚ) :
    ∃ b : ℕ, 0 < b ∧ ∃ A H : ℚ → ℕ,
      ∀ i ∈ J, b * c i = (A i : ℚ) - H i := by
  let b := ∏ i ∈ J, (c i).den
  have hb : 0 < b := Finset.prod_pos fun i _ => (c i).den_pos
  let z := fun i => (c i).num * (↑(b / (c i).den) : ℤ)
  refine ⟨b,hb,fun i => (z i).toNat,fun i => (-(z i)).toNat,?_⟩
  intro i hi
  have he : ((z i).toNat : ℚ) - (-(z i)).toNat = z i := by
    exact_mod_cast Int.toNat_sub_toNat_neg (z i)
  rw [he]
  have hd : (c i).den ∣ b := dvd_prod_of_mem (fun v => (c v).den) hi
  have hb' : (b : ℚ) = ((c i).den : ℚ) * ↑(b / (c i).den) := by
    exact_mod_cast (Nat.mul_div_cancel' hd).symm
  simp only [z,Int.cast_mul,Int.cast_natCast]
  calc
    _ = (↑(c i).den * c i) * (↑(b / (c i).den) : ℚ) := by rw [hb']; ring
    _ = _ := by rw [Rat.den_mul_eq_num]

lemma clear_equation {J : Finset ℚ} {c : ℚ → ℚ} {b : ℕ} {A H : ℚ → ℕ}
    (hb : 0 < b) (he : ∀ i ∈ J, b * c i = (A i : ℚ) - H i)
    (v : ℚ → ℕ) (x : ℕ) :
    ((x:ℚ) = ∑ i ∈ J, (v i : ℚ) * c i) ↔
    b*x + ∑ i ∈ J, H i * v i = ∑ i ∈ J, A i * v i := by
  have h (i : ℚ) (hi : i ∈ J) :
      (b:ℚ) * (v i * c i) = (A i : ℚ) * v i - H i * (v i : ℚ) := by
    rw [← sub_mul, ← he i hi]
    ring
  rw [← mul_right_inj' (show (b:ℚ) ≠ 0 by positivity),Finset.mul_sum,
    sum_congr rfl h, sum_sub_distrib, eq_sub_iff_add_eq]
  norm_cast

private lemma scale_nat (a x : ℕ) : a • x = a*x := by rw [nsmul_eq_mul,Nat.cast_id]

lemma vector_sum_bound {m D : ℕ} {J : Finset ℚ} {u : ℚ → Fin m → ℕ}
    (hu : ∀ i ∈ J, ∀ l, u i l < D) (A : ℚ → ℕ) (l : Fin m) :
    (∑ i ∈ J, A i • u i) l ≤ (∑ i ∈ J, A i) * D := by
  simp only [Finset.sum_apply,Pi.smul_apply,scale_nat,Finset.sum_mul]
  exact sum_le_sum fun i hi => Nat.mul_le_mul_left (A i) (hu i hi l).le

/-- A base-independent loss K suffices in all dimensions and all alphabets. -/
theorem relation_lift (J : Finset ℚ) (c : ℚ → ℚ) :
    ∃ K : ℕ, ∀ {m B D : ℕ}, 0 < D → K*D ≤ B →
      ∀ (u : ℚ → Fin m → ℕ) (x : Fin m → ℕ),
        (∀ i ∈ J, ∀ l, u i l < D) → (∀ l, x l < D) →
        ((Behrend.map B x : ℚ) = ∑ i ∈ J, (Behrend.map B (u i) : ℚ) * c i) →
        ∀ l, (x l : ℚ) = ∑ i ∈ J, (u i l : ℚ) * c i := by
  obtain ⟨b,hb,A,H,he⟩ := clear_denominators J c
  refine ⟨b + (∑ i ∈ J, H i) + (∑ i ∈ J, A i) + 1,?_⟩
  intro m B D hD hB u x hu hx hv l
  simp only [add_mul,one_mul] at hB
  have hw := (clear_equation hb he (fun i => Behrend.map B (u i)) (Behrend.map B x)).mp hv
  have hvv : b • x + (∑ i ∈ J, H i • u i) = ∑ i ∈ J, A i • u i := by
    apply Behrend.map_injOn (d := B)
    · intro j
      simp only [Pi.add_apply,Pi.smul_apply,scale_nat]
      have := vector_sum_bound hu H j
      have := Nat.mul_le_mul_left b (hx j).le
      omega
    · intro j
      have := vector_sum_bound hu A j
      omega
    · simpa only [map_add,map_sum,map_nsmul,scale_nat] using hw
  apply (clear_equation hb he (fun i => u i l) (x l)).mpr
  simpa only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,scale_nat] using congrFun hvv l

end RainbowFour.Rankin
