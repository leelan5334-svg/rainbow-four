import RainbowFour.RankinDigits

/-! A uniform digit budget for arbitrary finite families of finite sets of
rational interpolation nodes. There is no equal-spacing hypothesis. -/

noncomputable section
namespace RainbowFour.Rankin
open Finset Polynomial

abbrev Family := Finset (Finset ℚ)

/-- Repetition among values is allowed. Only constant polynomials may occur. -/
def Flat (F : Family) (d : ℕ) (S : Finset ℕ) : Prop :=
  ∀ I ∈ F, ∀ p : ℚ[X], p.natDegree ≤ d →
    (∀ i ∈ I, ∃ x ∈ S, p.eval i = x) → p.natDegree = 0

def Lifts (I : Finset ℚ) (d B D : ℕ) : Prop :=
  ∀ {m : ℕ} (u : ℚ → Fin m → ℕ) (p : ℚ[X]), p.natDegree ≤ d →
    (∀ i ∈ I, ∀ l, u i l < D) →
    (∀ i ∈ I, p.eval i = (Behrend.map B (u i) : ℚ)) →
    ∃ f : Fin m → ℚ[X], (∀ l, (f l).natDegree ≤ d) ∧
      ∀ i ∈ I, ∀ l, (f l).eval i = u i l

variable {d : ℕ} {I : Finset ℚ}

lemma degree_bound {p : ℚ[X]} (hp : p.natDegree ≤ d) (hI : d < I.card) :
    p.degree < ↑I.card := by
  exact lt_of_le_of_lt (natDegree_le_iff_degree_le.mp hp) (by exact_mod_cast hI)

lemma constant_of_values {p : ℚ[X]} {x : ℚ} (hp : p.natDegree ≤ d)
    (hI : d < I.card) (hx : ∀ i ∈ I, p.eval i = x) : p.natDegree = 0 := by
  have eq : p = C x := eq_of_degrees_lt_of_eval_finset_eq I (degree_bound hp hI)
    (degree_bound (by simp) hI) (fun i hi => (hx i hi).trans eval_C.symm)
  rw [eq,natDegree_C]

theorem singleton_flat {F : Family} (h : ∀ I ∈ F, d < I.card) : Flat F d {0} := by
  intro I hI p hp hx
  apply constant_of_values (x := 0) hp (h I hI)
  intro i hi
  obtain ⟨x,hx',he⟩ := hx i hi
  simpa only [mem_singleton.mp hx', Nat.cast_zero] using he

lemma interpolate_eval (J : Finset ℚ) (v : ℚ → ℕ) (x : ℚ) :
    (Lagrange.interpolate J id (fun i => (v i:ℚ))).eval x =
      ∑ i ∈ J, (v i:ℚ) * (Lagrange.basis J id i).eval x := by
  simp only [Lagrange.interpolate_apply,eval_finsetSum,eval_mul,eval_C]

theorem lift_pattern (hI : d < I.card) :
    ∃ K : ℕ, ∀ {B D : ℕ}, 0 < D → K*D ≤ B → Lifts I d B D := by
  obtain ⟨J,hJ,hc⟩ := exists_subset_card_eq (show d + 1 ≤ I.card from hI)
  choose K hK using fun x : ℚ =>
    relation_lift J (fun i => (Lagrange.basis J id i).eval x)
  refine ⟨I.sup K,?_⟩
  intro B D hD hB m u p hp hu he
  let f := fun l : Fin m => Lagrange.interpolate J id (fun i => (u i l : ℚ))
  refine ⟨f,?_,?_⟩
  · intro l
    apply natDegree_le_iff_degree_le.mpr
    have hl := Lagrange.degree_interpolate_le (fun i => (u i l : ℚ))
      (Set.injOn_id _ : Set.InjOn id (J : Set ℚ))
    simpa only [hc,Nat.add_sub_cancel] using hl
  intro x hx l
  have hsub := fun i (hi : i ∈ J) => hu i (hJ hi)
  have heq : p = Lagrange.interpolate J id (fun i => (Behrend.map B (u i) : ℚ)) :=
    Lagrange.eq_interpolate_of_eval_eq _ (Set.injOn_id _) (degree_bound hp (by omega))
      (fun i hi => he i (hJ hi))
  have henc : (Behrend.map B (u x) : ℚ) =
      ∑ i ∈ J, (Behrend.map B (u i) : ℚ) * (Lagrange.basis J id i).eval x := by
    rw [← he x hx,heq]
    exact interpolate_eval J _ x
  have hb := (Nat.mul_le_mul_right D (le_sup (f := K) hx)).trans hB
  exact (interpolate_eval J (fun i => u i l) x).trans
    (hK x hD hb u (u x) hsub (hu x hx) henc l).symm

/-- A single power of two works for a whole family and all box sizes. -/
theorem lift_family {F : Family} (h : ∀ I ∈ F, d < I.card) :
    ∃ k : ℕ, ∀ {D : ℕ}, 0 < D → ∀ I ∈ F, Lifts I d (2^k*D) D := by
  choose! K hK using fun I (hi : I ∈ F) => lift_pattern (h I hi)
  refine ⟨Nat.clog 2 (F.sup K),?_⟩
  intro D hD I hi
  exact hK I hi hD (Nat.mul_le_mul_right D
    ((le_sup (f := K) hi).trans (Nat.le_pow_clog (by decide) _)))

end RainbowFour.Rankin
