import RainbowFour.RankinInterpolation

/-! Summing squares doubles the largest positive degree, even after translation.
This transfers the absence of polynomial patterns from radii to encodings. -/

noncomputable section
namespace RainbowFour.Rankin
open Finset Polynomial

variable {m d M t B D : ℕ} {F : Family} {R : Finset ℕ}

/-- A translated sum of squares of one-variable polynomials. -/
def radial (f : Fin m → ℚ[X]) (a : ℚ) := (∑ l, f l ^ 2) + C a

theorem radial_degree {f : Fin m → ℚ[X]} (hf : ∀ l, (f l).natDegree ≤ d) (a : ℚ) :
    (radial f a).natDegree ≤ 2*d := by
  apply natDegree_add_le_of_degree_le _ (by simp)
  exact natDegree_sum_le_of_forall_le _ _ fun l _ =>
    natDegree_pow_le.trans (Nat.mul_le_mul_left 2 (hf l))

theorem radial_constant {f : Fin m → ℚ[X]} {a : ℚ}
    (h : (radial f a).natDegree = 0) : ∀ l, (f l).natDegree = 0 := by
  intro l
  let e := univ.sup (fun j => (f j).natDegree)
  have ub (j : Fin m) : (f j).natDegree ≤ e :=
    le_sup (f := fun i => (f i).natDegree) (mem_univ j)
  by_contra hl
  have he : 0 < e := (Nat.pos_of_ne_zero hl).trans_le (ub l)
  obtain ⟨k,_,hk⟩ := exists_mem_eq_sup univ ⟨l,mem_univ _⟩ (fun i => (f i).natDegree)
  change e = (f k).natDegree at hk
  have nz : f k ≠ 0 := by
    intro hzero
    rw [hzero,natDegree_zero] at hk
    exact he.ne' hk
  have htop : 0 < ∑ j, (f j).coeff e ^ 2 := by
    refine sum_pos' (fun j _ => sq_nonneg _) ⟨k,mem_univ k,?_⟩
    rw [hk,coeff_natDegree]
    exact sq_pos_of_ne_zero (leadingCoeff_ne_zero.mpr nz)
  have hz := coeff_eq_zero_of_natDegree_lt (p := radial f a) (n := e+e) (by omega)
  rw [radial,coeff_add,coeff_C_of_ne_zero (by omega),add_zero,finsetSum_coeff] at hz
  have hc (j : Fin m) : (f j ^ 2).coeff (e+e) = (f j).coeff e ^ 2 := by
    rw [sq,sq,coeff_mul_add_eq_of_natDegree_le (ub j) (ub j)]
  simp_rw [hc] at hz
  exact htop.ne' hz

def weight (x : Fin m → ℕ) : ℕ := ∑ l, x l ^ 2

lemma radial_eval {f : Fin m → ℚ[X]} {i : ℚ} {x : Fin m → ℕ} {y : ℕ}
    (hf : ∀ l, (f l).eval i = x l) (hy : weight x + M = t + y) :
    (radial f (M - (t:ℚ))).eval i = y := by
  have he : (weight x : ℚ) + M = t + (y:ℚ) := by exact_mod_cast hy
  simp only [weight,Nat.cast_sum,Nat.cast_pow] at he
  simp only [radial,eval_add,eval_finsetSum,eval_pow,hf,eval_C]
  linarith only [he]

theorem flat_from_radii (hF : ∀ I ∈ F, d < I.card)
    (hlift : ∀ I ∈ F, Lifts I d B D) (hR : Flat F (2*d) R)
    {V : Finset (Fin m → ℕ)} (digits : ∀ x ∈ V, ∀ l, x l < D)
    (shell : ∀ x ∈ V, ∃ y ∈ R, weight x + M = t + y) :
    Flat F d (encoded B V) := by
  intro I hi p hp hm
  have pick (i : ℚ) (h : i ∈ I) :
      ∃ x ∈ V, p.eval i = (Behrend.map B x : ℚ) := by
    obtain ⟨n,hn,he⟩ := hm i h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
    exact ⟨x,hx,he⟩
  choose! u hu he using pick
  obtain ⟨f,hf,hv⟩ := hlift I hi u p hp (fun i h => digits _ (hu i h)) he
  have hz : (radial f (M - (t:ℚ))).natDegree = 0 := by
    apply hR I hi _ (radial_degree hf _)
    intro i h
    obtain ⟨y,hy,hw⟩ := shell _ (hu i h)
    exact ⟨y,hy,radial_eval (hv i h) hw⟩
  obtain ⟨i,hi'⟩ := card_pos.mp (Nat.zero_le d |>.trans_lt (hF I hi))
  apply constant_of_values hp (hF I hi) (x := p.eval i)
  intro j hj
  have heq : u j = u i := by
    funext l
    have huj := hv j hj l
    have hui := hv i hi' l
    rw [eq_C_of_natDegree_eq_zero (radial_constant hz l),eval_C] at huj hui
    exact_mod_cast huj.symm.trans hui
  rw [he j hj,he i hi',heq]

end RainbowFour.Rankin
