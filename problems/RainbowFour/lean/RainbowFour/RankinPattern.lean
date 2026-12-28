import RainbowFour.RankinBound
import RainbowFour.KBound

/-! Rankin avoidance for k-term arithmetic progressions with any one
point deleted. Neither the sign nor the location of that point is tested. -/

noncomputable section
namespace RainbowFour.Rankin
open Finset Polynomial Real General

variable {k j N : ℕ} {S : Finset ℕ}

def nodes (k j : ℕ) : Finset ℚ := ((range k).erase j).image Nat.cast

def patterns (k : ℕ) : Family := (range k).image (nodes k)

lemma nodes_card (hj : j < k) : (nodes k j).card = k-1 := by
  rw [nodes,card_image_of_injective _ Nat.cast_injective,card_erase_of_mem (mem_range.mpr hj),
    card_range]

lemma avoid_punctured (h : Flat (patterns k) 1 S) : ¬ Punctured k S := by
  rintro ⟨a,d,hd,j,hj,hit⟩
  let p : ℚ[X] := C (d:ℚ) * Polynomial.X + C (a:ℚ)
  have hp : p.natDegree = 1 := natDegree_linear (by exact_mod_cast hd)
  have hz : p.natDegree = 0 := by
    apply h (nodes k j) (mem_image.mpr ⟨j,mem_range.mpr hj,rfl⟩) p hp.le
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨hne,hb⟩ := mem_erase.mp hi
    obtain ⟨n,hn,he⟩ := hit i (mem_range.mp hb) hne
    refine ⟨n,hn,?_⟩
    have he' : (n:ℚ) = (a:ℚ) + (i:ℚ)*d := by unfold term at he; exact_mod_cast he
    simp only [p,eval_add,eval_mul,eval_C,eval_X,he']
    ring
  omega

/-- The exponent is 1/2 for k=4,5, then 1/3 for k=6,...,9, etc. -/
def exponent (k : ℕ) : ℝ := (↑(Nat.clog 2 (k-1)) : ℝ)⁻¹

def target (k : ℕ) (c : ℝ) (N : ℕ) : ℝ :=
  (N:ℝ) * exp (-(c * (log N)^(exponent k)))

lemma exponent_pos (hk : 3 ≤ k) : 0 < exponent k := by
  have : 0 < Nat.clog 2 (k-1) := Nat.clog_pos (by decide) (by omega)
  unfold exponent
  positivity

theorem punctured_bound (hk : 3 ≤ k) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 0 < N → target k c N ≤ Bk k N := by
  let h := Nat.clog 2 (k-1)
  have hh : 0 < h := Nat.clog_pos (by decide) (by omega)
  have cond (I) (hi : I ∈ patterns k) : 2^(h-1)*1 < I.card := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    rw [nodes_card (mem_range.mp hj),mul_one]
    exact Nat.pow_lt_of_lt_clog (show h-1 < h by omega)
  obtain ⟨c,hc,hs⟩ := polynomial (h-1) 1 (patterns k) cond
  refine ⟨c,hc,?_⟩
  intro N hN
  obtain ⟨S,hS,hf,hcard⟩ := hs N hN
  rw [Nat.sub_add_cancel hh] at hcard
  have hle := le_Bk (n := N) (avoid_punctured hf) (fun x hx => mem_range.mp (hS hx))
  exact hcard.trans (by exact_mod_cast hle)

theorem interval_bound (hk : 4 ≤ k) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 0 < N → target k c N ≤ Wk k N := by
  obtain ⟨c,hc,h⟩ := punctured_bound (k := k) (by omega)
  exact ⟨c,hc,fun N hn => (h N hn).trans (by exact_mod_cast (comparison_all hk N).1)⟩

end RainbowFour.Rankin
