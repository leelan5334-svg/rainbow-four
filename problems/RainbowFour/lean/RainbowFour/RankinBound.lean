import RainbowFour.RankinDyadic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Pass from a dyadic counting inequality to a bound for every interval,
with a single constant uniform in N and in all patterns in the given family. -/

noncomputable section
namespace RainbowFour.Rankin
open Finset Real

variable {N h a C : ℕ}

lemma dimension (hN : 1 < N) (hh : 0 < h) :
    ∃ t : ℕ, 0 < t ∧ N ≤ 2^(t^h) ∧
      (t : ℝ) ≤ 2 * ((log N)^(h:ℝ)⁻¹ / (log 2)^(h:ℝ)⁻¹) := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hp := h2.trans_le (log_le_log (by norm_num) hn)
  let x := log N / log 2
  let y := x^(h:ℝ)⁻¹
  have hx : 1 ≤ x := (one_le_div h2).mpr (log_le_log (by norm_num) hn)
  have hy : 1 ≤ y := one_le_rpow hx (by positivity)
  have hpos := zero_lt_one.trans_le hy
  refine ⟨⌈y⌉₊,Nat.ceil_pos.mpr hpos,?_,?_⟩
  · have hb : x ≤ (⌈y⌉₊ : ℝ)^h := by
      have he : y^h = x := rpow_inv_natCast_pow (zero_le_one.trans hx) hh.ne'
      exact he.symm.le.trans (pow_le_pow_left₀ hpos.le (Nat.le_ceil _) _)
    have hl : log N ≤ log ((2:ℝ)^(⌈y⌉₊^h)) := by
      rw [log_pow,Nat.cast_pow]
      exact (div_le_iff₀ h2).mp hb
    have hle := (log_le_log_iff (by positivity) (by positivity)).mp hl
    exact_mod_cast hle
  · rw [← div_rpow hp.le h2.le]
    change (⌈y⌉₊ : ℝ) ≤ 2*y
    linarith only [hy,Nat.ceil_lt_add_one hpos.le]

def loss (C h : ℕ) : ℝ := 2 * ((C:ℝ)+1) * log 2 / (log 2)^(h:ℝ)⁻¹

lemma loss_pos (C h : ℕ) : 0 < loss C h := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  unfold loss
  positivity

lemma numerical {t : ℕ} (hN : 1 < N)
    (ht : (t : ℝ) ≤ 2 * ((log N)^(h:ℝ)⁻¹ / (log 2)^(h:ℝ)⁻¹))
    (ha : N ≤ a * 2^(C*t)) :
    (N:ℝ) * exp (-(loss C h * (log N)^(h:ℝ)⁻¹)) ≤ a := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hb : (N:ℝ) ≤ a * (2:ℝ)^(C*t) := by exact_mod_cast ha
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  apply hb.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have he : (2:ℝ)^(C*t) = exp (((C:ℝ)*t)*log 2) := by
    rw [← Nat.cast_mul,exp_nat_mul,exp_log (by norm_num : (0:ℝ) < 2)]
  rw [he,exp_le_exp]
  have hpos : 0 < log N := log_pos (by exact_mod_cast hN)
  calc
    _ ≤ (((C:ℝ)+1) * (t:ℝ)) * log 2 := by gcongr; linarith
    _ ≤ (((C:ℝ)+1) * (2 * ((log N)^(h:ℝ)⁻¹ / (log 2)^(h:ℝ)⁻¹))) * log 2 := by gcongr
    _ = _ := by unfold loss; ring

/-- Rankin's exponent for simultaneous avoidance on arbitrary rational
index sets. No injectivity condition is put on the list of values. -/
theorem polynomial (j d : ℕ) (F : Family) (h : ∀ I ∈ F, 2^j*d < I.card) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 0 < N →
      ∃ S ⊆ range N, Flat F d S ∧
        (N:ℝ) * exp (-(c * (log N)^((↑(j+1:ℕ) : ℝ)⁻¹))) ≤ S.card := by
  obtain ⟨C,hC⟩ := dyadic j d F h
  refine ⟨loss C (j+1),loss_pos _ _,?_⟩
  intro N hn
  by_cases hN : 1 < N
  · obtain ⟨t,ht,hb,hu⟩ := dimension hN (Nat.succ_pos j)
    obtain ⟨S,hs,hS,ha⟩ := hC t ht N hn hb
    exact ⟨S,hs,hS,numerical hN hu ha⟩
  have hf (I) (hi : I ∈ F) : d < I.card :=
    (Nat.le_mul_of_pos_left d (by positivity : 0 < 2^j)).trans_lt (h I hi)
  refine ⟨{0},singleton_subset_iff.mpr (mem_range.mpr hn),singleton_flat hf,?_⟩
  have he : (↑(j+1:ℕ) : ℝ)⁻¹ ≠ 0 := by positivity
  rw [show N = 1 by omega, Nat.cast_one, log_one,zero_rpow he]
  simp

end RainbowFour.Rankin
