import RainbowFour.Bounds
import RainbowFour.Upper
import RainbowFour.Star
import RainbowFour.Comparison
import RainbowFour.Witness
import RainbowFour.KProduct
import RainbowFour.KSubdivision
import RainbowFour.TorusBound
import RainbowFour.RankinGraph

/-! Unconditional statements about the exact-colouring threshold in the problem. -/

namespace RainbowFour
open Real Filter
open scoped Topology

theorem elementary_all {L : ℕ} (hL : 1 ≤ L) : L < 4 * (a L - 2)^2 := by
  let m := Nat.log 4 L
  have h₁ : 2^m + 2 ≤ a L := elementary (Nat.pow_log_le_self 4 (by omega))
  have h₂ : L < 4^(m+1) := Nat.lt_pow_succ_log_self (by decide) L
  calc
    L < 4^(m+1) := h₂
    _ = 4 * (2^m)^2 := by rw [pow_succ,mul_comm,← pow_mul,mul_comm m,pow_mul]; norm_num
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

theorem vanishing_density : Tendsto (fun L => (a L : ℝ) / L) atTop (𝓝 0) :=
  sublinear.tendsto_div_nhds_zero

theorem exponent_one :
    Tendsto (fun L => log (a L) / log (L : ℝ)) atTop (𝓝 1) := by
  have hl : Tendsto (fun L : ℕ => √(log L)) atTop atTop :=
    tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hpos (L : ℕ) : 0 < (a L : ℝ) := by
    exact_mod_cast (show 0 < a L from (aw_spec _).1)
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro y hy
    filter_upwards [eventually_gt_atTop (1 : ℕ),
      hl.eventually (eventually_gt_atTop ((4+log 2)/(1-y)))] with L hL hr
    have hL' : (1 : ℝ) < L := by exact_mod_cast hL
    have hp := log_pos hL'
    have hc : 4 + log 2 < √(log L) * (1-y) := (div_lt_iff₀ (by linarith : 0 < 1-y)).mp hr
    have hh := mul_lt_mul_of_pos_left hc (Real.sqrt_pos.2 hp)
    have hb := log_le_log (by positivity) (lower L)
    rw [log_mul (by positivity) (by positivity), log_exp] at hb
    apply (lt_div_iff₀ hp).mpr
    have hs := Real.sq_sqrt hp.le
    nlinarith only [hb,hh,hs,congrArg (fun x : ℝ => x*y) hs]
  · intro y hy
    filter_upwards [eventually_gt_atTop (1 : ℕ),sublinear.bound (by norm_num : (0 : ℝ) < 1)]
      with L hL hb
    have hL' : (1 : ℝ) < L := by exact_mod_cast hL
    simp only [Real.norm_natCast,one_mul] at hb
    apply lt_of_le_of_lt _ hy
    rw [div_le_iff₀ (log_pos hL'),one_mul]
    exact log_le_log (hpos L) hb

theorem beats_every_smaller_power {α : ℝ} (hα : α < 1) :
    ∀ᶠ L : ℕ in atTop, (L : ℝ)^α < a L := by
  filter_upwards [exponent_one.eventually (lt_mem_nhds hα),eventually_gt_atTop (1 : ℕ)]
    with L h hL
  have hL' : (1 : ℝ) < L := by exact_mod_cast hL
  have hp : 0 < (a L : ℝ) := by exact_mod_cast (show 0 < a L from (aw_spec _).1)
  have hl := zero_lt_one.trans hL'
  rw [← log_lt_log_iff (Real.rpow_pos_of_pos hl _) hp,Real.log_rpow hl]
  exact (lt_div_iff₀ (log_pos hL')).mp h

end RainbowFour
