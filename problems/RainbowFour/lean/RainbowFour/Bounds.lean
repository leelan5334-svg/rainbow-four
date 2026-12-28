import RainbowFour.Metric
import RainbowFour.Digits

/-! Explicit, unconditional finite and asymptotic lower bounds. -/

namespace RainbowFour
open Real Filter SimpleGraph
variable {L D n d B : ℕ}

theorem elementary (h : 4^n ≤ L) : 2^n + 2 ≤ a L := by
  have hl := (main_segment L).transfer (binary_clean n)
    (fun x hx => (binary_fits n x hx).trans h)
  rw [binary_card] at hl
  exact hl

theorem diverges : Tendsto a atTop atTop := by
  refine tendsto_atTop.2 fun b => eventually_atTop.2 ⟨4^b, fun L h => ?_⟩
  exact (Nat.lt_two_pow_self (n := b)).le.trans ((Nat.le_add_right _ _).trans (elementary h))

/-- A finite-parameter sphere bound, with base and number of digits free. -/
theorem Segment.sphere_bound {V : Type*} [Fintype V] {H : SimpleGraph V} {p : ℕ → V}
    (seg : Segment H p L D) (hd : 0 < d) (hn : 2 ≤ n) (hl : B^n ≤ L)
    (h₁ : ∀ u < d, 3*u < B) (h₂ : ∀ u < d, (2*D+1)*u+1 ≤ B) :
    (d : ℝ)^(n-2) / n + 2 ≤ aw H := by
  obtain ⟨k,hk⟩ := Behrend.exists_large_sphere n d
  have hc := sphere_clean n d k B h₁
  have hit := seg.transfer hc (fun x hx =>
    (encoded_fits (B := B) (F := Behrend.sphere n d k) (q := 2*D+1)
      (fun y hy i => h₂ _ (Behrend.mem_box.mp (Behrend.sphere_subset_box hy) i)) x hx).trans hl)
  rw [encoded_card (fun x hx i => by
    have := h₁ _ (Behrend.mem_box.mp (Behrend.sphere_subset_box hx) i)
    omega)] at hit
  have hreal : ((Behrend.sphere n d k).card : ℝ) + 2 ≤ aw H := by exact_mod_cast hit
  refine le_trans (add_le_add_left ?_ _) hreal
  convert hk using 1
  rw [Nat.cast_mul,Nat.cast_pow,mul_comm (n : ℝ),← div_div,pow_sub₀ _ _ hn,
    ← div_eq_mul_inv,Nat.cast_pow]
  exact_mod_cast hd.ne'

private theorem choose_digits {r : ℕ} (hr : 0 < r) (hD : 1 ≤ D) :
    ∃ d : ℕ, 0 < d ∧ r ≤ (D+1)*d ∧
      (∀ u < d, 3*u < 2*r-1) ∧ (∀ u < d, (2*D+1)*u+1 ≤ 2*r-1) := by
  let d := (r-1)/(D+1) + 1
  have ha : r ≤ (D+1)*d := by
    have ht := Nat.div_add_mod (r-1) (D+1)
    have hm := Nat.mod_lt (r-1) (show 0 < D+1 by omega)
    unfold d
    rw [Nat.mul_add,mul_one]
    omega
  have hb (u : ℕ) (hu : u < d) : (D+1)*u ≤ r-1 := by
    exact (Nat.mul_le_mul_left (D+1) (Nat.le_of_lt_succ hu)).trans (Nat.mul_div_le _ _)
  refine ⟨d,Nat.succ_pos _,ha,?_,?_⟩
  · intro u hu
    nlinarith [hb u hu,Nat.sub_add_cancel hr,Nat.sub_add_cancel (show 1 ≤ 2*r by omega)]
  · intro u hu
    nlinarith [hb u hu,Nat.sub_add_cancel hr,Nat.sub_add_cancel (show 1 ≤ 2*r by omega)]

/-- Logarithmic estimate for the size of the chosen sphere. -/
private theorem optimize {N : ℕ} (hN : 4096 ≤ N) (hd : 0 < d)
    (hc : Behrend.dValue N ≤ (D+1)*d) :
    (N : ℝ) * exp (-(4 + log (D+1 : ℝ)) * √(log N)) ≤
      (d : ℝ) ^ (Behrend.nValue N - 2) / Behrend.nValue N := by
  let m := Behrend.nValue N
  let s := √(log N)
  have hN' : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hm₀ : 3 ≤ m := Behrend.three_le_nValue (by omega)
  have hm : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm₂ : (2 : ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
  have hD' : 0 < (D+1 : ℝ) := by positivity
  have hs : 0 ≤ s := sqrt_nonneg _
  have hsm : s ≤ m := Nat.le_ceil _
  have hms : (m : ℝ) < s + 1 := Nat.ceil_lt_add_one hs
  have hlog : 0 ≤ log (D+1 : ℝ) := log_nonneg (by simp)
  have hroot : log N / (m : ℝ) ≤ s := by
    rw [div_le_iff₀ hm]
    calc
      _ = s*s := by rw [← sq,Real.sq_sqrt (log_nonneg (by exact_mod_cast (show 1 ≤ N by omega)))]
      _ ≤ _ := mul_le_mul_of_nonneg_left hsm hs
  have hsize : log N / (m : ℝ) - 1 ≤ log (D+1 : ℝ) + log d := by
    have h : (N : ℝ) ^ (m : ℝ)⁻¹ / exp 1 ≤ (D+1 : ℝ) * d :=
      (Behrend.bound hN).le.trans (by exact_mod_cast hc)
    have hh := log_le_log (by positivity) h
    rw [log_div (by positivity) (by positivity), log_rpow hN', log_exp,
      log_mul hD'.ne' hd'.ne',inv_mul_eq_div] at hh
    exact hh
  have hlogm : log m ≤ s := (log_le_sub_one_of_pos hm).trans (by linarith)
  have hfactor := mul_le_mul_of_nonneg_left hsize (sub_nonneg.mpr hm₂)
  have hcost := mul_le_mul_of_nonneg_right
    (show (m : ℝ)-2 ≤ s by linarith) (show 0 ≤ 1 + log (D+1 : ℝ) by linarith)
  have hident : (m : ℝ) * (log N / m) = log N := mul_div_cancel₀ _ hm.ne'
  change _ ≤ (d : ℝ) ^ (m - 2) / m
  rw [← log_le_log_iff (by positivity) (by positivity), log_mul hN'.ne' (by positivity),
    log_exp,log_div (by positivity) hm.ne',log_pow,Nat.cast_sub (show 2 ≤ m by omega),Nat.cast_two]
  change log N + -(4 + log (D+1 : ℝ)) * s ≤ _
  linarith only [hroot,hfactor,hcost,hlogm,hident]

theorem Segment.near_linear {V : Type*} [Fintype V] {H : SimpleGraph V} {p : ℕ → V}
    (seg : Segment H p L D) (hD : 1 ≤ D) :
    (L : ℝ) * exp (-(4 + log (D+1 : ℝ)) * √(log L)) ≤ aw H := by
  by_cases hL : 4096 ≤ L
  · obtain ⟨d,hd,hc,h₁,h₂⟩ := choose_digits (Behrend.dValue_pos (N := L) (by omega)) hD
    have hm : 2 ≤ Behrend.nValue L := (show 2 ≤ 3 by decide).trans (Behrend.three_le_nValue (by omega))
    exact (optimize hL hd hc).trans ((le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 2)).trans
      (seg.sphere_bound hd hm (Behrend.le_N (by omega)) h₁ h₂))
  · have ha : (1 : ℝ) ≤ aw H := by exact_mod_cast (show 1 ≤ aw H from (aw_spec H).1)
    obtain rfl | hpos := Nat.eq_zero_or_pos L
    · simp
    refine le_trans ?_ ((Behrend.lower_bound_le_one hpos (by omega)).trans ha)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    have := log_nonneg (show 1 ≤ (D+1 : ℝ) by simp)
    exact mul_le_mul_of_nonneg_right (by linarith) (sqrt_nonneg _)

theorem lower (L : ℕ) :
    (L : ℝ) * exp (-(4 + log 2) * √(log L)) ≤ a L := by
  have h := (main_segment L).near_linear (by decide)
  norm_num [a] at h ⊢
  exact h

/-- Arbitrary finite connected factor, with an explicit eccentricity bound. -/
theorem product_lower {A B : Type*} [DecidableEq A] [Fintype A] [Fintype B]
    (a₀ : A) (L : ℕ) (G : SimpleGraph B) (hg : G.Connected) (b : B)
    (hD : 1 ≤ D) (bound : ∀ y, G.dist b y ≤ D) :
    (L : ℝ) * exp (-(4 + log (D+1 : ℝ)) * √(log L)) ≤ aw (spider A L □ G) := by
  let _ : Nonempty A := ⟨a₀⟩
  exact ((spider_segment a₀ L).product (spider_connected _ _) hg b bound).near_linear hD

end RainbowFour
