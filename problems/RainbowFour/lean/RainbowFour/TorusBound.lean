import RainbowFour.TorusShell
import RainbowFour.Bounds

/-! End-to-end lower bounds. All logarithms are natural. -/
noncomputable section
namespace RainbowFour.Torus
open Real Finset Profile

def theta : ℝ := log (2500/971)
def coefficient : ℝ := 2 * √(2*theta)
def target (N : ℕ) : ℝ :=
  (1 + √(log N)) * N * exp (-coefficient * √(log N))

lemma theta_pos : 0 < theta := log_pos (by norm_num)

lemma theta_upper : theta < 946/1000 := by
  have he := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 946/1000 by norm_num) 9
  apply (Real.log_lt_iff_lt_exp (by norm_num : (0:ℝ)<2500/971)).mpr
  apply lt_of_lt_of_le _ he
  norm_num [Finset.sum_range_succ,Nat.factorial]

theorem coefficient_lt : coefficient < 2751/1000 := by
  have hs := Real.sq_sqrt (show 0 ≤ 2*theta by linarith [theta_pos])
  unfold coefficient
  nlinarith only [hs,theta_upper]

lemma rate_exp : rate = exp (-theta) := by
  rw [exp_neg,theta,exp_log (show (0:ℝ)<2500/971 by norm_num)]
  norm_num [rate]

lemma exp_pow (x : ℝ) (n : ℕ) : exp x ^ n = exp ((n:ℝ)*x) := (exp_nat_mul x n).symm

lemma root_identity {x : ℝ} (hx : 0 ≤ x) :
    let s := √(2*x/theta)
    theta*s^2 = 2*x ∧ √x ≤ s ∧ coefficient*√x = 2*theta*s := by
  let s := √(2*x/theta)
  have hp := theta_pos
  have hs : theta*s^2 = 2*x := by
    unfold s
    rw [Real.sq_sqrt (by positivity),mul_div_cancel₀ _ hp.ne']
  refine ⟨hs,?_,?_⟩
  · apply Real.sqrt_le_sqrt
    rw [le_div_iff₀ hp]
    exact (mul_comm x theta).le.trans
      (mul_le_mul_of_nonneg_right (by linarith [theta_upper]) hx)
  · change coefficient * √x = 2*theta*s
    unfold coefficient
    rw [mul_assoc, mul_assoc,← Real.sqrt_mul (by positivity : 0 ≤ 2*theta)]
    congr 1
    have hh : 2*theta*x = (theta*s)^2 := by
      linarith only [congrArg (fun v : ℝ => theta*v) hs]
    rw [hh,Real.sqrt_sq (by unfold s; positivity)]

def outer (d : ℕ) := 4*d*loss d*exp (theta*d)

theorem optimized {d N : ℕ} (hd : 0 < d) (hr : Rich d) (hn : 1 ≤ N) :
    target N ≤ outer d*A N := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0:ℝ) < d := by positivity
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hn0 : (0:ℝ) < N := by linarith
  have hp := theta_pos
  have hx := Real.log_nonneg hn'
  let s := √(2*log N/theta)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs : theta*s^2 = 2*log N ∧ √(log N) ≤ s ∧ coefficient*√(log N) = 2*theta*s :=
    root_identity hx
  let m := ⌊s/d⌋₊+1
  have hm : s ≤ ((d*m:ℕ):ℝ) := by
    rw [Nat.cast_mul,mul_comm]
    exact ((div_lt_iff₀ hd0).mp (by
      unfold m
      rw [Nat.cast_add,Nat.cast_one]
      exact Nat.lt_floor_add_one (s/d))).le
  have hm' : ((d*m:ℕ):ℝ) ≤ s+d := by
    unfold m
    rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_add,mul_one]
    have hh := (le_div_iff₀ hd0).mp (Nat.floor_le (show 0 ≤ s/d by positivity))
    linarith
  let r := exp (theta*s/2)
  have hr1 : 1 ≤ r := Real.one_le_exp_iff.mpr (by positivity)
  let b := ⌈r⌉₊
  have hb : r ≤ (b:ℝ) := Nat.le_ceil _
  have hb1 : 1 ≤ b := by exact_mod_cast (hr1.trans hb)
  have hb2 : (b:ℝ)^2 ≤ 4*exp (theta*s) := by
    have h : (b:ℝ) < r+1 := Nat.ceil_lt_add_one (by linarith)
    have he : r^2 = exp (theta*s) := by
      unfold r
      rw [sq,← exp_add]
      congr 1
      ring
    rw [← he]
    nlinarith
  have hN : N ≤ b^(d*m) := by
    have hm0 : log N ≤ ((d*m:ℕ):ℝ)*(theta*s/2) := by
      linarith only [hs.1,mul_le_mul_of_nonneg_right hm (show 0 ≤ theta*s by positivity)]
    have hl := Real.exp_le_exp.mpr hm0
    rw [Real.exp_log hn0,← exp_pow] at hl
    exact_mod_cast (hl.trans (pow_le_pow_left₀ (by linarith : 0 ≤ r) hb (d*m)))
  have he := finite_bound hd hr hb1 hN
  have hw : 1+√(log N) ≤ (d:ℝ)*(m+1) := by
    rw [Nat.cast_mul] at hm
    linarith only [hm,hs.2.1,hd']
  have hg : exp (-(theta*s+theta*d)) ≤ rate^(d*m) := by
    rw [rate_exp,exp_pow,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left hm' hp.le]
  have h0 : (1+√(log N)) * N * exp (-(theta*s+theta*d)) ≤
      (d:ℝ)*(loss d*(4*exp (theta*s))*A N) := by
    calc
      _ ≤ ((d:ℝ)*(m+1))*N*rate^(d*m) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hw hn0.le) hg (Real.exp_pos _).le (by positivity)
      _ = (d:ℝ)*(((m:ℝ)+1)*N*rate^(d*m)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hb2 (loss_pos d).le) (Nat.cast_nonneg _))) hd0.le
  let t := exp (theta*d-theta*s)
  have ht : 0 ≤ t := (Real.exp_pos _).le
  calc
    target N = (1+√(log N)) * N * exp (-(theta*s+theta*d)) * t := by
      unfold target t
      rw [neg_mul,hs.2.2,mul_assoc ((1+√(log N)) * N),← exp_add]
      congr 2
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h0 ht
    _ = outer d*A N := by
      have e : exp (theta*s)*t = exp (theta*d) := by
        unfold t
        rw [← exp_add]
        congr 1
        ring
      unfold outer
      rw [← e]
      ring

theorem average_bound : ∃ C : ℝ, 0 < C ∧
    ∀ N : ℕ, 1 ≤ N → (1+√(log N))*N*exp (-(2*√(2*log (2500/971)))*√(log N)) ≤ C*A N := by
  obtain ⟨d,hd,hr⟩ := exists_rich
  refine ⟨outer d,?_,fun N hn => optimized hd hr hn⟩
  have h := loss_pos d
  unfold outer
  positivity

theorem graph_bound : ∃ C : ℝ, 0 < C ∧
    ∀ L : ℕ, 1 ≤ L → (1+√(log L))*L*exp (-(2*√(2*log (2500/971)))*√(log L)) ≤ C*a L := by
  obtain ⟨C,hC,h⟩ := average_bound
  refine ⟨3*C,by positivity,?_⟩
  intro L hL
  have h1 : A L ≤ 3*a L := (A_le_B L).trans (by have := comparison_lower L; omega)
  have h2 : (A L:ℝ) ≤ 3*(a L:ℝ) := by exact_mod_cast h1
  apply (h L hL).trans
  linarith only [mul_le_mul_of_nonneg_left h2 hC.le]

open Filter

/-- In particular there is no implicit factor in this eventual lower bound. -/
theorem eventually_improved :
    ∀ᶠ L : ℕ in atTop,
      (L:ℝ)*exp (-(2*√(2*log (2500/971)))*√(log L)) ≤ a L := by
  obtain ⟨C,hC,h⟩ := graph_bound
  have ht : Tendsto (fun L : ℕ => √(log L)) atTop atTop :=
    tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [ht.eventually (eventually_ge_atTop C),eventually_ge_atTop (1:ℕ)] with L hk hL
  apply le_of_mul_le_mul_left _ hC
  have h0 : C ≤ 1+√(log L) := by linarith
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h0 (Nat.cast_nonneg _))
    (Real.exp_pos _).le).trans (h L hL)

theorem eventually_2751 :
    ∀ᶠ L : ℕ in atTop, (L:ℝ)*exp (-(2751/1000)*√(log L)) ≤ a L := by
  filter_upwards [eventually_improved] with L h
  apply le_trans _ h
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg coefficient_lt.le) (sqrt_nonneg _))) (Nat.cast_nonneg _)

end RainbowFour.Torus
