import RainbowFour.RankinPattern
import RainbowFour.KSubdivision
import RainbowFour.KProduct

/-! End-to-end Rankin bounds for the graph thresholds. The constant is
uniform even when both graphs vary, provided only the indicated path and
a common bound for the radius of the second graph are available. -/

noncomputable section
namespace RainbowFour.Rankin
open Real SimpleGraph General

variable {k q : ℕ}

/-- Absorb any fixed multiplicative loss into the exponential, including
the endpoint N=1. The choice of constant precedes both N and the graph. -/
theorem absorb (hk : 3 ≤ k) (hq : 0 < q) :
    ∃ c : ℝ, 0 < c ∧ ∀ N a : ℕ, 0 < N → 0 < a → Bk k N ≤ q*a → target k c N ≤ a := by
  obtain ⟨c,hc,hc'⟩ := punctured_bound hk
  have he := exponent_pos hk
  have h2 : 0 < log 2 := log_pos (by norm_num)
  let u := log q / (log 2)^(exponent k)
  have hu : 0 ≤ u := div_nonneg (log_natCast_nonneg q) (by positivity)
  refine ⟨c+u,by positivity,?_⟩
  intro N a hN ha hb
  by_cases hn : 1 < N
  · have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
    have hbase : target k c N ≤ (q:ℝ)*a := (hc' N hN).trans (by exact_mod_cast hb)
    let z := (log N)^(exponent k)
    have hu' : log q ≤ u*z := by
      calc
        _ = u * (log 2)^(exponent k) := (div_mul_cancel₀ _ (by positivity)).symm
        _ ≤ u*z := mul_le_mul_of_nonneg_left
          (rpow_le_rpow h2.le (log_le_log (by norm_num) (by exact_mod_cast hn)) he.le) hu
    have hq'' : (q:ℝ) ≤ exp (u*z) := (exp_log hq').symm.le.trans (exp_le_exp.mpr hu')
    calc
      target k (c+u) N = target k c N / exp (u*z) := by
        unfold target z
        rw [show -((c+u)*(log N)^(exponent k)) =
          -(c*(log N)^(exponent k)) + -(u*(log N)^(exponent k)) by ring,
          exp_add,exp_neg (u*_),div_eq_mul_inv,mul_assoc]
      _ ≤ a := (div_le_iff₀ (exp_pos _)).mpr (hbase.trans
        (by rw [mul_comm (a:ℝ)]; exact mul_le_mul_of_nonneg_right hq'' (Nat.cast_nonneg _)))
  unfold target
  rw [show N = 1 by omega,Nat.cast_one,log_one,zero_rpow he.ne',mul_zero,neg_zero,
    exp_zero,one_mul]
  exact_mod_cast ha

theorem spider_bound (hk : 4 ≤ k) (D : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ L : ℕ, 0 < L →
      ∀ {A U : Type*} [DecidableEq A] [Nonempty A] [Fintype A] [Fintype U]
        {G : SimpleGraph U}, G.Connected → ∀ b : U, (∀ y, G.dist b y ≤ D) →
        target k c L ≤ awK k (spider A L □ G) := by
  obtain ⟨c,hc,h⟩ := absorb (k := k) (by omega) (by omega : 0 < 2*D+1)
  refine ⟨c,hc,?_⟩
  intro L hl A U _ _ _ _ G hg b bound
  obtain ⟨a⟩ := ‹Nonempty A›
  apply h L _ hl (awK_spec _ _).1
  exact (Nat.le_add_right _ _).trans (spider_product hk hg a b bound L).1

/-- The first factor can contain cycles and arbitrarily many other vertices.
We need just one path of length L whose internal vertices have no exits. -/
theorem corridor_bound (hk : 4 ≤ k) (D : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ L : ℕ, 0 < L →
      ∀ {V U : Type*} [Fintype V] [Fintype U] {H : SimpleGraph V} {G : SimpleGraph U}
        {p : ℕ → V}, Corridor H p L → H.Connected → G.Connected →
        ∀ b : U, (∀ y, G.dist b y ≤ D) → target k c L ≤ awK k (H □ G) := by
  obtain ⟨c,hc,h⟩ := absorb (k := k) (by omega) (by omega : 0 < 3*(2*D+1))
  refine ⟨c,hc,?_⟩
  intro L hl V U _ _ H G p path hh hg b bound
  apply h L _ hl (awK_spec _ _).1
  exact (Nat.le_add_right _ _).trans (path.product_lower hk hl hh hg b bound)

end RainbowFour.Rankin
