import RainbowFour.RankinShell

/-! Discrete Rankin recursion. Dimension t is chosen by the caller.
All cardinal estimates, including the small-N case, use exact integers. -/

namespace RainbowFour.Rankin
open Finset

variable {t j N D k d C a M b : ℕ} {F : Family}

/-- Enough space for the next set of radii, at dimension parameter 3t. -/
lemma radius_budget (hD : D ≤ 2^(t^(j+1))) :
    t*D^2 + 1 ≤ 2^((3*t)^(j+1)) := by
  have ht : t ≤ t^(j+1) := Nat.le_self_pow (Nat.succ_ne_zero j) t
  have h3 : 3 ≤ 3^(j+1) := Nat.le_self_pow (Nat.succ_ne_zero j) 3
  have hle : t + t^(j+1)*2 ≤ (3*t)^(j+1) := by
    rw [mul_pow]
    exact (show t + t^(j+1)*2 ≤ 3*t^(j+1) by omega).trans
      (Nat.mul_le_mul_right _ h3)
  calc
    t*D^2 + 1 ≤ t*(2^(t^(j+1)))^2 + 1 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hD 2)) _
    _ ≤ (t+1)*(2^(t^(j+1)))^2 := by
      rw [add_mul,one_mul]
      exact Nat.add_le_add_left (show 0 < (2^(t^(j+1)))^2 by positivity) _
    _ ≤ 2^t*(2^(t^(j+1)))^2 := Nat.mul_le_mul_right _ Nat.lt_two_pow_self
    _ = 2^(t+t^(j+1)*2) := by rw [pow_add 2 t, pow_mul 2 (t^(j+1)) 2]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hle

/-- Box dimensions at the largest power of two strictly below N^(1/t). -/
lemma choose_box (ht : 0 < t) (hN : N ≤ 2^(t^(j+2))) (hb : 2^((k+1)*t) < N) :
    ∃ D : ℕ, 0 < D ∧ D ≤ 2^(t^(j+1)) ∧ (2^k*D)^t ≤ N ∧ N ≤ D^t * 2^((k+1)*t) := by
  let b := Nat.clog (2^t) N
  have htwo := Nat.one_lt_two_pow ht.ne'
  have hlow : k+1 < b := by
    apply (Nat.lt_clog_iff_pow_lt htwo).mpr
    rwa [← pow_mul,Nat.mul_comm t]
  have hhigh : b ≤ t^(j+1) := by
    apply (Nat.clog_le_iff_le_pow htwo).mpr
    rwa [← pow_mul,← pow_succ']
  let w := b - (k+1)
  have hw : w + (k+1) = b := Nat.sub_add_cancel hlow.le
  refine ⟨2^w,by positivity,Nat.pow_le_pow_right (by decide) (by omega),?_,?_⟩
  · have hb' : k+w < Nat.clog (2^t) N := by change k+w < b; omega
    rw [← pow_add,← pow_mul,Nat.mul_comm _ t,pow_mul]
    exact (Nat.pow_lt_of_lt_clog hb').le
  · rw [← pow_mul,← pow_add,← add_mul,hw,Nat.mul_comm b,pow_mul]
    exact Nat.le_pow_clog htwo _

lemma combine_bounds (ht : 0 < t) (hM : 0 < M) (hN : N ≤ D^t * 2^((k+1)*t))
    (hb : M ≤ b * 2^(C*(3*t))) (ha : D^t * b ≤ 2*M * a) :
    N ≤ a * 2^((k+2+3*C)*t) := by
  have hd : D^t ≤ a * 2^(1+C*(3*t)) := by
    apply Nat.le_of_mul_le_mul_right _ hM
    calc
      _ ≤ D^t * (b * 2^(C*(3*t))) := Nat.mul_le_mul_left _ hb
      _ = D^t * b * 2^(C*(3*t)) := by ring
      _ ≤ 2*M * a * 2^(C*(3*t)) := Nat.mul_le_mul_right _ ha
      _ = _ := by rw [pow_add,pow_one]; ring
  calc
    N ≤ D^t * 2^((k+1)*t) := hN
    _ ≤ a * 2^(1+C*(3*t)) * 2^((k+1)*t) := Nat.mul_le_mul_right _ hd
    _ = a * 2^(1+C*(3*t)+(k+1)*t) := by rw [pow_add 2 (1+C*(3*t)),Nat.mul_assoc]
    _ ≤ _ := by
      apply Nat.mul_le_mul_left
      apply Nat.pow_le_pow_right (by decide)
      nlinarith only [ht]

/-- No analytic estimates are used in this exact discrete version. -/
theorem dyadic (j d : ℕ) (F : Family) (h : ∀ I ∈ F, 2^j*d < I.card) :
    ∃ C : ℕ, ∀ t : ℕ, 0 < t → ∀ N : ℕ, 0 < N → N ≤ 2^(t^(j+1)) →
      ∃ S ⊆ range N, Flat F d S ∧ N ≤ S.card * 2^(C*t) := by
  induction j generalizing d with
  | zero =>
    simp only [pow_zero,one_mul] at h
    refine ⟨1,?_⟩
    intro t _ N hn hb
    exact ⟨{0},singleton_subset_iff.mpr (mem_range.mpr hn),singleton_flat h,by simpa using hb⟩
  | succ j ih =>
    have h2 (I) (hi : I ∈ F) : 2^j*(2*d) < I.card := by
      simpa only [pow_succ,Nat.mul_assoc] using h I hi
    have hf (I) (hi : I ∈ F) : d < I.card :=
      (Nat.le_mul_of_pos_left d (by positivity : 0 < 2^(j+1))).trans_lt (h I hi)
    obtain ⟨C,hC⟩ := ih (2*d) h2
    obtain ⟨k,hk⟩ := lift_family hf
    refine ⟨k+2+3*C,?_⟩
    intro t ht N hn hb
    by_cases hsmall : N ≤ 2^((k+1)*t)
    · refine ⟨{0},singleton_subset_iff.mpr (mem_range.mpr hn),singleton_flat hf,?_⟩
      rw [card_singleton,one_mul]
      exact hsmall.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega)))
    obtain ⟨D,hD,hu,hf',hl⟩ := choose_box ht hb (lt_of_not_ge hsmall)
    obtain ⟨R,hr,hR,hcount⟩ := hC (3*t) (by omega) (t*D^2+1) (by omega) (radius_budget hu)
    obtain ⟨S,hs,hS,ha⟩ := density_step hf (hk hD)
      (Nat.le_mul_of_pos_left D (by positivity)) hf' (Nat.lt_succ_self _) hr hR
    exact ⟨S,hs,hS,combine_bounds ht (by omega) hl hcount ha⟩

end RainbowFour.Rankin
