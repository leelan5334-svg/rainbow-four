import RainbowFour.Torus
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.Ring.Pow

/-! Separation under the noninjective suffix maps. Multiplying by 3^n clears
every possible fold in an n-coordinate block. -/
noncomputable section
namespace RainbowFour.Torus

def penalty : ℝ := 9/ratio

lemma penalty_spec : 9 ≤ penalty ∧ penalty*ratio = 9 ∧ 1 ≤ penalty*(4*gap^2) := by
  norm_num [penalty,ratio,gap]

def Far (n : ℕ) (ε x y : ℝ) : Prop :=
  ∀ k : ℤ, ε^2 ≤ ((3:ℝ)^n * (x-y) - 3*(k:ℝ))^2

lemma far_head {n : ℕ} {s t x y a b ε : ℝ}
    (ha : Row s x a) (hb : Row t y b) (h : Far n ε x y) :
    ε^2 ≤ penalty^n*(a-b)^2 := by
  obtain ⟨k,hk⟩ := ha.1
  obtain ⟨l,hl⟩ := hb.1
  have hh := h ((3:ℤ)^n*(k-l))
  push_cast at hh
  have he : (3:ℝ)^n*(x-y)-3*(3^n*(k-l)) = 3^n*(a-b) := by
    have e : x-y-3*(k-l) = a-b := by linarith
    rw [← e]
    ring
  rw [he,mul_pow,← pow_mul,mul_comm n 2,pow_mul] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num) (by norm_num; exact penalty_spec.1) _) (sq_nonneg _))

lemma far_tail {n : ℕ} {x y a b ε : ℝ} (h : Far (n+1) ε x y)
    (he : (a < 1 ∧ b < 1) ∨ (¬a < 1 ∧ ¬b < 1)) :
    Far n (ε/3) (turn a x) (turn b y) := by
  intro k
  rcases he with ⟨ha,hb⟩|⟨ha,hb⟩
  · simp only [turn,ha,hb,↓reduceIte]
    have hh := h (3*k)
    push_cast at hh
    rw [pow_succ (3:ℝ) n] at hh
    have e : (3:ℝ)^n*3*(x-y)-3*(3*k) = 3*(3^n*(x-y)-3*k) := by ring
    rw [e] at hh
    nlinarith only [hh]
  · simp only [turn,ha,hb,↓reduceIte]
    have hh := h (-k)
    push_cast at hh
    rw [pow_succ (3:ℝ) n] at hh
    have e : (3:ℝ)^n*3*(x-y)-3*(-(k:ℝ)) = -(3^n*((1-3*x)-(1-3*y))-3*k) := by ring
    rw [e,neg_sq] at hh
    nlinarith only [hh,sq_nonneg ε]

theorem separated {n : ℕ} {s t ε : ℝ} {x y a b : Fin n → ℝ}
    (ha : Good n s x a) (hb : Good n t y b) (he : 0 ≤ ε) (hε : ε ≤ 1)
    (i : Fin n) (hf : Far n ε (x i) (y i)) :
    ε^2 ≤ penalty^n*cost n a b := by
  induction n generalizing s t ε with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [Good] at ha hb
    have hpos : 0 ≤ penalty := by linarith [penalty_spec.1]
    have hstep : penalty ≤ penalty^(n+1) := by
      simpa using pow_le_pow_right₀ (show 1 ≤ penalty by linarith [penalty_spec.1])
        (show 1 ≤ n+1 by omega)
    have h0 : (a 0-b 0)^2 ≤ cost (n+1) a b := by
      rw [cost]
      exact le_add_of_nonneg_right (mul_nonneg ratio_bounds.1.le (cost_bounds ha.2.2 hb.2.2).1)
    cases i using Fin.cases with
    | zero =>
      exact (far_head ha.1 hb.1 hf).trans (mul_le_mul_of_nonneg_left h0 (hpos.trans hstep))
    | succ i =>
      by_cases heq : (a 0 < 1 ∧ b 0 < 1) ∨ (¬a 0 < 1 ∧ ¬b 0 < 1)
      · have hf' := far_tail hf heq
        have ht := ih ha.2.2 hb.2.2 (show 0 ≤ ε/3 by linarith)
          (show ε/3 ≤ 1 by linarith) i hf'
        have hk := mul_nonneg (hpos.trans hstep) (sq_nonneg (a 0-b 0))
        rw [cost,mul_add]
        have hv : penalty^(n+1)*(ratio*cost n (tail a) (tail b)) =
            9*(penalty^n*cost n (tail a) (tail b)) := by
          rw [pow_succ]
          calc
            _ = (penalty*ratio)*(penalty^n*cost n (tail a) (tail b)) := by ring
            _ = _ := by rw [penalty_spec.2.1]
        rw [hv]
        linarith only [ht,hk]
      · have hg : 0 < gap := by norm_num [gap]
        have hd : 4*gap^2 ≤ (a 0-b 0)^2 := by
          rcases ha.1.2.2.2.2 with hl|hl <;> rcases hb.1.2.2.2.2 with hr|hr
          · exact (heq (.inl ⟨by linarith,by linarith⟩)).elim
          · exact diff_sq hl hr
          · nlinarith only [diff_sq hr hl]
          · exact (heq (.inr ⟨by linarith,by linarith⟩)).elim
        exact (show ε^2 ≤ 1 by nlinarith).trans
          (penalty_spec.2.2.trans (mul_le_mul hstep (hd.trans h0) (by positivity) (hpos.trans hstep)))

lemma different_digit {B x y m : ℕ} (hx : x < B^m) (hy : y < B^m) (hne : x ≠ y) :
    ∃ l : ℕ, l < m ∧ ∃ r : ℤ, (x:ℤ)-y = (B:ℤ)^l*r ∧ ¬ (B:ℤ) ∣ r := by
  have hnot : ¬ (B:ℤ)^m ∣ (x:ℤ)-y := by
    intro hd
    have h1 : -(B:ℤ)^m < (x:ℤ)-y := by
      have hh : (y:ℤ) < (B:ℤ)^m := by exact_mod_cast hy
      omega
    have h2 : (x:ℤ)-y < (B:ℤ)^m := by
      have hh : (x:ℤ) < (B:ℤ)^m := by exact_mod_cast hx
      omega
    have hzero := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
    omega
  suffices h : ∀ m : ℕ, ¬(B:ℤ)^m ∣ (x:ℤ)-y →
      ∃ l : ℕ, l < m ∧ ∃ r : ℤ, (x:ℤ)-y = (B:ℤ)^l*r ∧ ¬(B:ℤ) ∣ r from h m hnot
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro hk
    by_cases hd : (B:ℤ)^k ∣ (x:ℤ)-y
    · obtain ⟨r,hr⟩ := hd
      refine ⟨k,by omega,r,hr,?_⟩
      rintro ⟨a,rfl⟩
      exact hk ⟨a,by rw [hr,pow_succ,mul_assoc]⟩
    · obtain ⟨l,hl,h⟩ := ih hd
      exact ⟨l,by omega,h⟩

def orbit {d m : ℕ} (B n : ℕ) (j : Fin m) (i : Fin d) : ℝ :=
  3*(n:ℝ) / (3^d * (B:ℝ)^(j.val*d+i.val+1))

theorem orbit_average {B d m x y z w : ℕ} (c : Fin m → Fin d → ℝ) (j : Fin m)
    (he : x+y+z = 3*w) :
    Average (fun i => orbit B x j i + c j i) (fun i => orbit B y j i + c j i)
      (fun i => orbit B z j i + c j i) (fun i => orbit B w j i + c j i) := by
  intro i
  have h : (x:ℝ)+y+z = 3*w := by exact_mod_cast he
  refine ⟨0,?_⟩
  unfold orbit
  rw [Int.cast_zero]
  have h' := congrArg (fun r : ℝ => 3*r/(3^d*(B:ℝ)^(j.val*d+i.val+1))) h
  simp only [div_eq_mul_inv] at h' ⊢
  linarith only [h']

theorem orbit_far {B d m N x y : ℕ} (hd : 0 < d) (hB : 1 ≤ B) (hN : N ≤ B^(d*m))
    (hx : x < N) (hy : y < N) (hne : x ≠ y) (c : Fin m → Fin d → ℝ) :
    ∃ j : Fin m, ∃ i : Fin d, Far d (1/(B:ℝ))
      (orbit B x j i + c j i) (orbit B y j i + c j i) := by
  obtain ⟨l,hl,r,hr,hn⟩ := different_digit (hx.trans_le hN) (hy.trans_le hN) hne
  let j : Fin m := ⟨l/d,(Nat.div_lt_iff_lt_mul hd).2 (by rw [mul_comm]; exact hl)⟩
  let i : Fin d := ⟨l%d,Nat.mod_lt _ hd⟩
  have he : j.val*d+i.val = l := by
    change l/d*d+l%d = l
    rw [mul_comm, Nat.div_add_mod]
  have hr' : (x:ℝ)-y = (B:ℝ)^l * r := by exact_mod_cast hr
  have hpos : 0 < (B:ℝ) := by exact_mod_cast (show 0 < B by omega)
  refine ⟨j,i,?_⟩
  intro k
  have hneq : r - (B:ℤ)*k ≠ 0 := fun h => hn ⟨k,sub_eq_zero.mp h⟩
  have hs : (1:ℝ) ≤ ((r:ℝ)-B*k)^2 := by
    rcases lt_or_gt_of_ne hneq with h|h
    · have h' : (r:ℝ)-B*k ≤ -1 := by exact_mod_cast (show r-(B:ℤ)*k ≤ -1 by omega)
      nlinarith
    · have h' : (1:ℝ) ≤ (r:ℝ)-B*k := by exact_mod_cast (show 1 ≤ r-(B:ℤ)*k by omega)
      nlinarith
  have eq : (3:ℝ)^d * (orbit B x j i + c j i - (orbit B y j i + c j i)) - 3*k =
      3*((r:ℝ)-B*k)/B := by
    unfold orbit
    rw [he,pow_succ (B:ℝ) l,add_sub_add_right_eq_sub,← sub_div,← mul_sub,hr']
    field_simp
  rw [eq,div_pow,div_pow]
  exact div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg _)

end RainbowFour.Torus
