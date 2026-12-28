import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A ternary-average block. Coordinates on the circle are taken modulo 3.
The input is an arbitrary real representative. The output is the list of real
representatives after folding the unprocessed suffix at each high coordinate.
We verify the exclusion of the bad carry and the weighted energy inequality.
No probabilistic or integration argument is assumed by these results. -/

noncomputable section

namespace RainbowFour.Torus

def Cong (x y : ℝ) : Prop := ∃ k : ℤ, x - y = 3 * (k : ℝ)

def state (z : ℝ) := if z < 1 then z else 4 - 3*z

def turn (z u : ℝ) := if z < 1 then u else 1 - 3*u

def gap : ℝ := 1/500000
def ratio : ℝ := gap^2/100

def Row (s x z : ℝ) : Prop :=
  Cong x z ∧ 0 < z ∧ z < 4/3 ∧ z < 7/10 + 6*s/5 ∧
    (z ≤ 1-gap ∨ 1+gap ≤ z)

def rest {n : ℕ} (x : Fin (n+1) → ℝ) (z : ℝ) (i : Fin n) := turn z (x i.succ)

def tail {n : ℕ} (x : Fin (n+1) → ℝ) (i : Fin n) := x i.succ

def Good : (n : ℕ) → ℝ → (Fin n → ℝ) → (Fin n → ℝ) → Prop
  | 0, _, _, _ => True
  | n+1, s, x, z => Row s (x 0) (z 0) ∧ (n = 0 → 1/4 < z 0 ∧ z 0 < 2/3) ∧
      Good n (state (z 0)) (rest x (z 0)) (tail z)

def SumOne {n : ℕ} (x y z v : Fin n → ℝ) : Prop :=
  ∀ i, Cong (x i + y i + z i + v i) 1

def Average {n : ℕ} (x y z v : Fin n → ℝ) : Prop :=
  ∀ i, Cong (x i + y i + z i) (3*v i)

lemma sum_one_eq {s t u v a b c d x y z w : ℝ}
    (ha : Row s x a) (hb : Row t y b) (hc : Row u z c) (hd : Row v w d)
    (h : s+t+u+v = 1) (hk : Cong (x+y+z+w) 1) :
    a+b+c+d = 1 := by
  obtain ⟨⟨i, hi⟩,ha,_,ha',_⟩ := ha
  obtain ⟨⟨j, hj⟩,hb,_,hb',_⟩ := hb
  obtain ⟨⟨k, hh⟩,hc,_,hc',_⟩ := hc
  obtain ⟨⟨l, hl⟩,hd,_,hd',_⟩ := hd
  obtain ⟨m, hm⟩ := hk
  have e : a+b+c+d = 1 + 3*((m-i-j-k-l : ℤ) : ℝ) := by
    push_cast
    linarith
  have h1 : (-1:ℝ) < ((m-i-j-k-l : ℤ) : ℝ) := by linarith
  have h2 : ((m-i-j-k-l : ℤ) : ℝ) < (1:ℝ) := by linarith
  have z0 : m-i-j-k-l = 0 := by
    have h3 : (-1 : ℤ) < m-i-j-k-l := by exact_mod_cast h1
    have h4 : m-i-j-k-l < (1:ℤ) := by exact_mod_cast h2
    omega
  simpa [z0] using e

theorem no_sum_one {n : ℕ} (hn : 0 < n) {s t u v : ℝ} {x y z w a b c d : Fin n → ℝ}
    (ha : Good n s x a) (hb : Good n t y b) (hc : Good n u z c) (hd : Good n v w d)
    (h : s+t+u+v = 1) (he : SumOne x y z w) : False := by
  induction n generalizing s t u v with
  | zero => omega
  | succ n ih =>
    rw [Good] at ha hb hc hd
    have h0 := sum_one_eq ha.1 hb.1 hc.1 hd.1 h (he 0)
    by_cases hn' : n = 0
    · linarith only [h0,ha.2.1 hn' |>.1,hb.2.1 hn' |>.1,hc.2.1 hn' |>.1,hd.2.1 hn' |>.1]
    have hp := ha.1.2.1
    have hq := hb.1.2.1
    have hr := hc.1.2.1
    have hs := hd.1.2.1
    have ha0 : a 0 < 1 := by linarith
    have hb0 : b 0 < 1 := by linarith
    have hc0 : c 0 < 1 := by linarith
    have hd0 : d 0 < 1 := by linarith
    apply ih (by omega) ha.2.2 hb.2.2 hc.2.2 hd.2.2
    · simpa [state,ha0,hb0,hc0,hd0] using h0
    · intro i
      simpa [rest,turn,ha0,hb0,hc0,hd0] using he i.succ

lemma head_cong {s t u v a b c d x y z w : ℝ}
    (ha : Row s x a) (hb : Row t y b) (hc : Row u z c) (hd : Row v w d)
    (h : Cong (x+y+z) (3*w)) : Cong (a+b+c) (3*d) := by
  obtain ⟨i, hi⟩ := ha.1
  obtain ⟨j, hj⟩ := hb.1
  obtain ⟨k, hk⟩ := hc.1
  obtain ⟨l, hl⟩ := hd.1
  obtain ⟨m, hm⟩ := h
  refine ⟨m-i-j-k+3*l, ?_⟩
  push_cast
  linarith

theorem no_negative_carry {n : ℕ} {s t u v : ℝ} {x y z w a b c d : Fin (n+1) → ℝ}
    (ha : Good (n+1) s x a) (hb : Good (n+1) t y b)
    (hc : Good (n+1) u z c) (hd : Good (n+1) v w d)
    (he : Average x y z w) :
    a 0 + b 0 + c 0 = 3*d 0 ∨ a 0 + b 0 + c 0 = 3*d 0 + 3 := by
  rw [Good] at ha hb hc hd
  obtain ⟨l,hl⟩ := head_cong ha.1 hb.1 hc.1 hd.1 (he 0)
  have pa := ha.1.2.1
  have pb := hb.1.2.1
  have pc := hc.1.2.1
  have pd := hd.1.2.1
  have qa := ha.1.2.2.1
  have qb := hb.1.2.2.1
  have qc := hc.1.2.2.1
  have qd := hd.1.2.2.1
  have lo : (-2:ℤ) < l := by exact_mod_cast (show (-2:ℝ) < l by linarith)
  have hi : l < (2:ℤ) := by exact_mod_cast (show (l:ℝ) < 2 by linarith)
  have hl' : l = -1 ∨ l = 0 ∨ l = 1 := by omega
  rcases hl' with rfl|rfl|rfl
  · norm_num at hl
    exfalso
    have ha0 : a 0 < 1 := by linarith
    have hb0 : b 0 < 1 := by linarith
    have hc0 : c 0 < 1 := by linarith
    have hd0 : ¬ d 0 < 1 := by linarith
    by_cases hn : n = 0
    · linarith only [(hd.2.1 hn).2,hd0]
    apply no_sum_one (by omega : 0 < n) ha.2.2 hb.2.2 hc.2.2 hd.2.2
    · simp only [state,ha0,hb0,hc0,hd0,↓reduceIte]
      linarith
    · intro i
      simp only [rest,turn,ha0,hb0,hc0,hd0,↓reduceIte]
      obtain ⟨k,hk⟩ := he i.succ
      exact ⟨k,by linarith⟩
  · norm_num at hl
    exact Or.inl (by linarith)
  · norm_num at hl
    exact Or.inr (by linarith)

def energy : (n : ℕ) → (Fin n → ℝ) → ℝ
  | 0, _ => 0
  | n+1, z => (z 0)^2 + ratio * energy n (tail z)

def cost : (n : ℕ) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ
  | 0, _, _ => 0
  | n+1, a, b => (a 0 - b 0)^2 + ratio * cost n (tail a) (tail b)

lemma ratio_bounds : 0 < ratio ∧ ratio < 1/100 := by norm_num [ratio,gap]

theorem energy_bounds {n : ℕ} {s : ℝ} {x a : Fin n → ℝ} (ha : Good n s x a) :
    0 ≤ energy n a ∧ energy n a ≤ 2 := by
  induction n generalizing s with
  | zero => norm_num [energy]
  | succ n ih =>
    rw [Good] at ha
    rw [energy]
    obtain ⟨h1,h2⟩ := ih ha.2.2
    obtain ⟨h3,h4⟩ := ratio_bounds
    constructor
    · exact add_nonneg (sq_nonneg _) (mul_nonneg h3.le h1)
    · have h5 := mul_le_mul_of_nonneg_left h2 h3.le
      nlinarith only [h4,h5,ha.1.2.1,ha.1.2.2.1]

theorem cost_bounds {n : ℕ} {s t : ℝ} {x y a b : Fin n → ℝ}
    (ha : Good n s x a) (hb : Good n t y b) :
    0 ≤ cost n a b ∧ cost n a b ≤ 2 := by
  induction n generalizing s t with
  | zero => norm_num [cost]
  | succ n ih =>
    rw [Good] at ha hb
    rw [cost]
    obtain ⟨h1,h2⟩ := ih ha.2.2 hb.2.2
    obtain ⟨h3,h4⟩ := ratio_bounds
    constructor
    · exact add_nonneg (sq_nonneg _) (mul_nonneg h3.le h1)
    · have h5 := mul_le_mul_of_nonneg_left h2 h3.le
      have e1 : a 0 - b 0 < 4/3 := by linarith only [ha.1.2.2.1,hb.1.2.1]
      have e2 : -(4/3) < a 0 - b 0 := by linarith only [ha.1.2.1,hb.1.2.2.1]
      nlinarith only [h4,h5,mul_nonneg (sub_nonneg.mpr e1.le) (sub_nonneg.mpr e2.le)]

def Same (a b c d : ℝ) : Prop :=
  (a < 1 ∧ b < 1 ∧ c < 1 ∧ d < 1) ∨ (¬a < 1 ∧ ¬b < 1 ∧ ¬c < 1 ∧ ¬d < 1)

lemma same_tail {n : ℕ} {x y z w : Fin (n+1) → ℝ} {a b c d : ℝ}
    (he : Average x y z w) (h : Same a b c d) :
    Average (rest x a) (rest y b) (rest z c) (rest w d) := by
  intro i
  rcases h with ⟨ha,hb,hc,hd⟩|⟨ha,hb,hc,hd⟩
  · simpa [rest,turn,ha,hb,hc,hd] using he i.succ
  · simp only [rest,turn,ha,hb,hc,hd,↓reduceIte]
    obtain ⟨k,hk⟩ := he i.succ
    refine ⟨-3*k,?_⟩
    push_cast
    linarith

lemma head_variance {a b c d : ℝ} (hd : 0 < d)
    (he : a+b+c = 3*d ∨ a+b+c = 3*d+3) :
    (a-b)^2 + (a-c)^2 + (b-c)^2 ≤ 3*(a^2+b^2+c^2-3*d^2) := by
  have hs : 3*d ≤ a+b+c := by rcases he with h|h <;> linarith
  have ht := mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ a+b+c+3*d by linarith)
  nlinarith only [ht]

lemma diff_sq {x y : ℝ} (hx : x ≤ 1-gap) (hy : 1+gap ≤ y) :
    4*gap^2 ≤ (x-y)^2 := by
  have h : 0 < gap := by norm_num [gap]
  have h1 : 2*gap ≤ y-x := by linarith
  nlinarith only [mul_nonneg (sub_nonneg.mpr h1) (show 0 ≤ y-x+2*gap by linarith)]

lemma head_gap {s t u v a b c d x y z w : ℝ}
    (ha : Row s x a) (hb : Row t y b) (hc : Row u z c) (hd : Row v w d)
    (he : a+b+c = 3*d ∨ a+b+c = 3*d+3) (hne : ¬Same a b c d) :
    gap^2 ≤ a^2+b^2+c^2-3*d^2 := by
  have hpos : 0 < gap := by norm_num [gap]
  have hvar := head_variance hd.2.1 he
  rcases he with he|he
  · have diff : 4*gap^2 ≤ (a-b)^2 ∨ 4*gap^2 ≤ (a-c)^2 ∨ 4*gap^2 ≤ (b-c)^2 := by
      rcases ha.2.2.2.2 with ha|ha <;> rcases hb.2.2.2.2 with hb|hb
      · rcases hc.2.2.2.2 with hc|hc
        · exact (hne (Or.inl ⟨by linarith,by linarith,by linarith,by linarith⟩)).elim
        · exact Or.inr (Or.inl (diff_sq ha hc))
      · exact Or.inl (diff_sq ha hb)
      · exact Or.inl (by nlinarith only [diff_sq hb ha])
      · rcases hc.2.2.2.2 with hc|hc
        · exact Or.inr (Or.inl (by nlinarith only [diff_sq hc ha]))
        · exact (hne (Or.inr ⟨by linarith,by linarith,by linarith,by linarith⟩)).elim
    rcases diff with h|h|h <;>
      nlinarith only [h,hvar,sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (b-c),sq_nonneg gap]
  · have he' := congrArg (fun u : ℝ => u^2) he
    have hlt : gap^2 ≤ 1 := by norm_num [gap]
    nlinarith only [he',hlt,hd.2.1,sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (b-c)]

theorem weighted_gap {n : ℕ} {s t u v : ℝ} {x y z w a b c d : Fin n → ℝ}
    (ha : Good n s x a) (hb : Good n t y b) (hc : Good n u z c) (hd : Good n v w d)
    (he : Average x y z w) :
    cost n a b ≤ 4*(energy n a + energy n b + energy n c - 3*energy n d) := by
  induction n generalizing s t u v with
  | zero => norm_num [cost,energy]
  | succ n ih =>
    have hh := no_negative_carry ha hb hc hd he
    rw [Good] at ha hb hc hd
    have hv := head_variance hd.1.2.1 hh
    have h0 : (a 0-b 0)^2 ≤ 3*((a 0)^2+(b 0)^2+(c 0)^2-3*(d 0)^2) := by
      linarith only [hv,sq_nonneg (a 0-c 0),sq_nonneg (b 0-c 0)]
    simp only [cost,energy]
    have hr := ratio_bounds.1.le
    by_cases hs : Same (a 0) (b 0) (c 0) (d 0)
    · have hi := ih ha.2.2 hb.2.2 hc.2.2 hd.2.2 (same_tail he hs)
      have ht := mul_le_mul_of_nonneg_left hi hr
      linarith only [h0,ht,sq_nonneg (a 0-b 0)]
    · have hg := head_gap ha.1 hb.1 hc.1 hd.1 hh hs
      have h1 := mul_nonneg hr (energy_bounds ha.2.2).1
      have h2 := mul_nonneg hr (energy_bounds hb.2.2).1
      have h3 := mul_nonneg hr (energy_bounds hc.2.2).1
      have h4 := mul_le_mul_of_nonneg_left (energy_bounds hd.2.2).2 hr
      have h5 := mul_le_mul_of_nonneg_left (cost_bounds ha.2.2 hb.2.2).2 hr
      have h6 : 100*ratio = gap^2 := by unfold ratio; ring
      linarith only [h0,hg,h1,h2,h3,h4,h5,h6,hr]

end RainbowFour.Torus
