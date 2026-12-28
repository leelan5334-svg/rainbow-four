import RainbowFour.TorusProfile
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Finite lower sums on a translated grid. Two clipped primitives make the
rounding losses telescope, with no assumption on the location inside a cell. -/
noncomputable section
namespace RainbowFour.Torus.Profile
open Finset
open scoped Classical

def Fine (h : ℝ) : Prop := 0 < h ∧ h ≤ 1/10000000

def L (s h z : ℝ) := min (max 0 (z-h)) (min (1-gap) (cap s) - 2*h)
def U (s h z : ℝ) := min (max (1+gap+2*h) (z+h)) (max (1+gap+2*h) (cap s))

def P (s h z : ℝ) := F (L s h z) - F (4-3*U s h z)/3

def Accept (s h z : ℝ) : Prop :=
  0 < z ∧ z+h ≤ cap s ∧ (z+h ≤ 1-gap ∨ 1+gap ≤ z)

def lowerState (h z : ℝ) := if z < 1 then z else 4-3*(z+h)
def score (s h z : ℝ) : ℝ := if Accept s h z then f (lowerState h z) else 0

lemma cap_range {s : ℝ} (hs : 0 ≤ s) : 7/10 ≤ cap s ∧ cap s ≤ 4/3 :=
  ⟨le_min (by norm_num) (by linarith),min_le_left _ _⟩

lemma lower_nonneg {s h z : ℝ} (ha : Accept s h z) :
    0 ≤ lowerState h z := by
  have e : z+h ≤ 4/3 := ha.2.1.trans (min_le_left _ _)
  unfold lowerState
  split
  · exact ha.1.le
  · linarith

lemma score_nonneg {s h z : ℝ} : 0 ≤ score s h z := by
  unfold score
  split
  · exact (f_bounds (lower_nonneg ‹_›)).1
  · exact le_rfl

lemma score_row {s h z r x : ℝ} (h1 : z ≤ r) (h2 : r < z+h)
    (h3 : Cong x r) (ha : Accept s h z) :
    Row s x r ∧ 0 ≤ state r ∧ score s h z ≤ f (state r) := by
  have hz := ha.1
  have he := ha.2.1
  have h4 := he.trans (min_le_left _ _)
  have h5 := he.trans (min_le_right _ _)
  have hg : 0 < gap := by norm_num [gap]
  have h6 : lowerState h z ≤ state r := by
    unfold lowerState state
    rcases ha.2.2 with hl|hl
    · rw [ite_eq_left (show z < 1 by linarith),ite_eq_left (show r < 1 by linarith)]
      exact h1
    · rw [ite_eq_right (show ¬z < 1 by linarith),ite_eq_right (show ¬r < 1 by linarith)]
      linarith
  refine ⟨⟨h3,hz.trans_le h1,h2.trans_le h4,h2.trans_le h5,?_⟩,
    (lower_nonneg ha).trans h6,?_⟩
  · rcases ha.2.2 with hl|hl
    · exact .inl (h2.le.trans hl)
    · exact .inr (hl.trans h1)
  · rw [score,ite_eq_left ha]
    exact (secant h6).1

lemma end_bounds {s h : ℝ} (hs : 0 ≤ s) (hh : Fine h) :
    lam*f s + drift ≤ P s h 3 - P s h 0 := by
  obtain ⟨hc,hc'⟩ := cap_range hs
  obtain ⟨hh,hh'⟩ := hh
  have hg : gap = 1/500000 := rfl
  have he : 7/10 ≤ min (1-gap) (cap s) := le_min (by linarith) hc
  have hene := min_le_left (1-gap) (cap s)
  have hmin : 0 ≤ min (1-gap) (cap s) - 2*h := by linarith
  have hmax : max (1+gap+2*h) (cap s) ≤ 4/3 := max_le (by linarith) hc'
  have hL : L s h 0 = 0 := by
    unfold L
    rw [max_eq_left (by linarith : (0:ℝ)-h ≤ 0),min_eq_left hmin]
  have hL' : L s h 3 = min (1-gap) (cap s) - 2*h := by
    unfold L
    exact min_eq_right (le_trans (by linarith : min (1-gap) (cap s)-2*h ≤ 3-h) (le_max_right _ _))
  have hU : U s h 0 = 1+gap+2*h := by
    unfold U
    rw [max_eq_left (by linarith : (0:ℝ)+h ≤ 1+gap+2*h),min_eq_left (le_max_left _ _)]
  have hU' : U s h 3 = max (1+gap+2*h) (cap s) :=
    min_eq_right (hmax.trans (le_trans (by linarith : (4:ℝ)/3 ≤ 3+h) (le_max_right _ _)))
  have h0 : L s h 3 ≤ min (cap s) 1 := by
    rw [hL']
    exact le_min (by linarith [min_le_right (1-gap) (cap s)]) (by linarith)
  have h0' : min (cap s) 1 - L s h 3 ≤ gap+2*h := by
    rw [hL']
    rcases le_total (1-gap) (cap s) with hx|hx
    · rw [min_eq_left hx]; linarith [min_le_right (cap s) 1]
    · rw [min_eq_right hx]; linarith [min_le_left (cap s) 1]
  have hl := (F_lip (by rw [hL']; exact hmin) h0).2
  have hu := (F_lip (x := 4-3*U s h 0) (y := 1) (by rw [hU]; linarith)
    (by rw [hU]; linarith)).2
  have hu' : 4-3*U s h 3 ≤ min 1 (4-3*cap s) := by
    rw [hU']
    exact le_min (by linarith [le_max_left (1+gap+2*h) (cap s)])
      (by linarith [le_max_right (1+gap+2*h) (cap s)])
  have htop := (F_lip (by rw [hU']; linarith) hu').1
  have hv := certificate hs
  unfold P
  rw [hL,f_zero.2]
  unfold G extra at hv
  unfold drift
  rw [hU] at hu ⊢
  linarith only [hl,hu,htop,hv,h0',hg,hh']

lemma clip {r s x y : ℝ} (h : x ≤ y) (hr : r ≤ s) :
    min (max r x) s ≤ min (max r y) s ∧
    min (max r y) s - min (max r x) s ≤ y-x := by
  have hm := max_le_max (le_refl r) h
  refine ⟨min_le_min hm le_rfl,?_⟩
  rcases le_total r x with hx|hx
  · rw [max_eq_right hx,max_eq_right (hx.trans h)]
    rcases le_total x s with hl|hl
    · rw [min_eq_left hl]; linarith [min_le_left y s]
    · rw [min_eq_right hl,min_eq_right (hl.trans h)]; linarith
  · rw [max_eq_left hx,min_eq_left hr]
    rcases le_total y r with hy|hy
    · rw [max_eq_left hy,min_eq_left hr]; linarith
    · rw [max_eq_right hy]; linarith [min_le_left y s]

lemma low_active {s h z : ℝ} (hs : 0 ≤ s) (hh : Fine h) (hz : 0 ≤ z)
    (hc : L s h z < L s h (z+h)) :
    Accept s h z ∧ z < 1 ∧
    F (L s h (z+h)) - F (L s h z) ≤ h*score s h z := by
  obtain ⟨h0,h1⟩ := hh
  have hg : 0 < gap := by norm_num [gap]
  have hmin : 0 ≤ min (1-gap) (cap s) - 2*h :=
    sub_nonneg.mpr (le_min (by unfold gap; linarith) (le_trans (by linarith) (cap_range hs).1))
  have he : L s h (z+h) ≤ z := by
    unfold L
    rw [add_sub_cancel_right,max_eq_right hz]
    exact min_le_left _ _
  have he' : 0 ≤ L s h z := le_min (le_max_left _ _) hmin
  have hh' : max 0 (z-h) < min (1-gap) (cap s) - 2*h := by
    by_contra! hx
    rw [L,min_eq_right hx] at hc
    exact (not_lt.mpr (min_le_right _ _)) hc
  have hw := (le_max_right (0:ℝ) (z-h)).trans hh'.le
  have ha : Accept s h z :=
    ⟨he'.trans_lt (hc.trans_le he),by linarith [min_le_right (1-gap) (cap s)],
      .inl (by linarith [min_le_left (1-gap) (cap s)])⟩
  have hx : z < 1 := by linarith [min_le_left (1-gap) (cap s)]
  refine ⟨ha,hx,?_⟩
  have hd : L s h (z+h) - L s h z ≤ h := by
    have hv := (clip (x := z-h) (y := z+h-h) (by linarith) hmin).2
    unfold L
    linarith only [hv]
  rw [score,ite_eq_left ha,lowerState,ite_eq_left hx,mul_comm]
  exact (secant hc.le).2.2.trans (mul_le_mul (secant he).1 hd (sub_nonneg.mpr hc.le)
    (f_bounds hz).1)

lemma high_active {s h z : ℝ} (hs : 0 ≤ s) (hh : Fine h)
    (hc : U s h z < U s h (z+h)) :
    Accept s h z ∧ 1 < z ∧
    F (4-3*U s h z) - F (4-3*U s h (z+h)) ≤ 3*h*score s h z := by
  obtain ⟨h0,h1⟩ := hh
  have hg : 0 < gap := by norm_num [gap]
  have ht := (cap_range hs).2
  have hM : max (1+gap+2*h) (cap s) ≤ 4/3 :=
    max_le (by unfold gap; linarith) ht
  have hmax := le_max_left (1+gap+2*h) (cap s)
  have hbot : 1+gap+2*h ≤ U s h z := le_min (le_max_left _ _) hmax
  have hhi : U s h (z+h) ≤ max (1+gap+2*h) (cap s) := min_le_right _ _
  have h1' : max (1+gap+2*h) (z+h) < max (1+gap+2*h) (cap s) := by
    by_contra! hx
    rw [U,min_eq_right hx] at hc
    exact (not_lt.mpr hhi) hc
  have he : z+h ≤ U s h z := by
    unfold U
    rw [min_eq_left h1'.le]
    exact le_max_right _ _
  have hz : 1+gap ≤ z := by
    by_contra! hx
    have hl : U s h (z+h) ≤ 1+gap+2*h :=
      (min_le_left _ _).trans (max_le le_rfl (by linarith))
    exact (not_lt.mpr (hl.trans hbot)) hc
  have h2 : z+h ≤ cap s := by
    rcases le_total (1+gap+2*h) (cap s) with hu|hu
    · rw [max_eq_right hu] at hhi; linarith
    · rw [max_eq_left hu] at hhi; linarith
  have ha : Accept s h z := ⟨by linarith,h2,.inr hz⟩
  have hx : 1 < z := by linarith
  refine ⟨ha,hx,?_⟩
  have hd : U s h (z+h) - U s h z ≤ h := by
    have hv := (clip (x := z+h) (y := z+h+h) (by linarith) hmax).2
    unfold U
    linarith only [hv]
  have hm : 4-3*U s h (z+h) ≤ 4-3*U s h z := by linarith
  have hn : 4-3*U s h z ≤ 4-3*(z+h) := by linarith
  rw [score,ite_eq_left ha,lowerState,ite_eq_right (not_lt.mpr hx.le),mul_comm (3*h)]
  exact (secant hm).2.2.trans (mul_le_mul (secant hn).1 (by linarith only [hd] : (4-3*U s h z)-(4-3*U s h (z+h)) ≤ 3*h) (sub_nonneg.mpr hm)
    (f_bounds (by linarith only [h2,ht] : 0 ≤ 4-3*(z+h))).1)

lemma step_bound {s h z : ℝ} (hs : 0 ≤ s) (hh : Fine h) (hz : 0 ≤ z) :
    P s h (z+h) - P s h z ≤ h*score s h z := by
  have hl : L s h z ≤ L s h (z+h) :=
    min_le_min (max_le_max le_rfl (by linarith [hh.1])) le_rfl
  have hu : U s h z ≤ U s h (z+h) :=
    min_le_min (max_le_max le_rfl (by linarith [hh.1])) le_rfl
  unfold P
  rcases hl.eq_or_lt with el|el
  · rw [el]
    rcases hu.eq_or_lt with eu|eu
    · rw [eu]; exact (sub_self _).le.trans (mul_nonneg hh.1.le score_nonneg)
    · linarith only [(high_active hs hh eu).2.2]
  · obtain ⟨_,h1,h2⟩ := low_active hs hh hz el
    rcases hu.eq_or_lt with eu|eu
    · rw [eu]; linarith only [h2]
    · exact ((not_lt.mpr h1.le) (high_active hs hh eu).2.1).elim

theorem bins {s h : ℝ} (hs : 0 ≤ s) (hh : Fine h) {q : ℕ} (he : q*h = 3) :
    (q:ℝ)*((lam+drift)/3)*f s ≤ ∑ j ∈ range q, score s h (j*h) := by
  have step (j : ℕ) (_hj : j ∈ range q) :
      P s h (((j+1:ℕ):ℝ)*h) - P s h (j*h) ≤ h*score s h (j*h) := by
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact step_bound hs hh (mul_nonneg (Nat.cast_nonneg _) hh.1.le)
  have ht := sum_le_sum step
  rw [sum_range_sub (fun j : ℕ => P s h (j*h)),Nat.cast_zero,zero_mul,he,← mul_sum] at ht
  apply le_of_mul_le_mul_left _ hh.1
  have hk : h * (q * ((lam+drift)/3) * f s) = (lam+drift)*f s := by
    calc
      _ = (q*h)*((lam+drift)/3)*f s := by ring
      _ = _ := by rw [he]; ring
  rw [hk]
  have hf := mul_le_mul_of_nonneg_left (f_bounds hs).2 (show 0 ≤ drift by norm_num [drift])
  linarith only [end_bounds hs hh,ht,hf]

end RainbowFour.Torus.Profile
