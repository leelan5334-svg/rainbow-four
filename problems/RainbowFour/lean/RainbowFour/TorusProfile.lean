import RainbowFour.Torus

/-!
A short, exact subeigenfunction certificate. F is a primitive of f on [0,1].
All the facts used by the later finite counting argument are secant inequalities.
The proof uses rational operations only, without numerical integration.
-/
noncomputable section
namespace RainbowFour.Torus.Profile

def lam : ℝ := 2913/2500
def rate : ℝ := 971/2500
def drift : ℝ := 1/100000
def p : ℝ := 19/36
def a : ℝ := 247/648
def b : ℝ := 4921/11664
def slope : ℝ := (6/5)/lam
def offset : ℝ := (1+slope)/4
def t (x : ℝ) : ℝ := 19/10 - 18*x/5
def cap (x : ℝ) := min (4/3) (7/10+6*x/5)

def f0 (x : ℝ) := 1-offset+slope*x
def F0 (x : ℝ) := (1-offset)*x+slope*x^2/2
def M (x : ℝ) := (1-offset)*x^2/2+slope*x^3/6
def f2 (x : ℝ) := 1-F0 (t x)/(3*lam)
def chord := (f2 b - f0 a)/(b-a)
def f1 (x : ℝ) := f0 a + chord*(x-a)
def F1 (x : ℝ) := F0 a + f0 a*(x-a)+chord*(x-a)^2/2
def F2 (x : ℝ) := F1 b + (x-b) - (M (t b)-M (t x))/(3*lam*(18/5))
def F3 (x : ℝ) := F2 p + (x-p)
def f (x : ℝ) : ℝ := if x ≤ a then f0 x else if x ≤ b then f1 x else if x ≤ p then f2 x else 1
def F (x : ℝ) : ℝ := if x ≤ a then F0 x else if x ≤ b then F1 x else if x ≤ p then F2 x else F3 x

theorem knots : 0 < a ∧ a < b ∧ b < p ∧ p < 7/10 ∧
    t a = p ∧ t b = a ∧ t p = 0 := by norm_num [a,b,p,t]

theorem junctions : f0 a = f1 a ∧ f1 b = f2 b ∧ f2 p = 1 ∧
    F0 a = F1 a ∧ F1 b = F2 b ∧ F2 p = F3 p := by
  norm_num [f0,f1,f2,F0,F1,F2,F3,M,t,offset,slope,lam,chord,a,b,p]

lemma first {x : ℝ} (h : x ≤ a) : f x = f0 x ∧ F x = F0 x := by simp [f,F,h]

lemma second {x : ℝ} (l : a ≤ x) (h : x ≤ b) : f x = f1 x ∧ F x = F1 x := by
  rcases l.eq_or_lt with rfl|hl
  · exact ⟨(first le_rfl).1.trans junctions.1,(first le_rfl).2.trans junctions.2.2.2.1⟩
  · simp [f,F,not_le.mpr hl,h]

lemma third {x : ℝ} (l : b ≤ x) (h : x ≤ p) : f x = f2 x ∧ F x = F2 x := by
  have ha := knots.2.1
  rcases l.eq_or_lt with rfl|hl
  · exact ⟨(second ha.le le_rfl).1.trans junctions.2.1,
      (second ha.le le_rfl).2.trans junctions.2.2.2.2.1⟩
  · simp [f,F,not_le.mpr (ha.trans hl),not_le.mpr hl,h]

lemma last {x : ℝ} (l : p ≤ x) : f x = 1 ∧ F x = F3 x := by
  obtain ⟨_,ha,hb,_⟩ := knots
  rcases l.eq_or_lt with rfl|hl
  · exact ⟨(third hb.le le_rfl).1.trans junctions.2.2.1,
      (third hb.le le_rfl).2.trans junctions.2.2.2.2.2⟩
  · simp [f,F,not_le.mpr (ha.trans (hb.trans hl)),not_le.mpr (hb.trans hl),not_le.mpr hl]

def Sec (x y : ℝ) : Prop :=
  f x ≤ f y ∧ f x*(y-x) ≤ F y - F x ∧ F y - F x ≤ f y*(y-x)

lemma chain {x y z : ℝ} (hxy : x ≤ y) (hyz : y ≤ z) (h : Sec x y) (g : Sec y z) :
    Sec x z := by
  obtain ⟨h0,h1,h2⟩ := h
  obtain ⟨g0,g1,g2⟩ := g
  refine ⟨h0.trans g0,?_,?_⟩
  · linarith only [h1,g1,mul_le_mul_of_nonneg_right h0 (sub_nonneg.mpr hyz)]
  · linarith only [h2,g2,mul_le_mul_of_nonneg_right g0 (sub_nonneg.mpr hxy)]

lemma sec0 {x y : ℝ} (h : x ≤ y) (hy : y ≤ a) : Sec x y := by
  obtain ⟨ex,fx⟩ := first (h.trans hy)
  obtain ⟨ey,fy⟩ := first hy
  unfold Sec
  rw [ex,ey,fx,fy]
  have hs : 0 ≤ slope := by norm_num [slope,lam]
  unfold f0 F0
  have h1 := mul_nonneg hs (sq_nonneg (y-x))
  have h2 := mul_nonneg hs (sub_nonneg.mpr h)
  refine ⟨?_,?_,?_⟩ <;> linarith only [h1,h2]

lemma sec1 {x y : ℝ} (hx : a ≤ x) (h : x ≤ y) (hy : y ≤ b) : Sec x y := by
  obtain ⟨ex,fx⟩ := second hx (h.trans hy)
  obtain ⟨ey,fy⟩ := second (hx.trans h) hy
  unfold Sec
  rw [ex,ey,fx,fy]
  have hs : 0 ≤ chord := by norm_num [chord,f2,f0,F0,offset,slope,lam,t,a,b]
  unfold f1 F1
  have h1 := mul_nonneg hs (sq_nonneg (y-x))
  have h2 := mul_nonneg hs (sub_nonneg.mpr h)
  refine ⟨?_,?_,?_⟩ <;> linarith only [h1,h2]

lemma moments {u v : ℝ} (hu : 0 ≤ u) (h : u ≤ v) :
    F0 u ≤ F0 v ∧ F0 u*(v-u) ≤ M v - M u ∧ M v - M u ≤ F0 v*(v-u) := by
  have hc : 0 ≤ 1-offset := by norm_num [offset,slope,lam]
  have hs : 0 ≤ slope := by norm_num [slope,lam]
  have hv := hu.trans h
  have hh := sub_nonneg.mpr h
  have e₁ := mul_nonneg hc hh
  have e₂ := mul_nonneg hs (mul_nonneg (add_nonneg hu hv) hh)
  have e₃ := mul_nonneg hc (sq_nonneg (v-u))
  have e₄ := mul_nonneg hs (mul_nonneg hu (sq_nonneg (v-u)))
  have e₅ := mul_nonneg hs (mul_nonneg hv (sq_nonneg (v-u)))
  unfold F0 M
  refine ⟨?_,?_,?_⟩ <;> linarith only [e₁,e₂,e₃,e₄,e₅]

lemma sec2 {x y : ℝ} (hx : b ≤ x) (h : x ≤ y) (hy : y ≤ p) : Sec x y := by
  obtain ⟨ex,fx⟩ := third hx (h.trans hy)
  obtain ⟨ey,fy⟩ := third (hx.trans h) hy
  unfold Sec
  rw [ex,ey,fx,fy]
  have ht : 0 ≤ t y := by unfold t; unfold p at hy; linarith
  have hh : t y ≤ t x := by unfold t; linarith
  obtain ⟨h1,h2,h3⟩ := moments ht hh
  have d : t x - t y = (18/5)*(y-x) := by unfold t; ring
  rw [d] at h2 h3
  unfold f2 F2 lam
  ring_nf at h2 h3 ⊢
  refine ⟨?_,?_,?_⟩ <;> linarith only [h1,h2,h3]

lemma sec3 {x y : ℝ} (hx : p ≤ x) (h : x ≤ y) : Sec x y := by
  obtain ⟨ex,fx⟩ := last hx
  obtain ⟨ey,fy⟩ := last (hx.trans h)
  unfold Sec
  rw [ex,ey,fx,fy]
  unfold F3
  refine ⟨le_rfl,?_,?_⟩ <;> linarith

theorem secant {x y : ℝ} (h : x ≤ y) : Sec x y := by
  have top (z : ℝ) (hz : b ≤ z) (hzy : z ≤ y) : Sec z y := by
    by_cases h1 : y ≤ p
    · exact sec2 hz hzy h1
    by_cases h2 : z ≤ p
    · exact chain h2 (le_of_not_ge h1) (sec2 hz h2 le_rfl) (sec3 le_rfl (le_of_not_ge h1))
    · exact sec3 (le_of_not_ge h2) hzy
  have mid (z : ℝ) (hz : a ≤ z) (hzy : z ≤ y) : Sec z y := by
    by_cases h1 : y ≤ b
    · exact sec1 hz hzy h1
    by_cases h2 : z ≤ b
    · exact chain h2 (le_of_not_ge h1) (sec1 hz h2 le_rfl) (top b le_rfl (le_of_not_ge h1))
    · exact top z (le_of_not_ge h2) hzy
  by_cases h1 : y ≤ a
  · exact sec0 h h1
  by_cases h2 : x ≤ a
  · exact chain h2 (le_of_not_ge h1) (sec0 h2 le_rfl) (mid a le_rfl (le_of_not_ge h1))
  · exact mid x (le_of_not_ge h2) h

lemma f_zero : 2/5 ≤ f 0 ∧ F 0 = 0 := by
  obtain ⟨h,g⟩ := first knots.1.le
  rw [h,g]
  norm_num [f0,F0,offset,slope,lam]

lemma f_one : f 1 = 1 := (last (by norm_num [p])).1

lemma f_bounds {x : ℝ} (h : 0 ≤ x) : 0 ≤ f x ∧ f x ≤ 1 := by
  have h1 := (secant h).1
  have h2 := f_zero.1
  refine ⟨by linarith,?_⟩
  rcases le_total x 1 with hl|hl
  · exact (secant hl).1.trans_eq f_one
  · exact (last (le_trans (by norm_num [p]) hl)).1.le

lemma F_lip {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
    0 ≤ F y-F x ∧ F y-F x ≤ y-x := by
  obtain ⟨_,h1,h2⟩ := secant h
  exact ⟨(mul_nonneg (f_bounds hx).1 (sub_nonneg.mpr h)).trans h1,
    h2.trans (mul_le_of_le_one_left (sub_nonneg.mpr h) (f_bounds (hx.trans h)).2)⟩

lemma F_top {x : ℝ} (hx : p ≤ x) : F x = F 1 + x - 1 := by
  rw [(last hx).2,(last (show p ≤ 1 by norm_num [p])).2]
  unfold F3
  ring

def extra : ℝ := 3/200000

/-- A strict margin, evaluated by exact rational arithmetic. -/
theorem area : 3*lam/4 + extra ≤ F 1 := by
  rw [(last (show p ≤ 1 by norm_num [p])).2]
  norm_num [F3,F2,F1,F0,f0,f1,f2,M,t,offset,slope,lam,chord,a,b,p,extra]

def G (h : ℝ) := F (min h 1) + (F 1 - F (min 1 (4-3*h)))/3

lemma G_lo {h : ℝ} (hh : p ≤ h) (h1 : h ≤ 1) : G h = h+F 1-1 := by
  unfold G
  rw [min_eq_left h1,min_eq_left (show 1 ≤ 4-3*h by linarith),F_top hh]
  ring

lemma G_hi {h : ℝ} (h1 : 1 ≤ h) : G h = (4*F 1-F (4-3*h))/3 := by
  unfold G
  rw [min_eq_right h1,min_eq_right (show 4-3*h ≤ 1 by linarith)]
  ring

lemma first_bound {x : ℝ} (hx : 0 ≤ x) (h : x ≤ a) :
    lam*f x + extra ≤ G (cap x) := by
  have hc : cap x = 7/10+6*x/5 := by
    unfold cap
    apply min_eq_right
    unfold a at h
    linarith
  have hs : p ≤ 7/10+6*x/5 := by unfold p; linarith
  have ht : p ≤ 4-3*(7/10+6*x/5) := by unfold a at h; unfold p; linarith
  have he : G (cap x) = 7/10+6*x/5 + F 1 - 1 := by
    rw [hc]
    rcases le_total (7/10+6*x/5) 1 with h1|h1
    · exact G_lo hs h1
    · rw [G_hi h1,F_top ht]
      ring
  rw [he,(first h).1]
  have e : lam*f0 x = 7/10+6*x/5 + 3*lam/4-1 := by
    unfold f0 offset slope lam
    ring
  linarith only [e,area]

lemma top_bound {x : ℝ} (hx : b ≤ x) : lam*f x + extra ≤ G (cap x) := by
  have hp : 0 ≤ extra := by norm_num [extra]
  by_cases h : x ≤ p
  · have hc : cap x = 7/10+6*x/5 := by
      apply min_eq_right
      unfold p at h
      linarith
    have ht : t x ≤ a := by unfold b at hx; unfold t a; linarith
    have h1 : 1 ≤ 7/10+6*x/5 := by unfold b at hx; linarith
    rw [hc,G_hi h1,show 4-3*(7/10+6*x/5) = t x by unfold t; ring,
      (first ht).2,(third hx h).1]
    have e : lam*f2 x = lam - F0 (t x)/3 := by unfold f2 lam; ring
    linarith only [e,area,hp]
  · have h' : p ≤ x := le_of_not_ge h
    have hc : cap x = 4/3 := by apply min_eq_left; unfold p at h'; linarith
    rw [hc,G_hi (by norm_num : (1:ℝ) ≤ 4/3),show (4:ℝ)-3*(4/3) = 0 by norm_num,
      f_zero.2,(last h').1]
    linarith only [area,hp]

lemma middle_formula {x : ℝ} (hx : a ≤ x) (hy : x ≤ b) :
    f x = f1 x ∧ G (cap x) = (4*F 1-F (t x))/3 := by
  refine ⟨(second hx hy).1,?_⟩
  have hc : cap x = 7/10+6*x/5 := by apply min_eq_right; unfold b at hy; linarith
  have h1 : 1 ≤ 7/10+6*x/5 := by unfold a at hx; linarith
  rw [hc,G_hi h1,show 4-3*(7/10+6*x/5) = t x by unfold t; ring]

lemma middle_bound {x : ℝ} (hx : a ≤ x) (hy : x ≤ b) :
    lam*f x + extra ≤ G (cap x) := by
  have hab := knots.2.1
  have h0 := first_bound knots.1.le le_rfl
  have h1 := top_bound (le_refl b)
  obtain ⟨e0,g0⟩ := middle_formula le_rfl hab.le
  obtain ⟨e1,g1⟩ := middle_formula hab.le le_rfl
  obtain ⟨e,g⟩ := middle_formula hx hy
  rw [g0,e0] at h0
  rw [g1,e1] at h1
  rw [g,e]
  have hl := (secant (show t x ≤ t a by unfold t; linarith)).2.1
  have hr := (secant (show t b ≤ t x by unfold t; linarith)).2.2
  have el : t a - t x = (18/5)*(x-a) := by unfold t; ring
  have er : t x - t b = (18/5)*(b-x) := by unfold t; ring
  rw [el] at hl
  rw [er] at hr
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hab)
  have h2 := mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hy)
  have h3 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hx)
  have h4 := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hy)
  have h5 := mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hx)
  unfold f1 at h2 h3 ⊢
  linarith only [h2,h3,h4,h5]

theorem certificate {x : ℝ} (h : 0 ≤ x) :
    lam*f x + extra ≤ G (cap x) := by
  rcases le_total x a with ha|ha
  · exact first_bound h ha
  rcases le_total x b with hb|hb
  · exact middle_bound ha hb
  · exact top_bound hb

end RainbowFour.Torus.Profile
