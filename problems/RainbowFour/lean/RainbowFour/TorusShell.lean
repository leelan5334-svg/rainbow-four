import RainbowFour.TorusMass
import RainbowFour.TorusDistance

/-! A finite, deterministic separation argument for ternary averages. A shell
excludes all nonconstant triples, including triples with repeated terms. -/
noncomputable section
namespace RainbowFour.Torus
open Finset Profile
open scoped Classical

def AverageFree (S : Finset ℕ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ∀ w ∈ S, x+y+z=3*w → x=w ∧ y=w ∧ z=w

def A (N : ℕ) : ℕ := ((range N).powerset.filter AverageFree).sup card

theorem average_free_clean {S : Finset ℕ} (h : AverageFree S) : Clean S := by
  constructor
  · intro x hx y hy z hz he
    exact (h x hx y hy z hz z hz (by omega)).1
  · intro x hx y hy z hz he
    exact (h x hx y hy y hy z hz (by omega)).1

theorem A_le_B (N : ℕ) : A N ≤ B N := by
  unfold A
  apply Finset.sup_le
  intro S hS
  obtain ⟨hs,h⟩ := mem_filter.mp hS
  exact (average_free_clean h).le_B fun _ hx => mem_range.mp (mem_powerset.mp hs hx)

variable {d m N b : ℕ}

abbrev Labels (d m : ℕ) := ℕ → Fin m → Fin d → ℝ

def total (z : Labels d m) (x : ℕ) : ℝ := ∑ j, energy d (z x j)

def scale (d b : ℕ) := 12*penalty^d*(b:ℝ)^2

def bin (b : ℕ) (z : Labels d m) (x : ℕ) : ℕ := ⌊scale d b * total z x⌋₊

def Valid (b : ℕ) (S : Finset ℕ) (c : Fin m → Fin d → ℝ) (z : Labels d m) :=
  ∀ n ∈ S, ∀ j, Good d 1 (fun i => orbit b n j i + c j i) (z n j)

lemma penalty_one : 1 ≤ penalty := by linarith [penalty_spec.1]

lemma scale_pos (d : ℕ) (hb : 1 ≤ b) : 0 < scale d b := by
  have h : 0 < penalty := by linarith [penalty_one]
  unfold scale
  positivity

lemma total_range {S : Finset ℕ} {c : Fin m → Fin d → ℝ} {z : Labels d m}
    (hv : Valid b S c z) {x : ℕ} (hx : x ∈ S) :
    0 ≤ total z x ∧ total z x ≤ 2*m := by
  refine ⟨sum_nonneg (fun j _ => (energy_bounds (hv x hx j)).1),?_⟩
  have h := sum_le_sum (s := (univ : Finset (Fin m))) fun j _ => (energy_bounds (hv x hx j)).2
  simpa [total,mul_comm] using h

lemma shell_pair {S : Finset ℕ} {c : Fin m → Fin d → ℝ} {z : Labels d m}
    (hd : 0 < d) (hb : 1 ≤ b) (hN : N ≤ b^(d*m)) (hs : S ⊆ range N) (hv : Valid b S c z)
    {x y u w l : ℕ} (hx : x ∈ S) (hy : y ∈ S) (hu : u ∈ S) (hw : w ∈ S)
    (bx : bin b z x = l) (by' : bin b z y = l) (bu : bin b z u = l) (bw : bin b z w = l)
    (he : x+y+u=3*w) : x = y := by
  by_contra hne
  obtain ⟨j,i,hf⟩ := orbit_far hd hb hN (mem_range.mp (hs hx)) (mem_range.mp (hs hy)) hne c
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hp : (0:ℝ) < b := by linarith
  have hh := separated (hv x hx j) (hv y hy j) (by positivity : (0:ℝ) ≤ 1/b)
    (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) hb' |>.trans (by norm_num)) i hf
  have hj : cost d (z x j) (z y j) ≤ ∑ k, cost d (z x k) (z y k) :=
    single_le_sum (f := fun k => cost d (z x k) (z y k)) (fun k _ =>
      (cost_bounds (hv x hx k) (hv y hy k)).1) (mem_univ j)
  have hgap := sum_le_sum (s := (univ : Finset (Fin m))) fun k _ =>
    weighted_gap (hv x hx k) (hv y hy k) (hv u hu k) (hv w hw k) (orbit_average c k he)
  rw [← mul_sum,sum_sub_distrib,sum_add_distrib,sum_add_distrib,← mul_sum] at hgap
  have hpen := pow_nonneg (show 0 ≤ penalty by linarith [penalty_one]) d
  have hf' := hh.trans (mul_le_mul_of_nonneg_left (hj.trans hgap) hpen)
  rw [div_pow,one_pow,div_le_iff₀ (by positivity)] at hf'
  have hlo : 3 ≤ scale d b*(total z x+total z y+total z u-3*total z w) := by
    unfold scale total
    linarith only [hf']
  have hr {v : ℕ} (h : bin b z v = l) : scale d b * total z v < l+1 := by
    rw [← h]
    exact Nat.lt_floor_add_one _
  have hw' : (l:ℝ) ≤ scale d b * total z w := by
    rw [← bw]
    exact Nat.floor_le (mul_nonneg (scale_pos d hb).le (total_range hv hw).1)
  linarith only [hlo,hr bx,hr by',hr bu,hw']

theorem shell_free {S : Finset ℕ} {c : Fin m → Fin d → ℝ} {z : Labels d m}
    (hd : 0 < d) (hb : 1 ≤ b) (hN : N ≤ b^(d*m)) (hs : S ⊆ range N) (hv : Valid b S c z)
    (l : ℕ) : AverageFree (S.filter fun x => bin b z x = l) := by
  intro x hx y hy u hu w hw he
  obtain ⟨hx,bx⟩ := mem_filter.mp hx
  obtain ⟨hy,by'⟩ := mem_filter.mp hy
  obtain ⟨hu,bu⟩ := mem_filter.mp hu
  obtain ⟨hw,bw⟩ := mem_filter.mp hw
  have h1 := shell_pair hd hb hN hs hv hx hy hu hw bx by' bu bw he
  have h2 := shell_pair hd hb hN hs hv hx hu hy hw bx bu by' bw (by omega)
  omega

theorem finite_raw (hd : 0 < d) (hr : Rich d) (hb : 1 ≤ b) (hN : N ≤ b^(d*m)) :
    (N:ℝ)*(4^m*rate^(d*m)) ≤ (2*m*scale d b+1)*A N := by
  obtain ⟨c,S,hs,hcard,hw⟩ := selection hr N m (fun n => orbit b n)
  let z : Labels d m := fun n j =>
    if h : n ∈ S then (hw n h j).choose else 0
  have hv : Valid b S c z := by
    intro n hn j
    simpa [z,hn] using (hw n hn j).choose_spec
  let r := ⌊2*m*scale d b⌋₊ + 1
  have hmap : Set.MapsTo (bin b z) ↑S ↑(range r) := by
    intro x hx
    apply mem_range.mpr
    apply Nat.lt_succ_of_le
    apply Nat.floor_mono
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (total_range hv hx).2 (scale_pos d hb).le
  have hf (l : ℕ) (_ : l ∈ range r) : (S.filter fun x => bin b z x = l).card ≤ A N := by
    apply le_sup (f := card)
    exact mem_filter.mpr ⟨mem_powerset.mpr ((filter_subset _ _).trans hs),
      shell_free hd hb hN hs hv l⟩
  have hsize : S.card ≤ r * A N := by
    rw [card_eq_sum_card_fiberwise hmap]
    simpa using sum_le_sum hf
  have hsize' : (S.card:ℝ) ≤ r*(A N:ℝ) := by exact_mod_cast hsize
  refine hcard.trans (hsize'.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)))
  unfold r
  rw [Nat.cast_add,Nat.cast_one]
  exact add_le_add_left (Nat.floor_le (mul_nonneg (by positivity) (scale_pos d hb).le)) 1

/-- A block constant independent of the interval length. -/
def loss (d : ℕ) := 24*penalty^d+1

lemma loss_pos (d : ℕ) : 0 < loss d := by
  have h : 0 < penalty := by linarith [penalty_one]
  unfold loss
  positivity

lemma square_le_four_pow (m : ℕ) : ((m:ℝ)+1)^2 ≤ 4^m := by
  have ht : (m:ℝ)+1 ≤ 2^m := by exact_mod_cast (show m+1 ≤ 2^m from Nat.lt_two_pow_self)
  calc
    _ ≤ ((2:ℝ)^m)^2 := pow_le_pow_left₀ (by positivity) ht 2
    _ = _ := by rw [← pow_mul,mul_comm m 2,pow_mul]; norm_num

theorem finite_bound (hd : 0 < d) (hr : Rich d) (hb : 1 ≤ b) (hN : N ≤ b^(d*m)) :
    ((m:ℝ)+1)*N*rate^(d*m) ≤ loss d*(b:ℝ)^2*A N := by
  have ht := finite_raw hd hr hb hN
  have hp : 0 ≤ penalty^d := pow_nonneg (by linarith [penalty_one]) _
  have hh : 1 ≤ (b:ℝ)^2 := one_le_pow₀ (by exact_mod_cast hb)
  have hw : 2*m*scale d b+1 ≤ ((m:ℝ)+1)*loss d*b^2 := by
    unfold scale loss
    linarith only [hh,mul_nonneg hp (sq_nonneg (b:ℝ)),mul_nonneg
      (Nat.cast_nonneg m : 0 ≤ (m:ℝ)) (sq_nonneg (b:ℝ))]
  have hr' : 0 < rate := by norm_num [rate]
  have hs := mul_le_mul_of_nonneg_right (square_le_four_pow m)
    (show 0 ≤ (N:ℝ)*rate^(d*m) by positivity)
  have he := ht.trans (mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg _))
  apply le_of_mul_le_mul_left _ (show 0 < (m:ℝ)+1 by positivity)
  linarith only [hs,he]

end RainbowFour.Torus
