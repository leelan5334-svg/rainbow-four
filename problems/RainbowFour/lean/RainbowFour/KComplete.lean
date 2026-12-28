import RainbowFour.Pattern

/-! Completing a missing term in the source interval. If the known terms lie
in one half, one of the two endpoint extensions always stays in the interval. -/
namespace RainbowFour.General
open Finset
open scoped Classical
noncomputable section
variable {k n j : ℕ} {a d : ℤ} {s : Finset ℕ}

theorem term_step (a d : ℤ) (i : ℕ) :
    term a d (i+1) = term a d i + d := by
  simp only [term,Nat.cast_add,Nat.cast_one]
  ring

private theorem pre_step (a d : ℤ) (hj : 0 < j) :
    term a d (j-1) + d = term a d j := by
  rw [← term_step,Nat.sub_add_cancel hj]

/-- The new point is a signed sum of three old points. This also controls
its position after applying an affine permutation. -/
theorem complete (hk : 4 ≤ k) (hj : 0 < j) (hj' : j < k) (hd : d ≠ 0)
    (hit : ∀ i < k, i ≠ j → Contains s (term a d i))
    (hb : ∀ x ∈ s, x < n)
    (side : ∀ x ∈ s, ∀ y ∈ s, (2*x < n ↔ 2*y < n)) :
    ∃ w < n, Full k (insert w s) ∧ ∃ x ∈ s, ∃ y ∈ s, ∃ z ∈ s, w+z = x+y := by
  obtain ⟨hr,hr₁,hr₂⟩ := base_bounds hk hj
  obtain ⟨x,hx,ex⟩ := hit (j-1) (by omega) (by omega)
  obtain ⟨u,hu,eu⟩ := hit (base j) (by omega) hr₁
  obtain ⟨v,hv,ev⟩ := hit (base j+1) hr hr₂
  have diff : (v:ℤ) = u+d := by rw [ev,eu,term_step]
  have last : term a d j = (x:ℤ)+d := by rw [ex,pre_step a d hj]
  have bx := hb x hx
  by_cases in_bounds : 0 ≤ term a d j ∧ term a d j < (n:ℤ)
  · let w := (term a d j).toNat
    have hw : (w:ℤ) = term a d j := Int.toNat_of_nonneg in_bounds.1
    refine ⟨w,by omega,⟨a,d,hd,?_⟩,x,hx,v,hv,u,hu,by omega⟩
    intro i hi
    by_cases e : i = j
    · subst i; exact ⟨w,mem_insert_self _ _,hw⟩
    obtain ⟨z,hz,ez⟩ := hit i hi e
    exact ⟨z,mem_insert_of_mem hz,ez⟩
  have he : j+1 = k := by
    by_contra hne
    obtain ⟨y,hy,ey⟩ := hit (j+1) (by omega) (by omega)
    rw [term_step] at ey
    have := hb y hy
    omega
  obtain ⟨y,hy,ey⟩ := hit 0 (by omega) (by omega)
  obtain ⟨y',hy',ey'⟩ := hit (0+1) (by omega) (by omega)
  obtain ⟨x',hx',ex'⟩ := hit (j-2) (by omega) (by omega)
  have start : (y:ℤ) = a := by simpa [term] using ey
  have next : (y':ℤ) = y+d := by rw [ey',ey,term_step]
  have prev : (x:ℤ) = x'+d := by
    rw [ex,ex',← term_step,show j-2+1=j-1 by omega]
  have by₀ := hb y hy
  have by₁ := hb y' hy'
  have bx₁ := hb x' hx'
  have same := side x hx y hy
  have good : 0 ≤ a-d ∧ a-d < n := by omega
  let w := (a-d).toNat
  have hw : (w:ℤ) = a-d := Int.toNat_of_nonneg good.1
  refine ⟨w,by omega,⟨a-d,d,hd,?_⟩,y,hy,u,hu,v,hv,by omega⟩
  intro i hi
  cases i with
  | zero => exact ⟨w,mem_insert_self _ _,by simpa [term] using hw⟩
  | succ i =>
    obtain ⟨z,hz,ez⟩ := hit i (by omega) (by omega)
    refine ⟨z,mem_insert_of_mem hz,?_⟩
    rw [ez,term_step]
    unfold term
    ring

end
end RainbowFour.General
