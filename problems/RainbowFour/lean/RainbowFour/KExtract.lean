import RainbowFour.KComplete
import RainbowFour.Isolation

/-! Isolated representatives of colours yield a set avoiding every
punctured k-term progression. Only the source coordinates are halved. -/
namespace RainbowFour.General
open Finset Restriction
open scoped Classical
noncomputable section
variable {C : Type*} {f : ℕ → C} {k n m p : ℕ} [Fact p.Prime]
variable {g : Map p} {x y z w : ℕ} {S : Finset ℕ}

/-- Relations with a gap of one or two lift without modular wraparound. -/
theorem lift_rel {r : ℕ} (hr : r = 1 ∨ r = 2) (hp : 3*n < p) (ha : g.1 ≠ 0)
    (hx : Hit f n m g x) (hy : Hit f n m g y)
    (hz : Hit f n m g z) (hw : Hit f n m g w)
    (he : label g m x + r*label g m y = label g m z + r*label g m w) :
    x+r*y = z+r*w := by
  have hl : pos g x + r*pos g y = pos g z + r*pos g w := by
    have := hx.lo
    have := hy.lo
    have := hz.lo
    have := hw.lo
    unfold label at he
    rcases hr with rfl|rfl <;> omega
  have he' := congrArg (Nat.cast : ℕ → ZMod p) hl
  push_cast at he'
  simp only [pos_cast,mark] at he'
  have := hx.input
  have := hy.input
  have := hz.input
  have := hw.input
  apply cast_inj (p := p) (by rcases hr with rfl|rfl <;> omega)
    (by rcases hr with rfl|rfl <;> omega)
  apply mul_left_cancel₀ ha
  push_cast
  linear_combination he'

/-- On the image of an isolated set, a punctured progression pulls back
to a punctured progression in the original coordinates. -/
theorem pull (hk : 4 ≤ k) (hp : 3*n < p) (ha : g.1 ≠ 0)
    (hits : ∀ i ∈ S, Hit f n m g i) (h : Punctured k (S.image (label g m))) :
    Punctured k S := by
  obtain ⟨a,d,hd,j,hj,hj',hit⟩ := normalized (by omega) h
  have src : ∀ i < k, i ≠ j → ∃ x ∈ S, (label g m x : ℤ) = term a d i := by
    intro i hi hn
    obtain ⟨u,hu,he⟩ := hit i hi hn
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    exact ⟨x,hx,he⟩
  choose! v hv av using src
  have tr := tracks_of_terms (v := label g m ∘ v) hk hj' av
  obtain ⟨hr,hn,hn'⟩ := base_bounds hk hj'
  have tv : Tracks k j v := by
    intro i l hl hi hj₁ hj₂
    exact lift_rel hl hp ha (hits _ (hv _ hi hj₂)) (hits _ (hv _ (by omega) hn))
      (hits _ (hv _ (by omega) hj₁)) (hits _ (hv _ hr hn')) (tr i l hl hi hj₁ hj₂)
  refine punctured_of_tracks hj' hj tv hv ?_
  intro e
  have h₀ := av (base j) (by omega) hn
  have h₁ := av _ hr hn'
  rw [e,term_step] at h₁
  omega

theorem isolated_free (hk : 4 ≤ k) (h : Avoid k n f) (hp : 3*n < p) (ha : g.1 ≠ 0)
    (hm : 3*(m-1) < p) (hits : ∀ i ∈ S, Hit f n m g i)
    (side : ∀ i ∈ S, ∀ j ∈ S, (2*i < n ↔ 2*j < n)) :
    ¬ Punctured k (S.image (label g m)) := by
  intro bad
  obtain ⟨a,d,hd,j,hj,hj',hit⟩ := normalized (by omega) (pull hk hp ha hits bad)
  have hb (i : ℕ) (hi : i ∈ S) : i < n := (hits i hi).input
  obtain ⟨w,hw,hfull,x,hx,y,hy,z,hz,eq⟩ := complete hk hj' hj hd hit hb side
  have hw' := in_margin hm (hits _ hx) (hits _ hy) (hits _ hz) eq
  have sub : insert w S ⊆ range n := by
    intro t ht
    rcases mem_insert.mp ht with rfl|ht
    · exact mem_range.mpr hw
    exact mem_range.mpr (hb t ht)
  apply h _ sub _ hfull
  intro i hi j hj e
  have sm (u : ℕ) (hu : u ∈ insert w S) : pos g u ≤ 3*(m-1) := by
    rcases mem_insert.mp hu with rfl|hu
    · exact hw'
    have := (hits u hu).hi
    omega
  rcases mem_insert.mp hi with rfl|hi
  · rcases mem_insert.mp hj with rfl|hj
    · rfl
    exact ((hits _ hj).unique _ hw hw' e.symm).symm
  exact (hits i hi).unique _ (mem_range.mp (sub hj)) (sm _ hj) e

theorem cap (hk : 4 ≤ k) (h : Avoid k n f) (hp : 3*n < p) (ha : g.1 ≠ 0)
    (hm : 3*(m-1) < p) (hm' : 0 < m) (hits : ∀ i ∈ S, Hit f n m g i) :
    S.card ≤ 2 * Bk k m := by
  have half (T : Finset ℕ) (sub : T ⊆ S) (side : ∀ i ∈ T, ∀ j ∈ T, (2*i < n ↔ 2*j < n)) :
      T.card ≤ Bk k m := by
    have hv := fun i hi => hits i (sub hi)
    have hinj : Set.InjOn (label g m) ↑T :=
      fun x hx y hy => (hv x hx).label_inj (hv y hy) (by omega) ha
    rw [← card_image_of_injOn hinj]
    apply le_Bk (isolated_free hk h hp ha hm hv side)
    intro a ham
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ham
    have := (hv x hx).hi
    unfold label
    omega
  have h₁ := half (S.filter (fun x => 2*x < n)) (filter_subset _ _)
    (fun _ hi _ hj => iff_of_true (mem_filter.mp hi).2 (mem_filter.mp hj).2)
  have h₂ := half (S.filter (fun x => ¬ 2*x < n)) (filter_subset _ _)
    (fun _ hi _ hj => iff_of_false (mem_filter.mp hi).2 (mem_filter.mp hj).2)
  have ht := card_filter_add_card_filter_not (s := S) (fun x => 2*x < n)
  omega

end
end RainbowFour.General
