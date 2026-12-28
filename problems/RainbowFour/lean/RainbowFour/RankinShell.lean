import RainbowFour.RankinNorm

/-! Count a dense translated layer in a digit box. Translation by M before
subtracting the selected radius keeps all counting in the natural numbers. -/

noncomputable section
namespace RainbowFour.Rankin
open Finset

variable {D M m B N d : ℕ} {F : Family} {R : Finset ℕ}

lemma weight_bound {x : Fin m → ℕ} (hx : x ∈ Behrend.box m D) :
    weight x ≤ m*D^2 := by
  calc
    _ ≤ ∑ _ : Fin m, D^2 := sum_le_sum fun l _ =>
      Nat.pow_le_pow_left (Behrend.mem_box.mp hx l).le 2
    _ = m*D^2 := by simp

lemma largest_fiber {α : Type*} (S : Finset α) (f : α → ℕ) (hN : 0 < N)
    (hf : ∀ x ∈ S, f x < N) :
    ∃ t < N, S.card ≤ N * (S.filter fun x => f x = t).card := by
  let g := fun t => (S.filter fun x => f x = t).card
  obtain ⟨t,ht,he⟩ := exists_mem_eq_sup (range N) (nonempty_range_iff.mpr hN.ne') g
  refine ⟨t,mem_range.mp ht,?_⟩
  calc
    S.card = ∑ i ∈ range N, g i :=
      card_eq_sum_card_fiberwise (f := f) (fun x hx => mem_range.mpr (hf x hx))
    _ ≤ ∑ _i ∈ range N, g t := sum_le_sum fun i hi => (le_sup (f := g) hi).trans_eq he
    _ = N * g t := by rw [sum_const,card_range,smul_eq_mul]

/-- The factor two counts all possible translations. For a given translation
there is at most one selected radius per vector. -/
theorem translated_layer (hM : m*D^2 < M) (hR : R ⊆ range M) :
    ∃ (V : Finset (Fin m → ℕ)) (t : ℕ), V ⊆ Behrend.box m D ∧
      (∀ x ∈ V, ∃ y ∈ R, weight x + M = t + y) ∧
      D^m * R.card ≤ 2*M * V.card := by
  let S := Behrend.box m D ×ˢ R
  let f := fun p : (Fin m → ℕ) × ℕ => weight p.1 + M - p.2
  have parts (p) (hp : p ∈ S) : p.1 ∈ Behrend.box m D ∧ p.2 ∈ R ∧ p.2 < M := by
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    exact ⟨hx,hy,mem_range.mp (hR hy)⟩
  have hf (p) (hp : p ∈ S) : f p < 2*M := by
    have := weight_bound (parts p hp).1
    unfold f
    omega
  obtain ⟨t,_,ht⟩ := largest_fiber S f (by omega : 0 < 2*M) hf
  let U := S.filter fun p => f p = t
  have spec (p) (hp : p ∈ U) :
      p.1 ∈ Behrend.box m D ∧ p.2 ∈ R ∧ weight p.1 + M = t + p.2 := by
    obtain ⟨hs,he⟩ := mem_filter.mp hp
    obtain ⟨hx,hy,hb⟩ := parts p hs
    unfold f at he
    exact ⟨hx,hy,by omega⟩
  have inj : Set.InjOn Prod.fst (U : Set ((Fin m → ℕ) × ℕ)) := by
    intro p hp q hq he
    have ep := (spec p hp).2.2
    have eq := (spec q hq).2.2
    rw [he] at ep
    exact Prod.ext he (by omega)
  refine ⟨U.image Prod.fst,t,?_,?_,?_⟩
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact (spec p hp).1
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact ⟨p.2,(spec p hp).2⟩
  rw [card_image_of_injOn inj]
  simpa only [S,card_product,Behrend.card_box] using ht

/-- One full Rankin step as a finite cardinal inequality. -/
theorem density_step (hF : ∀ I ∈ F, d < I.card)
    (lift : ∀ I ∈ F, Lifts I d B D) (hB : D ≤ B) (hN : B^m ≤ N)
    (hM : m*D^2 < M) (hr : R ⊆ range M) (hR : Flat F (2*d) R) :
    ∃ S ⊆ range N, Flat F d S ∧ D^m * R.card ≤ 2*M * S.card := by
  obtain ⟨V,t,hV,hs,hn⟩ := translated_layer hM hr
  have hd (x) (hx : x ∈ V) := Behrend.mem_box.mp (hV hx)
  have hb (x) (hx : x ∈ V) (l) : x l < B := (hd x hx l).trans_le hB
  refine ⟨encoded B V,?_,flat_from_radii hF lift hR hd hs,?_⟩
  · intro x hx
    have h := encoded_fits (F := V) (q := 1) (B := B)
      (fun u hu i => by rw [one_mul]; exact hb u hu i) x hx
    rw [one_mul] at h
    exact mem_range.mpr (h.trans hN)
  rwa [encoded_card hb]

end RainbowFour.Rankin
