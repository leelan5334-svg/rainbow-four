import RainbowFour.Pattern

/-! Two separated copies of a punctured-progression-free set.
The proof compares consecutive terms with an adjacent retained reference pair. -/
namespace RainbowFour.General
open Finset
open scoped Classical
noncomputable section
variable {k m j : ℕ} {s : Finset ℕ}

private theorem low_relation {l x y z w h : ℕ} (hh : h=1 ∨ h=2)
    (hx : x%(3*l) < l) (hy : y%(3*l) < l) (hz : z%(3*l) < l)
    (hw : w%(3*l) < l) (e : x+h*y=z+h*w) :
    x%(3*l)+h*(y%(3*l)) = z%(3*l)+h*(w%(3*l)) := by
  have eq : (x%(3*l)+h*(y%(3*l)))%(3*l) = (z%(3*l)+h*(w%(3*l)))%(3*l) := by
    rw [Nat.mod_add_mod,Nat.mod_add_mod,← Nat.add_mod_mod x,← Nat.add_mod_mod z,
      Nat.mul_mod_mod,Nat.mul_mod_mod,Nat.add_mod_mod,Nat.add_mod_mod,e]
  rwa [Nat.mod_eq_of_lt (show x%(3*l)+h*(y%(3*l)) < 3*l by rcases hh with rfl|rfl <;> omega),
    Nat.mod_eq_of_lt (show z%(3*l)+h*(w%(3*l)) < 3*l by rcases hh with rfl|rfl <;> omega)] at eq

private theorem small_step (hk : 4 ≤ k) (hj : 0 < j) {a d : ℤ} {v : ℕ → ℕ}
    (hb : ∀ i < k, i ≠ j → v i < 4*m)
    (hv : ∀ i < k, i ≠ j → (v i:ℤ) = term a d i) :
    -(2*(m:ℤ)) < d ∧ d < 2*(m:ℤ) := by
  have hx := hb 0 (by omega) (by omega)
  have he := hv 0 (by omega) (by omega)
  simp only [term,Nat.cast_zero,zero_mul,add_zero] at he
  by_cases hj' : j = 2
  · have hb' := hb 3 (by omega) (by omega)
    have ha := hv 3 (by omega) (by omega)
    norm_num [term] at ha
    omega
  have hb' := hb 2 (by omega) (by omega)
  have ha := hv 2 (by omega) (by omega)
  norm_num [term] at ha
  omega

theorem two_copies (hk : 4 ≤ k) (m : ℕ) : Bk k m * 2 ≤ Bk k (m*4) := by
  obtain ⟨s,hs,hb,he⟩ := Bk_spec (k := k) (by omega) m
  let T := s ∪ s.image (fun x => x + 3*m)
  have disj : Disjoint s (s.image fun x => x + 3*m) := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨y,_,rfl⟩ := mem_image.mp hy
    have := hb _ hx
    omega
  have card : T.card = Bk k m * 2 := by
    unfold T
    rw [card_union_of_disjoint disj,
      card_image_of_injective _ (fun x y h => Nat.add_right_cancel h),he]
    omega
  have spec (x : ℕ) (hx : x ∈ T) :
      x%(3*m) ∈ s ∧ (x=x%(3*m) ∨ x=x%(3*m)+3*m) ∧ x<4*m := by
    rcases mem_union.mp hx with h|h
    · have := hb x h
      rw [Nat.mod_eq_of_lt (by omega : x < 3*m)]
      exact ⟨h,Or.inl rfl,by omega⟩
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    have := hb y hy
    rw [Nat.add_mod_right,Nat.mod_eq_of_lt (by omega : y < 3*m)]
    exact ⟨hy,Or.inr rfl,by omega⟩
  rw [← card]
  refine le_Bk ?_ (fun x hx => by have := (spec x hx).2.2; omega)
  intro h
  obtain ⟨a,d,hd,j,hj,hj',hit⟩ := normalized (by omega) h
  unfold Contains at hit
  choose! v hv hva using hit
  let y := fun i => v i % (3*m)
  have hy (i : ℕ) (hi : i < k) (hn : i ≠ j) : y i ∈ s := (spec _ (hv i hi hn)).1
  have tr := tracks_of_terms hk hj' hva
  obtain ⟨hr,hn,hn'⟩ := base_bounds hk hj'
  have tr' : Tracks k j y := by
    intro i l hl hi hj₁ hj₂
    exact low_relation hl (hb _ (hy _ hi hj₂)) (hb _ (hy _ (by omega) hn))
      (hb _ (hy _ (by omega) hj₁)) (hb _ (hy _ hr hn')) (tr i l hl hi hj₁ hj₂)
  apply hs
  refine punctured_of_tracks hj' hj tr' hy ?_
  have hsm := small_step (m := m) hk hj' (fun i hi hi' => (spec _ (hv i hi hi')).2.2) hva
  have hi := (spec _ (hv (base j) (by omega) hn)).2.1
  have hi' := (spec _ (hv _ hr hn')).2.1
  have diff : (v (base j+1):ℤ) = v (base j)+d := by
    rw [hva _ hr hn',hva _ (by omega) hn]
    simp only [term,Nat.cast_add,Nat.cast_one]
    ring
  unfold y
  omega

theorem amplify (hk : 4 ≤ k) (m i : ℕ) : Bk k m * 2^i ≤ Bk k (m*4^i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ,pow_succ,← mul_assoc,← mul_assoc]
    exact (Nat.mul_le_mul_right 2 ih).trans (two_copies hk _)

end
end RainbowFour.General
