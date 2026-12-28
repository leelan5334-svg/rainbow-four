import RainbowFour.KBound

/-! A metric progression can reverse through the missing point.
Disjointness, congruence and the diameter bound suffice even then. -/
namespace RainbowFour.General
open Finset
open scoped Classical
noncomputable section
variable {k j d : ℕ} {v : ℕ → ℕ} {s : Finset ℕ}

/-- The surviving positions have time gaps one or two. -/
def Steps (k j d : ℕ) (v : ℕ → ℕ) : Prop :=
  ∀ i h : ℕ, (h=1 ∨ h=2) → i+h < k → i ≠ j → i+h ≠ j →
    gap (v i) (v (i+h)) = h*d

theorem mod_of_gap {a b l : ℕ} (e : gap a b = l*d) : a%d = b%d := by
  unfold gap at e
  rcases le_total a b with h|h
  · rw [show b = a+l*d by omega,Nat.add_mul_mod_self_right]
  rw [show a = b+l*d by omega,Nat.add_mul_mod_self_right]

theorem Steps.chain (hs : Steps k j d v) (i r : ℕ)
    (hi : i ≠ j) (hr : i+r < k) (hne : i+r ≠ j) :
    v i % d = v (i+r) % d ∧ gap (v i) (v (i+r)) ≤ r*d := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    by_cases hz : r = 0
    · subst r; simp [gap]
    obtain ⟨l,h,hh,hl,he⟩ :
        ∃ l h : ℕ, (h=1 ∨ h=2) ∧ i+l ≠ j ∧ l+h=r := by
      by_cases h : i+(r-1)=j
      · exact ⟨r-2,2,Or.inr rfl,by omega,by omega⟩
      exact ⟨r-1,1,Or.inl rfl,h,by omega⟩
    obtain ⟨hm,hg⟩ := ih l (by omega) (by omega) hl
    have step := hs (i+l) h hh (by omega) hl (by omega)
    rw [Nat.add_assoc,he] at step
    refine ⟨hm.trans (mod_of_gap step),?_⟩
    have em : r*d = l*d + h*d := by rw [← he,Nat.add_mul]
    unfold gap at hg step ⊢
    omega

theorem Steps.span (hs : Steps k j d v) (i t : ℕ)
    (hi : i < k) (ht : t < k) (hi' : i ≠ j) (ht' : t ≠ j) :
    v i % d = v t % d ∧ gap (v i) (v t) ≤ (k-1)*d := by
  rcases le_total i t with h|h
  · have hh := hs.chain i (t-i) hi' (by omega) (by omega)
    rw [Nat.add_sub_of_le h] at hh
    exact ⟨hh.1,hh.2.trans (Nat.mul_le_mul_right d (by omega))⟩
  have hh := hs.chain t (i-t) ht' (by omega) (by omega)
  rw [Nat.add_sub_of_le h] at hh
  rw [show gap (v i) (v t) = gap (v t) (v i) by unfold gap; omega]
  exact ⟨hh.1.symm,hh.2.trans (Nat.mul_le_mul_right d (by omega))⟩

/-- Map the k-1 distinct surviving values to their indices in the
progression starting at their minimum. The complement has size one. -/
theorem Steps.punctured (hs : Steps k j d v) (hk : 2 ≤ k) (hj : j < k)
    (hd : 0 < d) (mem : ∀ i < k, i ≠ j → v i ∈ s)
    (hinj : Set.InjOn v ↑((range k).erase j)) : Punctured k s := by
  let I := (range k).erase j
  have hI : I.card = k-1 := by
    rw [show I = (range k).erase j from rfl,card_erase_of_mem (mem_range.mpr hj),card_range]
  let T := I.image v
  have non : T.Nonempty := by
    apply card_pos.mp
    rw [show T = I.image v from rfl,card_image_of_injOn hinj,hI]
    omega
  let a := T.min' non
  obtain ⟨u,hu,eu⟩ := mem_image.mp (show a ∈ I.image v from T.min'_mem non)
  have iu := mem_erase.mp hu
  let f := fun i => (v i - a)/d
  have facts (i : ℕ) (hi : i ∈ I) : v i = a+f i*d ∧ f i < k := by
    obtain ⟨hn,hi'⟩ := mem_erase.mp hi
    have hle : a ≤ v i := T.min'_le _ (mem_image_of_mem v hi)
    have sp := hs.span u i (mem_range.mp iu.2) (mem_range.mp hi') iu.1 hn
    rw [eu] at sp
    have div : d ∣ v i - a := (Nat.modEq_iff_dvd' hle).mp sp.1
    have eq : f i*d = v i - a := by rw [mul_comm]; exact Nat.mul_div_cancel' div
    have hb := sp.2
    unfold gap at hb
    have hlt : f i*d < k*d := by
      rw [Nat.sub_mul,one_mul] at hb
      have : 0 < k*d := by positivity
      omega
    exact ⟨by omega,Nat.lt_of_mul_lt_mul_right hlt⟩
  have inj : Set.InjOn f ↑I := by
    intro i hi l hl e
    exact hinj hi hl (by rw [(facts _ hi).1,(facts _ hl).1,e])
  have sub : I.image f ⊆ range k := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact mem_range.mpr (facts _ hi).2
  have one : ((range k) \ I.image f).card = 1 := by
    rw [card_sdiff_of_subset sub,card_range,card_image_of_injOn inj,hI]
    omega
  obtain ⟨l,hl⟩ := card_eq_one.mp one
  have hl' : l ∈ (range k) \ I.image f := by rw [hl]; simp
  refine ⟨a,d,by omega,l,mem_range.mp (mem_sdiff.mp hl').1,?_⟩
  intro z hz hn
  have hz' : z ∈ I.image f := by
    by_contra e
    have ht := mem_sdiff.mpr ⟨mem_range.mpr hz,e⟩
    rw [hl] at ht
    exact hn (mem_singleton.mp ht)
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz'
  obtain ⟨hni,hik⟩ := mem_erase.mp hi
  refine ⟨v i,mem i (mem_range.mp hik) hni,?_⟩
  unfold term
  exact_mod_cast (facts i hi).1

end
end RainbowFour.General
