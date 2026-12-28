import RainbowFour.Sampling

/-! Comparison with the extremal size of sets with no punctured 4-AP.
Both constants are absolute. This result uses no quantitative form of Roth. -/

namespace RainbowFour
open Finset
open scoped Classical
noncomputable section
namespace Restriction
variable {C : Type*} [DecidableEq C] {f : ℕ → C} {n i : ℕ}

/-- A scale for a frequency band. Bertrand keeps the modulus within
a factor two of 3n, and all translations are counted in the field. -/
theorem scale {t : ℕ} (ht : 0 < t) (hn : t ≤ n) :
    ∃ p m : ℕ, p.Prime ∧ 3*n < p ∧ 0 < m ∧ m*t ≤ n ∧ 3*(m-1) < p ∧
      24*t*(m-1) ≤ p-1 ∧ p ≤ 24*t*m := by
  obtain ⟨p,hp,hlo,hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (3*n) (by omega)
  let d := (p-1)/(24*t)
  have hl : 24*t*d ≤ p-1 := Nat.mul_div_le _ _
  have hu : p-1 < 24*t*(d+1) := Nat.lt_mul_div_succ _ (by positivity)
  have h₁ : d+1 ≤ 2*d ∨ d = 0 := by omega
  have h₂ : (d+1)*t ≤ n := by
    rcases h₁ with h₁|h₁
    · have hb : 24*t*d ≤ 6*n := by omega
      exact (Nat.mul_le_mul_right t h₁).trans (by nlinarith only [hb])
    · simpa [h₁] using hn
  refine ⟨p,d+1,hp,hlo,Nat.succ_pos _,h₂,?_,?_,by omega⟩
  · simp only [Nat.add_sub_cancel]
    nlinarith
  · simpa using hl

def level (f : ℕ → C) (n : ℕ) (c : C) := Nat.log 4 (fibre f n c).card

def colours (f : ℕ → C) (n i : ℕ) :=
  ((range n).image f).filter fun c => level f n c = i

theorem frequency {c : C} (hc : c ∈ colours f n i) :
    4^i ≤ (fibre f n c).card ∧ (fibre f n c).card ≤ 4*4^i := by
  obtain ⟨hc,he⟩ := mem_filter.mp hc
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hc
  have hpos : 0 < (fibre f n (f x)).card := card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
  rw [← he]
  refine ⟨Nat.pow_log_le_self _ hpos.ne',?_⟩
  simpa [level,pow_succ',Nat.succ_eq_add_one] using
    (Nat.lt_pow_succ_log_self (by decide : 1 < 4) (fibre f n (f x)).card).le

/-- The frequency-band estimate only needs a cap on isolated sets
and an amplification inequality for a monotone extremal function. -/
theorem level_bound_of_cap {b : ℕ → ℕ}
    (cap : ∀ (p m : ℕ) [Fact p.Prime], 3*n < p → 3*(m-1) < p → 0 < m →
      ∀ g : Map p, g.1 ≠ 0 → ∀ T : Finset ℕ, (∀ x ∈ T, Hit f n m g x) → T.card ≤ 2*b m)
    (copy : ∀ m i, m*4^i ≤ n → b m * 2^i ≤ b n) (i : ℕ) :
    (colours f n i).card * 2^i ≤ 96 * b n := by
  let T := colours f n i
  by_cases hT : T.Nonempty
  · obtain ⟨c,hc⟩ := hT
    have hn : 4^i ≤ n := (frequency hc).1.trans
      ((card_filter_le _ _).trans (card_range n).le)
    obtain ⟨p,m,hp,hpn,hm,hmn,hmp,budget,size⟩ :=
      scale (by positivity : 0 < 4^i) hn
    let _ : Fact p.Prime := ⟨hp⟩
    let S := (range n).filter fun x => f x ∈ T
    have hs : T.card * 4^i ≤ S.card := by
      have h₁ := sum_le_sum (s := T) (fun x hx => (frequency hx).1)
      simp only [sum_const,smul_eq_mul,fibre] at h₁
      rwa [sum_card_fiberwise_eq_card_filter] at h₁
    have hs' : S.card*m ≤ 4*p*b m := by
      refine double_count_of_cap hpn hmp budget (cap p m hpn hmp hm) ?_
      intro x hx
      obtain ⟨hx,hc'⟩ := mem_filter.mp hx
      exact ⟨mem_range.mp hx,(frequency hc').2⟩
    have hc' : T.card ≤ 96 * b m := by
      apply Nat.le_of_mul_le_mul_left _ hp.pos
      calc
        _ ≤ (24*4^i*m)*T.card := Nat.mul_le_mul_right _ size
        _ = 24*(T.card*4^i*m) := by ring
        _ ≤ 24*(4*p*b m) := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ hs).trans hs')
        _ = _ := by ring
    calc
      _ ≤ (96 * b m)*2^i := Nat.mul_le_mul_right _ hc'
      _ = 96*(b m * 2^i) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (copy m i hmn)
  · change T.card * 2^i ≤ _
    rw [not_nonempty_iff_eq_empty.mp hT,card_empty,zero_mul]
    exact Nat.zero_le _

theorem level_bound (h : Avoids f n) (i : ℕ) :
    (colours f n i).card * 2^i ≤ 96 * B n :=
  level_bound_of_cap (b := B)
    (fun _ _ _ hp hm hm' _ ha _ hits => isolated_bound h hp ha hm hm' hits)
    (fun m j hmn => (amplification m j).trans (B_mono hmn)) i

private theorem geometric (r : ℕ) (z : ℕ → ℕ) (b : ℕ) (h : ∀ i, z i * 2^i ≤ b) :
    ∑ i ∈ range r, z i ≤ 2*b := by
  induction r generalizing z b with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ']
    have h₀ := h 0
    simp only [pow_zero,mul_one] at h₀
    have ht : (∑ i ∈ range r, z (i+1)) ≤ 2*(b/2) := by
      apply ih (fun i => z (i+1)) (b/2)
      intro i
      have hu := h (i+1)
      rw [pow_succ,← mul_assoc] at hu
      exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr hu
    omega

theorem interval_of_levels {b : ℕ}
    (h : ∀ i, (colours f n i).card * 2^i ≤ 96 * b) :
    ((range n).image f).card ≤ 192 * b := by
  have hmap : Set.MapsTo (level f n) ↑((range n).image f) ↑(range (n+1)) := by
    intro c _
    have hc : (fibre f n c).card ≤ n := (card_filter_le _ _).trans (card_range n).le
    exact mem_range.mpr (Nat.lt_succ_of_le ((Nat.log_le_self _ _).trans hc))
  rw [card_eq_sum_card_fiberwise hmap]
  exact (geometric (n+1) (fun i => (colours f n i).card) _ h).trans
    (by omega)

/-- At most 192 B(n) colours on an interval with no rainbow progression. -/
theorem interval_bound (h : Avoids f n) :
    ((range n).image f).card ≤ 192 * B n :=
  interval_of_levels (level_bound h)

end Restriction

open Restriction
variable {V C : Type*} [DecidableEq C] {n : ℕ}

theorem punctured_line_bound {H : SimpleGraph V} {v : ℕ → V} {c : V → C}
    (h : ¬ Rainbow H c) (line : OnLine H v n) :
    ((range n).image (c ∘ v)).card ≤ 192 * B n :=
  interval_bound (avoids_on_line h line)

theorem comparison_upper (L : ℕ) : a L ≤ 1536 * B L + 3 := by
  apply aw_le (by omega)
  intro f hs
  by_contra h
  let R := fun i : Fin 4 × Fin 2 => (range L).image (f ∘ row L i.1 i.2)
  let Z := (univ : Finset (Fin 2)).image fun b => f (none,b)
  have sub : univ ⊆ Z ∪ univ.biUnion R := by
    intro c _
    obtain ⟨⟨x,b⟩,rfl⟩ := hs c
    rcases x with _|⟨i,j⟩
    · exact mem_union_left _ (mem_image.mpr ⟨b,mem_univ _,rfl⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨(i,b),mem_univ _,mem_image.mpr
        ⟨j.val,mem_range.mpr j.isLt,by simp [row]⟩⟩)
  have hr (i : Fin 4 × Fin 2) (_ : i ∈ univ) : (R i).card ≤ 192 * B L :=
    punctured_line_bound h (row_line edge_connected i.1 i.2)
  have hu := card_biUnion_le.trans (sum_le_sum hr)
  have hz : Z.card ≤ 2 := card_image_le.trans (by simp)
  have hc := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add hz hu))
  simp at hc
  omega

/-- Comparison with the extremal size for the two simultaneous equations. -/
theorem comparison (L : ℕ) : B L + 6 ≤ 3 * a L ∧ a L ≤ 1536 * B L + 3 :=
  ⟨comparison_lower L,comparison_upper L⟩

end
end RainbowFour
