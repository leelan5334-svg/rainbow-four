import RainbowFour.KGraph

/-! A local metric transfer theorem. It is enough to control equidistant
witnesses at distances strictly smaller than the number of marked positions. -/
namespace RainbowFour.General
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V U : Type*} {H : SimpleGraph V} {p : ℕ → V} {k L D : ℕ}

structure Window (H : SimpleGraph V) (p : ℕ → V) (L D : ℕ) : Prop where
  line : OnLine H p L
  outside : ∃ w, ∀ i < L, p i ≠ w
  mid : ∀ i < L, ∀ j < L, i ≠ j → ∀ w, H.dist (p i) w = H.dist (p j) w →
    H.dist (p i) w < L → ∃ t ≤ D, gap i j + 2*t = 2 * H.dist (p i) w

theorem window_of_segment (sg : Segment H p L D) :
    Window H (fun i => p (i+1)) L D := by
  refine ⟨?_,⟨p 0,?_⟩,?_⟩
  · intro i hi j hj
    rw [sg.line _ hi _ hj]
    unfold gap
    omega
  · intro i hi e
    have h := sg.line (i+1) hi 0 (Nat.zero_le _)
    rw [e,SimpleGraph.dist_self] at h
    unfold gap at h
    omega
  · intro i hi j hj hne w he _
    obtain ⟨t,ht,h⟩ := sg.mid (i+1) hi (j+1) hj (by omega) w he
    refine ⟨t,ht,?_⟩
    unfold gap at h ⊢
    omega

theorem Window.product (seg : Window H p L 0)
    (ht : H.Connected) {G : SimpleGraph U} (hg : G.Connected)
    (b : U) (bound : ∀ y, G.dist b y ≤ D) :
    Window (H □ G) (fun i => (p i,b)) L D := by
  obtain ⟨w,hw⟩ := seg.outside
  refine ⟨?_,⟨(w,b),fun i hi e => hw i hi (congrArg Prod.fst e)⟩,?_⟩
  · intro i hi j hj
    simp only [product_dist ht hg,seg.line i hi j hj,SimpleGraph.dist_self,add_zero]
  · rintro i hi j hj hne ⟨z,y⟩ he hl
    simp only [product_dist ht hg,add_left_inj] at he hl
    obtain ⟨t,ht',eq⟩ := seg.mid i hi j hj hne z he (by omega)
    refine ⟨G.dist b y,bound _,?_⟩
    simp only [product_dist ht hg]
    omega

private theorem dvd_gap {x y q : ℕ} (h : x%q = y%q) : q ∣ gap x y := by
  unfold gap
  rcases le_total x y with hle|hle
  · rw [Nat.sub_eq_zero_of_le hle,zero_add]
    exact (Nat.modEq_iff_dvd' hle).mp h
  rw [Nat.sub_eq_zero_of_le hle,add_zero]
  exact (Nat.modEq_iff_dvd' hle).mp h.symm

theorem Window.one_class [Fintype V] (win : Window H p L D) (hk : 4 ≤ k)
    {s : Finset ℕ} (free : ¬Punctured k s) (fits : ∀ x ∈ s, x < L)
    (same : ∀ x ∈ s, ∀ y ∈ s, x%(2*D+1)=y%(2*D+1)) :
    s.card + 2 ≤ awK k H := by
  have pi : Set.InjOn p ↑s := by
    intro x hx y hy he
    have e := win.line _ (fits x hx) _ (fits y hy)
    rw [he,SimpleGraph.dist_self] at e
    unfold gap at e
    omega
  obtain ⟨w,hw⟩ := win.outside
  have out : ∃ z, z ∉ s.image p := by
    refine ⟨w,?_⟩
    intro h
    obtain ⟨x,hx,he⟩ := mem_image.mp h
    exact hw _ (fits _ hx) he
  rw [← card_image_of_injOn pi]
  apply private_lower (by omega) out
  intro v d j hd hj inj step mem
  have src : ∀ i < k, i ≠ j → ∃ x ∈ s, p x = v i :=
    fun i hi hn => mem_image.mp (mem i hi hn)
  choose! x hx hv using src
  have xi : Set.InjOn x ↑((range k).erase j) := by
    intro a ha b hb e
    obtain ⟨ha',ha⟩ := mem_erase.mp ha
    obtain ⟨hb',hb⟩ := mem_erase.mp hb
    apply inj ha hb
    rw [← hv _ (mem_range.mp ha) ha',← hv _ (mem_range.mp hb) hb',e]
  obtain ⟨r,hr,hr₁,hr₂⟩ : ∃ r : ℕ, r+1<k ∧ r ≠ j ∧ r+1 ≠ j := by
    by_cases h : j ≤ 1
    · exact ⟨2,by omega,by omega,by omega⟩
    exact ⟨0,by omega,by omega,by omega⟩
  have straight (i : ℕ) (hi : i+1 < k) (hi₁ : i ≠ j) (hi₂ : i+1 ≠ j) :
      gap (x i) (x (i+1)) = d := by
    rw [← win.line _ (fits _ (hx i (by omega) hi₁)) _ (fits _ (hx _ hi hi₂)),
        hv i (by omega) hi₁,hv _ hi hi₂,step _ hi]
  have ref := straight r hr hr₁ hr₂
  have dd : 2*D+1 ∣ d := ref ▸ dvd_gap
    (same _ (hx r (by omega) hr₁) _ (hx _ hr hr₂))
  have dl : d < L := by
    have := fits _ (hx r (by omega) hr₁)
    have := fits _ (hx _ hr hr₂)
    unfold gap at ref
    omega
  have steps : Steps k j d x := by
    intro i l hl hi hi₁ hi₂
    rcases hl with rfl|rfl
    · simpa using straight i hi hi₁ hi₂
    have mi := hx i (by omega) hi₁
    have mi' := hx _ hi hi₂
    have he : x i ≠ x (i+2) := by
      intro e
      have := xi (mem_erase.mpr ⟨hi₁,mem_range.mpr (by omega)⟩)
        (mem_erase.mpr ⟨hi₂,mem_range.mpr hi⟩) e
      omega
    have h₁ : H.dist (p (x i)) (v (i+1)) = d := by
      rw [hv i (by omega) hi₁,step _ (by omega)]
    have h₂ : H.dist (p (x (i+2))) (v (i+1)) = d := by
      rw [hv _ hi hi₂,SimpleGraph.dist_comm]
      exact step (i+1) hi
    obtain ⟨t,ht,eq⟩ := win.mid _ (fits _ mi) _ (fits _ mi') he (v (i+1))
      (h₁.trans h₂.symm) (h₁.trans_lt dl)
    rw [h₁] at eq
    have dv := dvd_gap (same _ mi _ mi')
    have dz : 2*D+1 ∣ 2*t := (Nat.dvd_add_right dv).mp
      (eq.symm ▸ dvd_mul_of_dvd_right dd 2)
    have hz := Nat.eq_zero_of_dvd_of_lt dz (by omega)
    omega
  exact free (steps.punctured (by omega) hj hd hx xi)

/-- Split an extremal integer set into residue classes. On every class
the shift to the graph is a translation, so no scaling cost is hidden. -/
theorem Window.lower [Fintype V] (win : Window H p L D) (hk : 4 ≤ k) :
    Bk k L + 2*(2*D+1) ≤ (2*D+1) * awK k H := by
  obtain ⟨s,hs,hb,he⟩ := Bk_spec (k := k) (by omega) L
  let q := 2*D+1
  let R := fun i => s.filter fun x => x%q=i
  have bound (i : ℕ) (_ : i ∈ range q) : (R i).card + 2 ≤ awK k H := by
    have sub : R i ⊆ s := filter_subset _ _
    refine win.one_class hk ?_ (fun x hx => hb _ (sub hx)) ?_
    · rintro ⟨a,d,hd,j,hj,hit⟩
      apply hs
      refine ⟨a,d,hd,j,hj,?_⟩
      intro u hu hn
      obtain ⟨x,hx,e⟩ := hit u hu hn
      exact ⟨x,sub hx,e⟩
    · intro x hx y hy
      exact (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  have h := sum_le_sum bound
  rw [sum_add_distrib,sum_const,card_range,smul_eq_mul,sum_const,card_range,smul_eq_mul] at h
  have hr : s.card = ∑ i ∈ range q, (R i).card :=
    card_eq_sum_card_fiberwise (f := fun x => x%q)
      (fun x _ => mem_range.mpr (Nat.mod_lt _ (Nat.succ_pos _)))
  rw [← hr,he,Nat.mul_comm q 2] at h
  exact h

end
end RainbowFour.General
