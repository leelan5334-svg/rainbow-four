import RainbowFour.KTransfer

/-! The comparison for arbitrary numbers of arms and arbitrary connected
finite second factors. Also identify the two length-four definitions. -/
namespace RainbowFour.General
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V C A U : Type*} {H : SimpleGraph V} {G : SimpleGraph U} {k L D : ℕ}

theorem spider_upper [DecidableEq A] [Nonempty A] [Fintype A] [Fintype U]
    (hk : 4 ≤ k) (hg : G.Connected) (L : ℕ) :
    awK k (spider A L □ G) ≤ Fintype.card U * (1 + 192 * Fintype.card A * Bk k L) + 1 := by
  let Z : Finset (Vertex A L × U) := univ.image (fun b => (none,b))
  let p := fun i : A × U => row L i.1 i.2
  have cover : ∀ x : Vertex A L × U, x ∈ Z ∨ ∃ i j, j < L ∧ p i j = x := by
    rintro ⟨(_|⟨a,j⟩),b⟩
    · exact Or.inl (mem_image.mpr ⟨b,mem_univ _,rfl⟩)
    exact Or.inr ⟨(a,b),j.val,j.isLt,by simp [p,row]⟩
  have c := cover_upper (H := spider A L □ G) hk L Z p (fun _ => L)
    (fun _ => le_rfl) (fun i => row_line hg i.1 i.2) cover
  have hz : Z.card ≤ Fintype.card U := card_image_le.trans (card_univ.le)
  rw [Fintype.card_prod] at c
  refine c.trans ?_
  calc
    _ ≤ Fintype.card U + Fintype.card A * Fintype.card U * (192*Bk k L) + 1 :=
      Nat.add_le_add_right (Nat.add_le_add_right hz _) _
    _ = _ := by ring

theorem spider_product [DecidableEq A] [Nonempty A] [Fintype A] [Fintype U]
    (hk : 4 ≤ k) (hg : G.Connected) (a : A) (b : U)
    (bound : ∀ y, G.dist b y ≤ D) (L : ℕ) :
    Bk k L + 2*(2*D+1) ≤ (2*D+1) * awK k (spider A L □ G) ∧
    awK k (spider A L □ G) ≤ Fintype.card U * (1 + 192 * Fintype.card A * Bk k L) + 1 := by
  have seg := (spider_segment a L).product (spider_connected _ _) hg b bound
  exact ⟨(window_of_segment seg).lower hk,spider_upper hk hg L⟩

theorem clean_iff {s : Finset ℕ} : Clean s ↔ ¬Punctured 4 s := by
  constructor
  · intro h bad
    obtain ⟨a,d,hd,j,hj,hj',hit⟩ := normalized (by decide) bad
    obtain ⟨x,hx,ex⟩ := hit 0 (by decide) (by omega)
    interval_cases j
    · obtain ⟨y,hy,ey⟩ := hit 2 (by decide) (by decide)
      obtain ⟨z,hz,ez⟩ := hit 3 (by decide) (by decide)
      norm_num [term] at ex ey ez
      have := h.three x hx z hz y hy (by omega)
      omega
    · obtain ⟨y,hy,ey⟩ := hit 1 (by decide) (by decide)
      obtain ⟨z,hz,ez⟩ := hit 3 (by decide) (by decide)
      norm_num [term] at ex ey ez
      have := h.three z hz x hx y hy (by omega)
      omega
    · obtain ⟨y,hy,ey⟩ := hit 1 (by decide) (by decide)
      obtain ⟨z,hz,ez⟩ := hit 2 (by decide) (by decide)
      norm_num [term] at ex ey ez
      have := h.two x hx z hz y hy (by omega)
      omega
  · intro h
    constructor
    · intro x hx y hy z hz eq
      by_contra ne
      apply h
      refine ⟨x,(z:ℤ)-x,by omega,3,by decide,?_⟩
      intro i hi hn
      interval_cases i
      · exact ⟨x,hx,by norm_num [term]⟩
      · exact ⟨z,hz,by norm_num [term]⟩
      · exact ⟨y,hy,by norm_num [term]; omega⟩
      · contradiction
    · intro x hx y hy z hz eq
      by_contra ne
      apply h
      refine ⟨x,(y:ℤ)-z,by omega,1,by decide,?_⟩
      intro i hi hn
      interval_cases i
      · exact ⟨x,hx,by norm_num [term]⟩
      · contradiction
      · exact ⟨z,hz,by norm_num [term]; omega⟩
      · exact ⟨y,hy,by norm_num [term]; omega⟩

theorem four_B (n : ℕ) : Bk 4 n = B n := by
  apply Nat.le_antisymm
  · obtain ⟨s,hs,hb,he⟩ := Bk_spec (k := 4) (by decide) n
    exact he.symm.le.trans ((clean_iff.mpr hs).le_B hb)
  obtain ⟨s,hs,hb,he⟩ := B_spec n
  exact he.symm.le.trans (le_Bk (clean_iff.mp hs) hb)

theorem four_rainbow (hc : H.Connected) {f : V → C} : RainbowK 4 H f ↔ Rainbow H f := by
  constructor
  · rintro ⟨v,d,_,inj,step⟩
    have diff (i j : ℕ) (hi : i < 4) (hj : j < 4) (hne : i ≠ j) :
        f (v i) ≠ f (v j) := fun e => hne (inj (mem_range.mpr hi) (mem_range.mpr hj) e)
    refine ⟨v 0,v 1,v 2,v 3,?_,(step 0 (by decide)).trans (step 1 (by decide)).symm,
      (step 1 (by decide)).trans (step 2 (by decide)).symm⟩
    unfold Different
    exact ⟨diff _ _ (by decide) (by decide) (by decide),
      diff _ _ (by decide) (by decide) (by decide),diff _ _ (by decide) (by decide) (by decide),
      diff _ _ (by decide) (by decide) (by decide),diff _ _ (by decide) (by decide) (by decide),
      diff _ _ (by decide) (by decide) (by decide)⟩
  · rintro ⟨a,b,c,d,⟨ab,ac,ad,bc,bd,cd⟩,eq,eq'⟩
    let v : ℕ → V := fun i => if i=0 then a else if i=1 then b else if i=2 then c else d
    have hd : 0 < H.dist a b := by
      have hne := mt (congrArg f) ab
      exact Nat.pos_of_ne_zero (fun e => hne ((hc a b).dist_eq_zero_iff.mp e))
    refine ⟨v,H.dist a b,hd,?_,?_⟩
    · intro i hi j hj e
      have hi' := mem_range.mp hi
      have hj' := mem_range.mp hj
      interval_cases i <;> interval_cases j <;> simp [Function.comp_apply,v] at e ⊢ <;> grind
    intro i hi
    have h : i ≤ 2 := by omega
    interval_cases i <;> simp [v] <;> grind

theorem four_aw (hc : H.Connected) : awK 4 H = aw H := by
  unfold awK aw ForcesK Forces
  simp_rw [four_rainbow hc]

end
end RainbowFour.General
