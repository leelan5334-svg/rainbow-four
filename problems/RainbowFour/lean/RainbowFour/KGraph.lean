import RainbowFour.KSpan

/-! Exact-colour graph thresholds at arbitrary length, and an upper bound
for any graph covered by isometric intervals and exceptional vertices. -/
namespace RainbowFour.General
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V C T : Type*} {H : SimpleGraph V} {k n : ℕ}

def RainbowK (k : ℕ) (H : SimpleGraph V) (f : V → C) : Prop :=
  ∃ (v : ℕ → V) (d : ℕ), 0 < d ∧ Set.InjOn (f ∘ v) ↑(range k) ∧
      ∀ i : ℕ, i+1 < k → H.dist (v i) (v (i+1)) = d

def ForcesK (k : ℕ) (H : SimpleGraph V) (r : ℕ) : Prop :=
  ∀ f : V → Fin r, Function.Surjective f → RainbowK k H f

def awK (k : ℕ) (H : SimpleGraph V) := sInf {r | 0 < r ∧ ForcesK k H r}

theorem awK_le {r : ℕ} (hr : 0 < r) (hf : ForcesK k H r) : awK k H ≤ r :=
  Nat.sInf_le (s := {n | 0 < n ∧ ForcesK k H n}) ⟨hr,hf⟩

theorem awK_spec [Fintype V] (k : ℕ) (H : SimpleGraph V) :
    0 < awK k H ∧ ForcesK k H (awK k H) := by
  apply Nat.sInf_mem (s := {n | 0 < n ∧ ForcesK k H n})
  refine ⟨Fintype.card V+1,Nat.succ_pos _,fun f hf => ?_⟩
  have hh := Fintype.card_le_of_surjective f hf
  rw [Fintype.card_fin] at hh
  omega

theorem RainbowK.of_comp {f : V → C} {g : C → T} (h : RainbowK k H (g ∘ f)) :
    RainbowK k H f := by
  obtain ⟨v,d,hd,hinj,step⟩ := h
  exact ⟨v,d,hd,fun _ hi _ hj he => hinj hi hj (congrArg g he),step⟩

theorem lt_awK [Fintype V] [Fintype C] {f : V → C} (hs : Function.Surjective f)
    (hn : ¬ RainbowK k H f) : Fintype.card C < awK k H := by
  by_contra! h
  obtain ⟨hp,hf⟩ := awK_spec k H
  let g : Fin (Fintype.card C) → Fin (awK k H) := fun i => ⟨min i.val (awK k H-1),by omega⟩
  have hg : Function.Surjective g := by
    intro j
    refine ⟨⟨j.val,by omega⟩,Fin.ext ?_⟩
    exact min_eq_left (by change j.val ≤ awK k H-1; omega)
  exact hn (RainbowK.of_comp (g := g ∘ Fintype.equivFin C)
    (hf _ ((hg.comp (Fintype.equivFin C).surjective).comp hs)))

theorem avoid_on_line {p : ℕ → V} {c : V → C} (h : ¬ RainbowK k H c)
    (line : OnLine H p n) : Avoid k n (c ∘ p) := by
  rw [avoiding_iff]
  rintro ⟨a,d,v,hd,hv,inj⟩
  apply h
  refine ⟨p ∘ v,d.natAbs,by omega,inj,?_⟩
  intro i hi
  obtain ⟨hi₁,he₁⟩ := hv i (by omega)
  obtain ⟨hi₂,he₂⟩ := hv _ hi
  rw [term_step,← he₁] at he₂
  simp only [Function.comp_apply,line _ hi₁ _ hi₂,gap]
  omega

theorem line_upper [DecidableEq C] {p : ℕ → V} {c : V → C}
    (hk : 4 ≤ k) (h : ¬ RainbowK k H c) (line : OnLine H p n) :
    ((range n).image (c ∘ p)).card ≤ 192 * Bk k n :=
  uniform_bound hk (avoid_on_line h line)

/-- Each exceptional vertex adds at most one colour. The rows can have
unequal lengths, overlap, and use fewer than L positions. -/
theorem cover_upper {ι : Type*} [Fintype ι] (hk : 4 ≤ k) (L : ℕ)
    (Z : Finset V) (p : ι → ℕ → V) (l : ι → ℕ)
    (len : ∀ i, l i ≤ L) (iso : ∀ i, OnLine H (p i) (l i))
    (cover : ∀ x, x ∈ Z ∨ ∃ i j, j < l i ∧ p i j = x) :
    awK k H ≤ Z.card + Fintype.card ι * (192 * Bk k L) + 1 := by
  apply awK_le (Nat.succ_pos _)
  intro f hs
  by_contra h
  let R := fun i => (range (l i)).image (f ∘ p i)
  have sub : univ ⊆ Z.image f ∪ univ.biUnion R := by
    intro c _
    obtain ⟨x,rfl⟩ := hs c
    rcases cover x with hx|⟨i,j,hj,rfl⟩
    · exact mem_union_left _ (mem_image_of_mem f hx)
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,
      mem_image.mpr ⟨j,mem_range.mpr hj,rfl⟩⟩)
  have hr (i : ι) (_ : i ∈ univ) : (R i).card ≤ 192 * Bk k L :=
    (line_upper hk h (iso i)).trans (Nat.mul_le_mul_left _ (Bk_mono (by omega) (len i)))
  have hu := card_biUnion_le.trans (sum_le_sum hr)
  have hc := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le hu))
  simp only [card_univ,Fintype.card_fin,sum_const,smul_eq_mul] at hc
  omega

theorem private_lower [Fintype V] {S : Finset V} (hk : 0 < k)
    (outside : ∃ v, v ∉ S)
    (block : ∀ (v : ℕ → V) (d j : ℕ), 0 < d → j < k → Set.InjOn v ↑(range k) →
      (∀ i : ℕ, i+1 < k → H.dist (v i) (v (i+1)) = d) →
      (∀ i < k, i ≠ j → v i ∈ S) → False) :
    S.card + 2 ≤ awK k H := by
  let f : V → Option ↥S := fun v => if h : v ∈ S then some ⟨v,h⟩ else none
  have hs : Function.Surjective f := by
    rintro (_|⟨v,hv⟩)
    · obtain ⟨v,hv⟩ := outside
      exact ⟨v,by simp [f,hv]⟩
    exact ⟨v,by simp [f,hv]⟩
  have no : ¬RainbowK k H f := by
    rintro ⟨v,d,hd,hinj,hstep⟩
    have vi : Set.InjOn v ↑(range k) :=
      fun _ hi _ hj e => hinj hi hj (congrArg f e)
    by_cases all : ∀ i < k, v i ∈ S
    · exact block v d 0 hd hk vi hstep (fun i hi _ => all i hi)
    push Not at all
    obtain ⟨j,hj,miss⟩ := all
    refine block v d j hd hj vi hstep ?_
    intro i hi hn
    by_contra hm
    exact hn (hinj (mem_range.mpr hi) (mem_range.mpr hj)
      (by simp [Function.comp_apply,f,miss,hm]))
  have hh := lt_awK hs no
  rw [Fintype.card_option,Fintype.card_coe] at hh
  exact hh

end
end RainbowFour.General
