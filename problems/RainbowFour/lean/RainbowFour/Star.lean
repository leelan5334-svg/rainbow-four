import RainbowFour.Metric

/-! The base case has a short structural proof. It holds for any number
of leaves at least two. -/

namespace RainbowFour
open Finset SimpleGraph

variable {A : Type*} [DecidableEq A] {L : ℕ}

def depth : Vertex A L → ℕ
  | none => 0
  | some (_,i) => i.val + 1

def parity (v : Vertex A L × Fin 2) := (depth v.1 + v.2.val) % 2

theorem edge_dist (i j : Fin 2) : edge.dist i j = gap i.val j.val := by
  by_cases h : i = j
  · subst j
    simp [gap]
  · have hh := SimpleGraph.dist_eq_one_iff_adj.mpr (show edge.Adj i j from h)
    rw [hh]
    unfold gap
    omega

theorem distance_parity [Nonempty A] (x y : Vertex A L × Fin 2) :
    (spider A L □ edge).dist x y % 2 = (parity x + parity y) % 2 := by
  rw [product_dist (spider_connected _ _) edge_connected,spider_dist,edge_dist]
  rcases x with ⟨_|⟨a,i⟩,b⟩ <;> rcases y with ⟨_|⟨c,j⟩,e⟩ <;>
    simp only [delta,parity,depth,gap] <;> first | omega | (split_ifs <;> omega)

/-- One bipartition class gets a single colour and the other gets three. -/
theorem five_le [Fintype A] (i j : A) (hij : i ≠ j) (hL : 1 ≤ L) :
    5 ≤ aw (spider A L □ edge) := by
  let _ : Nonempty A := ⟨i⟩
  let u : Vertex A L × Fin 2 := (some (i,⟨0,hL⟩),1)
  let v : Vertex A L × Fin 2 := (some (j,⟨0,hL⟩),1)
  let f : Vertex A L × Fin 2 → Fin 4 := fun x =>
    if parity x = 1 then 0 else if x = u then 1 else if x = v then 2 else 3
  have hs : Function.Surjective f := by
    intro c
    fin_cases c
    · exact ⟨(none,1),by simp [f,parity,depth]⟩
    · exact ⟨u,by simp [f,u,parity,depth]⟩
    · exact ⟨v,by simp [f,u,v,parity,depth,hij.symm]⟩
    · exact ⟨(none,0),by simp [f,u,v,parity,depth]⟩
  have hf (x) : f x = 0 ↔ parity x = 1 := by
    simp only [f]
    split_ifs <;> simp_all only [Fin.reduceEq,iff_self]
  have hn : ¬ Rainbow (spider A L □ edge) f := by
    rintro ⟨a,b,c,d,hd,h₁,h₂⟩
    have h₃ := distance_parity a b
    have h₄ := distance_parity b c
    have h₅ := distance_parity c d
    rw [h₁] at h₃
    rw [← h₂] at h₅
    have hac : parity a = parity c := by unfold parity at *; omega
    have hbd : parity b = parity d := by unfold parity at *; omega
    have ha : f a = 0 ↔ f c = 0 := by rw [hf,hf,hac]
    have hb : f b = 0 ↔ f d = 0 := by rw [hf,hf,hbd]
    have aux : ∀ a b c d : Fin 4, (a = 0 ↔ c = 0) → (b = 0 ↔ d = 0) →
        a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → False := by
      intro p q r s hpr hqs hpq hnpr hps hqr hnqs hrs
      omega
    exact aux _ _ _ _ ha hb hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2
  have h := lt_aw hs hn
  rw [Fintype.card_fin] at h
  exact h

namespace Star
variable [Nonempty A]

abbrev H (A : Type*) [DecidableEq A] := spider A 1 □ edge

/-- The two parity classes. Index none is the hub of each side. -/
def side (b : Fin 2) : Option A → Vertex A 1 × Fin 2
  | none => (none,b)
  | some i => (some (i,0),1-b)

theorem same (b : Fin 2) (x y : Option A) (h : x ≠ y) :
    (H A).dist (side b x) (side b y) = 2 := by
  rw [product_dist (spider_connected _ _) edge_connected,spider_dist,edge_dist]
  cases x <;> cases y <;> fin_cases b <;> simp_all [side,delta,gap]

theorem cross (x y : Option A) :
    (H A).dist (side 0 x) (side 1 y) =
      if x = none ∨ y = none ∨ x = y then 1 else 3 := by
  rw [product_dist (spider_connected _ _) edge_connected,spider_dist,edge_dist]
  cases x <;> cases y <;> simp [side,delta,gap]
  split_ifs <;> rfl

variable [Fintype A]

private theorem side_bound {f : Vertex A 1 × Fin 2 → Fin 5} (h : ¬ Rainbow (H A) f)
    (b : Fin 2) : (univ.image (f ∘ side b)).card ≤ 3 := by
  by_contra! he
  obtain ⟨a,ha,c,hc,d,hd,e,he,hn⟩ := three_lt_card.mp he
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  obtain ⟨j,_,rfl⟩ := mem_image.mp hc
  obtain ⟨k,_,rfl⟩ := mem_image.mp hd
  obtain ⟨l,_,rfl⟩ := mem_image.mp he
  simp only [Function.comp_apply] at hn
  refine h ⟨side b i,side b j,side b k,side b l,hn,?_,?_⟩
  · rw [same b _ _ (by grind),same b _ _ (by grind)]
  · rw [same b _ _ (by grind),same b _ _ (by grind)]

omit [Fintype A] in
/-- Two colours exclusive to each side necessarily produce a rainbow
progression of distance one or three. -/
private theorem exclusive {f : Vertex A 1 × Fin 2 → Fin 5}
    (i j k l : Option A)
    (hij : f (side 0 i) ≠ f (side 0 j)) (hkl : f (side 1 k) ≠ f (side 1 l))
    (hi : ∀ x, f (side 0 i) ≠ f (side 1 x)) (hj : ∀ x, f (side 0 j) ≠ f (side 1 x))
    (hk : ∀ x, f (side 1 k) ≠ f (side 0 x)) (hl : ∀ x, f (side 1 l) ≠ f (side 0 x)) :
    Rainbow (H A) f := by
  let o : Option A := none
  by_cases he : f (side 0 o) = f (side 1 o)
  · have no (x y z : Option A) (hxy : f (side 0 x) ≠ f (side 0 y))
        (hx : ∀ u, f (side 0 x) ≠ f (side 1 u)) (hy : ∀ u, f (side 0 y) ≠ f (side 1 u))
        (hz : ∀ u, f (side 1 z) ≠ f (side 0 u)) (eq : y = z) : Rainbow (H A) f := by
      refine ⟨side 0 x,side 1 o,side 0 y,side 1 z,⟨hx _,hxy,hx _,(hy _).symm,
        fun h => hz _ (h.symm.trans he.symm),hy _⟩,?_,?_⟩
      · rw [SimpleGraph.dist_comm (u := side 1 o),cross,cross]
        simp [o]
      · rw [SimpleGraph.dist_comm (u := side 1 o),cross,cross]
        simp [o,eq]
    by_cases hik : i = k
    · exact no j i k hij.symm hj hi hk hik
    by_cases hjk : j = k
    · exact no i j k hij hi hj hk hjk
    by_cases hjl : j = l
    · exact no i j l hij hi hj hl hjl
    have ni : i ≠ none := by intro e; subst i; exact hi o he
    have nj : j ≠ none := by intro e; subst j; exact hj o he
    have nk : k ≠ none := by intro e; subst k; exact hk o he.symm
    have nl : l ≠ none := by intro e; subst l; exact hl o he.symm
    refine ⟨side 0 i,side 1 k,side 0 j,side 1 l,⟨hi _,hij,hi _,hk _,hkl,hj _⟩,?_,?_⟩
    · rw [SimpleGraph.dist_comm (u := side 1 k),cross,cross]
      simp [ni,nj,nk,hik,hjk]
    · rw [SimpleGraph.dist_comm (u := side 1 k),cross,cross]
      simp [nj,nk,nl,hjk,hjl]
  · obtain ⟨x,hx,hx'⟩ : ∃ x, (∀ u, f (side 0 x) ≠ f (side 1 u)) ∧
        f (side 0 x) ≠ f (side 0 o) := by
      by_cases e : f (side 0 i) = f (side 0 o)
      · exact ⟨j,hj,fun ee => hij (e.trans ee.symm)⟩
      · exact ⟨i,hi,e⟩
    obtain ⟨y,hy,hy'⟩ : ∃ y, (∀ u, f (side 1 y) ≠ f (side 0 u)) ∧
        f (side 1 y) ≠ f (side 1 o) := by
      by_cases e : f (side 1 k) = f (side 1 o)
      · exact ⟨l,hl,fun ee => hkl (e.trans ee.symm)⟩
      · exact ⟨k,hk,e⟩
    refine ⟨side 0 x,side 1 o,side 0 o,side 1 y,⟨hx _,hx',hx _,Ne.symm he,
      hy'.symm,(hy _).symm⟩,?_,?_⟩ <;>
      rw [SimpleGraph.dist_comm (u := side 1 o),cross,cross] <;> simp [o]

theorem upper : aw (H A) ≤ 5 := by
  apply aw_le (by decide)
  intro f hf
  by_contra h
  let P := fun b : Fin 2 => univ.image (f ∘ side b)
  have hc : P 0 ∪ P 1 = univ := by
    apply eq_univ_of_forall
    intro c
    obtain ⟨⟨v,b⟩,rfl⟩ := hf c
    have hm (t : Fin 2) (i : Option A) : f (side t i) ∈ P t :=
      mem_image.mpr ⟨i,mem_univ _,rfl⟩
    rcases v with _ | ⟨a,i⟩
    · fin_cases b
      · exact mem_union_left _ (hm 0 none)
      · exact mem_union_right _ (hm 1 none)
    · fin_cases i
      fin_cases b
      · exact mem_union_right _ (by simpa [side] using hm 1 (some a))
      · exact mem_union_left _ (by simpa [side] using hm 0 (some a))
  have pair (b c : Fin 2) (hu : P b ∪ P c = univ) :
      ∃ i j, f (side b i) ≠ f (side b j) ∧
        (∀ k, f (side b i) ≠ f (side c k)) ∧ (∀ k, f (side b j) ≠ f (side c k)) := by
    have ht := card_sdiff_add_card (P b) (P c)
    rw [hu,card_univ,Fintype.card_fin] at ht
    have hb : (P c).card ≤ 3 := side_bound h c
    obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp (show 1 < (P b \ P c).card by omega)
    obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
    obtain ⟨hy,hy'⟩ := mem_sdiff.mp hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    exact ⟨i,j,hxy,fun k e => hx' (mem_image.mpr ⟨k,mem_univ _,e.symm⟩),
      fun k e => hy' (mem_image.mpr ⟨k,mem_univ _,e.symm⟩)⟩
  obtain ⟨i,j,hij,hi,hj⟩ := pair 0 1 hc
  obtain ⟨k,l,hkl,hk,hl⟩ := pair 1 0 (by rw [union_comm]; exact hc)
  exact h (exclusive i j k l hij hkl hi hj hk hl)

theorem exact_value (i j : A) (hij : i ≠ j) : aw (H A) = 5 :=
  le_antisymm upper (five_le i j hij le_rfl)

end Star

theorem a_one : a 1 = 5 := Star.exact_value (0 : Fin 4) 1 (by decide)

end RainbowFour
