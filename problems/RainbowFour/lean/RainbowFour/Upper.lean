import RainbowFour.Metric
import Mathlib.Combinatorics.Additive.Corner.Roth

/-! First occurrences give an upper bound by the THREE-term Roth number.
All path indices here start at zero. -/

namespace RainbowFour
open Finset SimpleGraph Filter
variable {V C A B : Type*} {H : SimpleGraph V} {n : ℕ}

section Records
variable [DecidableEq C]

def firsts (f : ℕ → C) (n : ℕ) :=
  (range n).filter fun i => ∀ j : Fin i, f j.val ≠ f i

theorem first_lt {f : ℕ → C} {x : ℕ} (hx : x ∈ firsts f n) : x < n :=
  mem_range.mp (mem_filter.mp hx).1

theorem fresh {f : ℕ → C} {x y : ℕ} (hx : x ∈ firsts f n) (hy : y < x) : f y ≠ f x :=
  (mem_filter.mp hx).2 ⟨y,hy⟩

theorem firsts_image (f : ℕ → C) (n : ℕ) :
    (firsts f n).image f = (range n).image f := by
  refine le_antisymm (image_mono f (filter_subset _ _)) ?_
  intro y hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
  have ex : ∃ j, f j = f i := ⟨i,rfl⟩
  have hf := Nat.find_spec ex
  have hle : Nat.find ex ≤ i := Nat.find_min' ex rfl
  refine mem_image.mpr ⟨Nat.find ex,mem_filter.mpr ⟨mem_range.mpr
    (hle.trans_lt (mem_range.mp hi)),?_⟩,hf⟩
  intro j hj
  exact (Nat.not_le_of_lt j.isLt) (Nat.find_min' ex (hj.trans hf))

def band (x : ℕ) := Nat.log 2 ((x+1)^2) % 3

/-- If x, y, z are consecutive and the step is too large to extend to the
left, (z+1)/(y+1) lies in [3/2, 2). The binary logarithms of their squares
differ by one or two. -/
theorem band_ne {x y z : ℕ} (he : x+z = y+y) (h : 2*x < y) : band y ≠ band z := by
  have lo : (y+1)^2 * 2 ≤ (z+1)^2 := by
    have := Nat.pow_le_pow_left (show 3*(y+1) ≤ 2*(z+1) by omega) 2
    nlinarith
  have hi : (z+1)^2 ≤ (y+1)^2 * 2 * 2 := by
    have := Nat.pow_le_pow_left (show z+1 ≤ 2*(y+1) by omega) 2
    nlinarith
  have h₁ := Nat.log_mono_right (b := 2) lo
  have h₂ := Nat.log_mono_right (b := 2) hi
  rw [Nat.log_mul_base (by decide) (by positivity)] at h₁
  rw [Nat.log_mul_base (by decide) (by positivity),
    Nat.log_mul_base (by decide) (by positivity)] at h₂
  unfold band
  omega

private theorem roth_bound {s : Finset ℕ} (hs : ∀ x ∈ s, x < n)
    (avoid : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x < y → x+z = y+y → False) :
    s.card ≤ rothNumberNat n := by
  have hf : ThreeAPFree (s : Set ℕ) := by
    intro x hx y hy z hz he
    rcases lt_trichotomy x y with h | h | h
    · exact (avoid x hx y hy z hz h he).elim
    · exact h
    · exact (avoid z hz y hy x hx (by omega) (by omega)).elim
  exact hf.le_rothNumberNat s hs rfl

/-- A copy of an initial interval with the actual graph distances. -/
def OnLine (H : SimpleGraph V) (p : ℕ → V) (n : ℕ) : Prop :=
  ∀ i < n, ∀ j < n, H.dist (p i) (p j) = gap i j

private theorem predecessor {f : V → C} {p : ℕ → V} (h : ¬ Rainbow H f)
    (line : OnLine H p n) {x y z : ℕ} (hx : x ∈ firsts (f ∘ p) n)
    (hy : y ∈ firsts (f ∘ p) n) (hz : z ∈ firsts (f ∘ p) n) (hlt : x < y)
    (he : x+z = y+y) : 2*x < y := by
  by_contra! hsmall
  let t := 2*x-y
  have ht : t < x := by unfold t; omega
  have hx' := first_lt hx
  have hy' := first_lt hy
  have hz' := first_lt hz
  have ht' := ht.trans hx'
  refine h ⟨p t,p x,p y,p z,⟨fresh hx ht,fresh hy (by omega : t < y),
    fresh hz (by omega : t < z),fresh hy hlt,fresh hz (by omega : x < z),
    fresh hz (by omega : y < z)⟩,?_,?_⟩
  · rw [line t ht' x hx',line x hx' y hy']
    unfold gap t
    omega
  · rw [line x hx' y hy',line y hy' z hz']
    unfold gap
    omega

/-- In particular, aw([n],4) - 1 is at most 3 r₃(n). -/
theorem line_bound {f : V → C} {p : ℕ → V} (h : ¬ Rainbow H f)
    (line : OnLine H p n) : ((range n).image (f ∘ p)).card ≤ 3 * rothNumberNat n := by
  let s := firsts (f ∘ p) n
  rw [← firsts_image]
  refine card_image_le.trans ?_
  have hm : Set.MapsTo band (s : Set ℕ) (range 3 : Finset ℕ) :=
    fun _ _ => mem_range.mpr (Nat.mod_lt _ (by decide))
  rw [card_eq_sum_card_fiberwise hm]
  refine (sum_le_sum (g := fun _ => rothNumberNat n) ?_).trans (by simp)
  intro b _
  refine roth_bound (fun _ hx => first_lt (mem_filter.mp hx).1) ?_
  intro x hx y hy z hz hlt he
  obtain ⟨hy',hby⟩ := mem_filter.mp hy
  obtain ⟨hz',hbz⟩ := mem_filter.mp hz
  exact band_ne he (predecessor h line (mem_filter.mp hx).1 hy' hz' hlt he)
    (hby.trans hbz.symm)

/-- If colours in a base set are already counted and there are predecessors
of those colours beyond the left endpoint, the three-band loss disappears. -/
theorem extra_bound {f : V → C} {p : ℕ → V} (h : ¬ Rainbow H f)
    (line : OnLine H p n) (base : Finset C)
    (back : ∀ x < n, ∀ d ≤ n, x < d → ∃ v, f v ∈ base ∧ H.dist v (p x) = d) :
    (((range n).image (f ∘ p)) \ base).card ≤ rothNumberNat n := by
  let s := (firsts (f ∘ p) n).filter fun x => f (p x) ∉ base
  have sub : ((range n).image (f ∘ p)) \ base ⊆ s.image (f ∘ p) := by
    rw [← firsts_image]
    intro c hc
    obtain ⟨hi,hb⟩ := mem_sdiff.mp hc
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,hb⟩,rfl⟩
  refine (card_le_card sub).trans (card_image_le.trans ?_)
  refine roth_bound (fun _ hx => first_lt (mem_filter.mp hx).1) ?_
  intro x hx y hy z hz hlt he
  obtain ⟨hx,hbx⟩ := mem_filter.mp hx
  obtain ⟨hy,hby⟩ := mem_filter.mp hy
  obtain ⟨hz,hbz⟩ := mem_filter.mp hz
  have hx' := first_lt hx
  have hy' := first_lt hy
  have hz' := first_lt hz
  have hlarge := predecessor h line hx hy hz hlt he
  obtain ⟨v,hv,hd⟩ := back x hx' (y-x) (by omega) (by omega)
  refine h ⟨v,p x,p y,p z,⟨fun e => hbx (e ▸ hv),fun e => hby (e ▸ hv),
    fun e => hbz (e ▸ hv),fresh hy hlt,fresh hz (by omega : x < z),
    fresh hz (by omega : y < z)⟩,?_,?_⟩
  · rw [hd,line x hx' y hy']
    unfold gap
    omega
  · rw [line x hx' y hy',line y hy' z hz']
    unfold gap
    omega

end Records

section Layers
variable [DecidableEq C] [DecidableEq A] [Nonempty A] [Fintype A]
  {G : SimpleGraph B} {L : ℕ}

def row (L : ℕ) (a₀ : A) (b : B) (i : ℕ) := (ray L a₀ (i+1),b)

omit [Fintype A] in
theorem row_line (hg : G.Connected) (a₀ : A) (b : B) :
    OnLine (spider A L □ G) (row L a₀ b) L := by
  intro i hi j hj
  simp only [row,product_dist (spider_connected A L) hg,SimpleGraph.dist_self,
    add_zero,spider_dist,delta_ray a₀ a₀ hi hj,↓reduceIte]
  unfold gap
  omega

def layer (f : Vertex A L × B → C) (b : B) :=
  univ.image (fun x : Vertex A L => f (x,b))

theorem layer_bound (hg : G.Connected) (a₀ : A) (b : B) {f : Vertex A L × B → C}
    (h : ¬ Rainbow (spider A L □ G) f) :
    (layer f b).card ≤ 1 + (Fintype.card A + 2) * rothNumberNat L := by
  let R := fun (a' : A) => (range L).image (f ∘ row L a' b)
  let base := insert (f (none,b)) (R a₀)
  let arms := (univ : Finset A).erase a₀
  have mem_base (k : ℕ) (hk : k ≤ L) : f (ray L a₀ k,b) ∈ base := by
    cases k with
    | zero => exact mem_insert_self _ _
    | succ i => exact mem_insert_of_mem (mem_image.mpr ⟨i,mem_range.mpr hk,rfl⟩)
  have bound (a' : A) (ha : a' ∈ arms) : (R a' \ base).card ≤ rothNumberNat L := by
    have hne : a₀ ≠ a' := (mem_erase.mp ha).1.symm
    apply extra_bound h (row_line hg a' b) base
    intro x hx d hd hxd
    have hk : d-(x+1) ≤ L := by omega
    refine ⟨(ray L a₀ (d-(x+1)),b),mem_base _ hk,?_⟩
    simp only [row,product_dist (spider_connected A L) hg,SimpleGraph.dist_self,
      add_zero,spider_dist,delta_ray a₀ a' hk hx,hne,↓reduceIte]
    omega
  have sub : layer f b ⊆ base ∪ arms.biUnion (fun a' => R a' \ base) := by
    intro c hc
    obtain ⟨v,_,rfl⟩ := mem_image.mp hc
    by_cases hv : f (v,b) ∈ base
    · exact mem_union_left _ hv
    refine mem_union_right _ ?_
    rcases v with _|⟨a',i⟩
    · exact (hv (mem_insert_self _ _)).elim
    have hr : f (some (a',i),b) ∈ R a' :=
      mem_image.mpr ⟨i.val,mem_range.mpr i.isLt,by simp [row]⟩
    have hne : a' ≠ a₀ := by
      intro he
      subst a'
      exact hv (mem_insert_of_mem hr)
    exact mem_biUnion.mpr ⟨a',mem_erase.mpr ⟨hne,mem_univ _⟩,mem_sdiff.mpr ⟨hr,hv⟩⟩
  have hb : base.card ≤ 3 * rothNumberNat L + 1 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right (line_bound h (row_line hg a₀ b)) 1)
  have hu : (arms.biUnion (fun a' => R a' \ base)).card ≤ arms.card * rothNumberNat L :=
    card_biUnion_le.trans ((sum_le_sum bound).trans (by simp))
  have ha : arms.card + 1 = Fintype.card A :=
    (card_erase_add_one (mem_univ a₀)).trans card_univ
  refine (card_le_card sub).trans ((card_union_le _ _).trans ((Nat.add_le_add hb hu).trans ?_))
  rw [← ha]
  exact le_of_eq (by ring)

theorem product_upper [Fintype B] (hg : G.Connected) (a₀ : A) (L : ℕ) :
    aw (spider A L □ G) ≤ Fintype.card B * (1 + (Fintype.card A + 2)*rothNumberNat L) + 1 := by
  apply aw_le (Nat.succ_pos _)
  intro f hs
  by_contra h
  have sub : univ ⊆ (univ : Finset B).biUnion (layer f) := by
    intro c _
    obtain ⟨⟨x,b⟩,rfl⟩ := hs c
    exact mem_biUnion.mpr ⟨b,mem_univ _,mem_image.mpr ⟨x,mem_univ _,rfl⟩⟩
  have hb := (card_le_card sub).trans (card_biUnion_le.trans
    (sum_le_sum (fun b _ => layer_bound hg a₀ b h)))
  simp at hb

end Layers

/-- All four arms of the second layer may use the first layer for padding. -/
theorem upper (L : ℕ) : a L ≤ 10 * rothNumberNat L + 3 := by
  apply aw_le (by omega)
  intro f hs
  by_contra h
  let base := insert (f (none,1)) (layer f 0)
  let extra := fun i : Fin 4 => (range L).image (f ∘ row L i 1) \ base
  have mem_base (v : Vertex (Fin 4) L) : f (v,0) ∈ base :=
    mem_insert_of_mem (mem_image.mpr ⟨v,mem_univ _,rfl⟩)
  have bound (i : Fin 4) : (extra i).card ≤ rothNumberNat L := by
    apply extra_bound h (row_line edge_connected i 1) base
    intro x hx d hd hxd
    have h01 : edge.dist 0 1 = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr (by decide)
    have ht := spider_connected (Fin 4) L
    by_cases he : d = x+1
    · have hL : 1 ≤ L := by omega
      refine ⟨(ray L i 1,0),mem_base _,?_⟩
      simp only [row,X,product_dist ht edge_connected,h01,spider_dist,delta_ray i i hL hx,
        ↓reduceIte]
      unfold gap
      omega
    · obtain ⟨j,hj⟩ : ∃ j : Fin 4, j ≠ i := exists_ne i
      have hk : d-(x+2) ≤ L := by omega
      refine ⟨(ray L j (d-(x+2)),0),mem_base _,?_⟩
      simp only [row,X,product_dist ht edge_connected,h01,spider_dist,delta_ray j i hk hx,
        hj,↓reduceIte]
      omega
  have sub : univ ⊆ base ∪ univ.biUnion extra := by
    intro c _
    obtain ⟨⟨v,b⟩,rfl⟩ := hs c
    by_cases hv : f (v,b) ∈ base
    · exact mem_union_left _ hv
    fin_cases b
    · exact (hv (mem_base v)).elim
    rcases v with _|⟨i,k⟩
    · exact (hv (mem_insert_self _ _)).elim
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_sdiff.mpr
      ⟨mem_image.mpr ⟨k.val,mem_range.mpr k.isLt,by simp [row]⟩,hv⟩⟩)
  have hb := (card_insert_le (f (none,1)) (layer f 0)).trans
    (Nat.add_le_add_right (layer_bound edge_connected (0 : Fin 4) 0 h) 1)
  have hu : (univ.biUnion extra).card ≤ 4 * rothNumberNat L :=
    card_biUnion_le.trans ((sum_le_sum (fun i _ => bound i)).trans (by simp))
  have hc := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add hb hu))
  simp only [card_univ,Fintype.card_fin] at hc
  omega

theorem sublinear : Asymptotics.IsLittleO atTop (fun L => (a L : ℝ)) (fun L => (L : ℝ)) := by
  have hr := rothNumberNat_isLittleO_id
  rw [Asymptotics.isLittleO_iff] at hr ⊢
  intro ε hε
  filter_upwards [hr (show 0 < ε/20 by positivity),
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (6 / ε)))] with L hL hlarge
  simp only [Real.norm_natCast] at hL ⊢
  have hx : (a L : ℝ) ≤ 10 * rothNumberNat L + 3 := by exact_mod_cast upper L
  have hy : 6 ≤ (L : ℝ)*ε := (div_le_iff₀ hε).mp hlarge
  linarith

end RainbowFour
