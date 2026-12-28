import RainbowFour.Punctured
import RainbowFour.Star

/-!
A diameter has room for a residue class modulo four of size ⌈L/2⌉.
Both lifts of every selected point receive distinct private colours.
-/
namespace RainbowFour.Diameter
open Finset SimpleGraph
variable {A : Type*} [DecidableEq A] {u v : A} {m L : ℕ}

abbrev Label := ℕ × Fin 2

/-- Coordinate 4x+1 measured from the origin on a line with hub 2m. -/
def height (m x : ℕ) := gap (4*x+1) (2*m)

def arm (u v : A) (m x : ℕ) := if 4*x+1 ≤ 2*m then u else v

def point (u v : A) (L m : ℕ) (p : Label) : Vertex A L × Fin 2 :=
  (ray L (arm u v m p.1) (height m p.1),p.2)

theorem bounds {x : ℕ} (hx : x < m) (hfit : 2*m ≤ L+1) :
    1 ≤ height m x ∧ height m x ≤ L := by
  unfold height gap
  omega

theorem radial {x y : ℕ} (hne : x ≠ y) : 2 ≤ gap (height m x) (height m y) := by
  unfold height gap
  omega

theorem on_diameter (huv : u ≠ v) (m x y : ℕ) :
    (if arm u v m x = arm u v m y then gap (height m x) (height m y)
     else height m x + height m y) = 4 * gap x y := by
  unfold arm height gap
  split_ifs <;> first | omega | contradiction | grind

private theorem step (b c : Fin 2) : gap b.val c.val ≤ 1 := by unfold gap; omega

private theorem distinguish {b c e : Fin 2}
    (h : gap b.val e.val = gap c.val e.val) : b = c := by
  unfold gap at h
  omega

private theorem tree_mid {a b c : A} {i j k d f D : ℕ}
    (hsep : 2 ≤ gap i j) (hd : d ≤ 1) (hf : f ≤ 1)
    (h₁ : (if a = c then gap i k else i+k) + d = D)
    (h₂ : (if b = c then gap j k else j+k) + f = D) :
    (if a = b then gap i j else i+j) + (d+f) = 2*D := by
  unfold gap at *
  by_cases hac : a = c
  · subst c
    by_cases hab : a = b
    · subst b
      simp only [↓reduceIte] at *
      omega
    · simp only [hab,Ne.symm hab,↓reduceIte] at *
      omega
  · by_cases hbc : b = c
    · subst c
      simp only [hac,↓reduceIte] at *
      omega
    · simp only [hac,hbc,↓reduceIte] at *
      omega

variable [Nonempty A]

theorem metric (huv : u ≠ v) (hfit : 2*m ≤ L+1) {x y : Label}
    (hx : x.1 < m) (hy : y.1 < m) :
    (spider A L □ edge).dist (point u v L m x) (point u v L m y) =
      4 * gap x.1 y.1 + gap x.2.val y.2.val := by
  simp only [point,product_dist (spider_connected _ _) edge_connected,spider_dist,edge_dist,
    delta_ray _ _ (bounds hx hfit).2 (bounds hy hfit).2,on_diameter huv]

theorem bisector (huv : u ≠ v) (hfit : 2*m ≤ L+1) {y z : Label}
    (hy : y.1 < m) (hz : z.1 < m) (hne : y ≠ z) (w : Vertex A L × Fin 2)
    (he : (spider A L □ edge).dist (point u v L m y) w =
      (spider A L □ edge).dist w (point u v L m z)) :
    y.1 ≠ z.1 ∧ ∃ e ≤ 2, 4 * gap y.1 z.1 + e =
      2 * (spider A L □ edge).dist (point u v L m y) w := by
  rcases w with ⟨w,l⟩
  obtain ⟨c,k,hk,rfl⟩ := vertex_cases w
  let D := (spider A L □ edge).dist (point u v L m y) (ray L c k,l)
  have formula (p : Label) (hp : p.1 < m) :
      (spider A L □ edge).dist (point u v L m p) (ray L c k,l) =
        (if arm u v m p.1 = c then gap (height m p.1) k else height m p.1+k) +
          gap p.2.val l.val := by
    simp only [point,product_dist (spider_connected _ _) edge_connected,edge_dist,
      spider_dist,delta_ray _ _ (bounds hp hfit).2 hk]
  rw [SimpleGraph.dist_comm (u := (ray L c k,l))] at he
  have hn : y.1 ≠ z.1 := by
    intro eq
    rw [formula y hy,formula z hz,eq] at he
    exact hne (Prod.ext eq (distinguish (Nat.add_left_cancel he)))
  have h := tree_mid (a := arm u v m y.1) (b := arm u v m z.1) (c := c)
    (k := k) (D := D) (radial (m := m) hn) (step y.2 l) (step z.2 l)
    (formula y hy).symm ((formula z hz).symm.trans he.symm)
  rw [on_diameter huv] at h
  exact ⟨hn,_,Nat.add_le_add (step y.2 l) (step z.2 l),h⟩

/-- Each marked coordinate has both layer labels. A possible middle vertex
on either of the other arms is included in bisector. -/
theorem separated (huv : u ≠ v) (hfit : 2*m ≤ L+1) {S : Finset ℕ}
    (hs : Clean S) (hf : ∀ x ∈ S, x < m) :
    Separated (spider A L □ edge) ((S ×ˢ univ).image (point u v L m)) := by
  have member {p : Label} (h : p ∈ S ×ˢ univ) : p.1 ∈ S := (mem_product.mp h).1
  have size {p : Label} (h : p ∈ S ×ˢ univ) : p.1 < m := hf _ (member h)
  constructor
  · intro a ha b hb c hc _ab ac _bc he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hc
    rw [metric huv hfit (size hx) (size hy),metric huv hfit (size hy) (size hz)] at he
    have h₁ := step x.2 y.2
    have h₂ := step y.2 z.2
    have eq : gap x.1 y.1 = gap y.1 z.1 := by omega
    have lbl : x.2 = z.2 := by
      apply distinguish (e := y.2)
      have comm : gap y.2.val z.2.val = gap z.2.val y.2.val := by unfold gap; omega
      omega
    have same : x.1 = z.1 := by
      have ht := hs.two _ (member hx) _ (member hz) _ (member hy)
      unfold gap at eq
      omega
    exact ac (congrArg (point u v L m) (Prod.ext same lbl))
  · intro a ha b hb c hc _ab _ac bc w h₁ h₂
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hc
    obtain ⟨hne,e,he,eq⟩ := bisector huv hfit (size hy) (size hz)
      (mt (congrArg (point u v L m)) bc) w h₂
    rw [← h₁,metric huv hfit (size hx) (size hy)] at eq
    have h₃ := step x.2 y.2
    have same : gap y.1 z.1 = 2 * gap x.1 y.1 := by omega
    have hxy : x.1 ≠ y.1 := by unfold gap at same; omega
    have hxz : x.1 ≠ z.1 := by unfold gap at same; omega
    exact (hs.forbid (member hx) (member hy) (member hz) hxy hxz hne).2 same

variable [Fintype A]

/-- Use all labels and a single extra colour for every unmarked vertex. -/
theorem transfer (huv : u ≠ v) (hfit : 2*m ≤ L+1) {S : Finset ℕ}
    (hs : Clean S) (hf : ∀ x ∈ S, x < m) :
    2*S.card + 2 ≤ aw (spider A L □ edge) := by
  let f := point u v L m
  let T : Finset Label := S ×ˢ univ
  have size {p : Label} (h : p ∈ T) : p.1 < m := hf p.1 (mem_product.mp h).1
  have hi : Set.InjOn f ↑T := by
    intro x hx y hy eq
    have he := metric huv hfit (size hx) (size hy)
    change (spider A L □ edge).dist (f x) (f y) = _ at he
    rw [eq,SimpleGraph.dist_self] at he
    unfold gap at he
    exact Prod.ext (by omega) (Fin.ext (by omega))
  have ho : (none,(0 : Fin 2)) ∉ T.image f := by
    intro h
    obtain ⟨p,hp,he⟩ := mem_image.mp h
    have hr := congrArg Prod.fst he
    change ray L _ (height m p.1) = none at hr
    obtain ⟨lo,up⟩ := bounds (size hp) hfit
    cases hd : height m p.1 with
    | zero => omega
    | succ d =>
      rw [hd] at hr
      simp [ray,show d < L by omega] at hr
  have h := (separated huv hfit hs hf).lower ⟨_,ho⟩
  change (T.image f).card + 2 ≤ _ at h
  rw [card_image_of_injOn hi] at h
  simpa [T,card_product,mul_comm] using h

/-- Partition the integer interval into its two parity classes. -/
theorem half (L : ℕ) : B L ≤ 2 * B ((L+1)/2) := by
  obtain ⟨S,hs,hf,he⟩ := B_spec L
  let R := fun i => S.filter fun x => x%2 = i
  let g := fun x : ℕ => x/2
  have bound (i : ℕ) (_ : i ∈ range 2) : (R i).card ≤ B ((L+1)/2) := by
    have spec {x : ℕ} (h : x ∈ R i) : x ∈ S ∧ x%2 = i := mem_filter.mp h
    have hi : Set.InjOn g ↑(R i) := by
      intro x hx y hy e
      have := (spec hx).2
      have := (spec hy).2
      unfold g at e
      omega
    have hc : Clean ((R i).image g) := by
      constructor
      · intro x hx y hy z hz h
        obtain ⟨x,hx₀,rfl⟩ := mem_image.mp hx
        obtain ⟨y,hy₀,rfl⟩ := mem_image.mp hy
        obtain ⟨z,hz₀,rfl⟩ := mem_image.mp hz
        obtain ⟨hx,he₁⟩ := spec hx₀
        obtain ⟨hy,he₂⟩ := spec hy₀
        obtain ⟨hz,he₃⟩ := spec hz₀
        apply congrArg g
        apply hs.two x hx y hy z hz
        unfold g at h
        omega
      · intro x hx y hy z hz h
        obtain ⟨x,hx₀,rfl⟩ := mem_image.mp hx
        obtain ⟨y,hy₀,rfl⟩ := mem_image.mp hy
        obtain ⟨z,hz₀,rfl⟩ := mem_image.mp hz
        obtain ⟨hx,he₁⟩ := spec hx₀
        obtain ⟨hy,he₂⟩ := spec hy₀
        obtain ⟨hz,he₃⟩ := spec hz₀
        apply congrArg g
        apply hs.three x hx y hy z hz
        unfold g at h
        omega
    rw [← card_image_of_injOn hi]
    apply hc.le_B
    intro x hx
    obtain ⟨x,hx₀,rfl⟩ := mem_image.mp hx
    have := hf x (spec hx₀).1
    unfold g
    omega
  have h := sum_le_sum bound
  rw [sum_const,card_range,smul_eq_mul] at h
  have hr : S.card = ∑ i ∈ range 2, (R i).card :=
    card_eq_sum_card_fiberwise (f := fun x => x%2) (fun x _ => mem_range.mpr (Nat.mod_lt _ (by decide)))
  omega

theorem lower (huv : u ≠ v) (L : ℕ) :
    2 * B ((L+1)/2) + 2 ≤ aw (spider A L □ edge) := by
  obtain ⟨S,hs,hf,he⟩ := B_spec ((L+1)/2)
  rw [← he]
  exact transfer huv (by omega) hs hf

theorem compare (L : ℕ) : B L + 2 ≤ a L :=
  (Nat.add_le_add_right (half L) 2).trans (lower (show (0 : Fin 4) ≠ 1 by decide) L)

#print axioms RainbowFour.Diameter.bounds
#print axioms RainbowFour.Diameter.radial
#print axioms RainbowFour.Diameter.on_diameter
#print axioms RainbowFour.Diameter.metric
#print axioms RainbowFour.Diameter.bisector
#print axioms RainbowFour.Diameter.separated
#print axioms RainbowFour.Diameter.transfer
#print axioms RainbowFour.Diameter.half
#print axioms RainbowFour.Diameter.lower
#print axioms RainbowFour.Diameter.compare

end RainbowFour.Diameter
