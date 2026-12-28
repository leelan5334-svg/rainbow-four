import RainbowFour.Core

/-! The hub is none. A vertex some (a,i) has depth i.val + 1 on arm a.
We prove that the obvious formula equals the actual shortest-walk distance. -/

namespace RainbowFour
open SimpleGraph
variable {A B V : Type*} {L D : ℕ}

abbrev Vertex (A : Type*) (L : ℕ) := Option (A × Fin L)

def ray (L : ℕ) (a : A) : ℕ → Vertex A L
  | 0 => none
  | i+1 => if h : i < L then some (a,⟨i,h⟩) else none

@[simp] theorem ray_zero (a : A) : ray L a 0 = none := rfl
@[simp] theorem ray_succ (a : A) (i : Fin L) : ray L a (i.val+1) = some (a,i) := by
  simp [ray, i.isLt]

theorem vertex_cases [Nonempty A] (x : Vertex A L) :
    ∃ a i, i ≤ L ∧ x = ray L a i := by
  cases x with
  | none => exact ⟨Classical.arbitrary A,0,Nat.zero_le _,rfl⟩
  | some u => exact ⟨u.1,u.2.val+1,u.2.isLt,(ray_succ _ _).symm⟩

variable [DecidableEq A]

def delta : Vertex A L → Vertex A L → ℕ
  | none, none => 0
  | none, some (_,j) => j.val+1
  | some (_,i), none => i.val+1
  | some (a,i), some (b,j) =>
      if a = b then gap i.val j.val else (i.val+1) + (j.val+1)

/-- Exactly the edges from the hub to depth one and between successive
depths on a single arm. -/
def spider (A : Type*) [DecidableEq A] (L : ℕ) : SimpleGraph (Vertex A L) where
  Adj x y := delta x y = 1
  symm.symm := by
    rintro (_|⟨a,i⟩) (_|⟨b,j⟩) <;> simp [delta,gap,eq_comm]
    split_ifs <;> omega
  loopless.irrefl := by
    rintro (_|⟨a,i⟩) <;> simp [delta,gap]

theorem delta_ray (a b : A) {i j : ℕ} (hi : i ≤ L) (hj : j ≤ L) :
    delta (ray L a i) (ray L b j) = if a = b then gap i j else i+j := by
  cases i <;> cases j <;> simp [ray,delta,gap,show ∀ n, n+1 ≤ L → n < L from fun _ h => h,
    *]

theorem ray_adj (a : A) {i : ℕ} (hi : i < L) :
    (spider A L).Adj (ray L a i) (ray L a (i+1)) := by
  change delta _ _ = 1
  simp only [delta_ray a a hi.le hi,↓reduceIte]
  unfold gap
  omega

/-- A walk going forward along one arm. -/
theorem ray_walk (a : A) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ L) :
    ∃ w : (spider A L).Walk (ray L a i) (ray L a j), w.length = j - i := by
  induction j, hij using Nat.le_induction with
  | base => exact ⟨.nil, by simp⟩
  | succ j hij ih =>
    obtain ⟨w,hw⟩ := ih (by omega)
    exact ⟨w.append (ray_adj a hj).toWalk, by simp [hw]; omega⟩

theorem ray_walk_both (a : A) {i j : ℕ} (hi : i ≤ L) (hj : j ≤ L) :
    ∃ w : (spider A L).Walk (ray L a i) (ray L a j), w.length = gap i j := by
  rcases le_total i j with h|h
  · obtain ⟨w,hw⟩ := ray_walk a h hj
    exact ⟨w, by unfold gap; omega⟩
  · obtain ⟨w,hw⟩ := ray_walk a h hi
    exact ⟨w.reverse, by rw [SimpleGraph.Walk.length_reverse]; unfold gap; omega⟩

variable [Nonempty A]

theorem spider_walk (x y : Vertex A L) :
    ∃ w : (spider A L).Walk x y, w.length = delta x y := by
  obtain ⟨a,i,hi,rfl⟩ := vertex_cases x
  obtain ⟨b,j,hj,rfl⟩ := vertex_cases y
  rw [delta_ray a b hi hj]
  split
  · next he => subst b; exact ray_walk_both a hi hj
  · obtain ⟨u,hu⟩ := ray_walk a (Nat.zero_le i) hi
    obtain ⟨v,hv⟩ := ray_walk b (Nat.zero_le j) hj
    refine ⟨u.reverse.append v,(SimpleGraph.Walk.length_append u.reverse v).trans ?_⟩
    exact congrArg₂ Nat.add ((SimpleGraph.Walk.length_reverse u).trans (hu.trans (Nat.sub_zero _)))
      (hv.trans (Nat.sub_zero _))

theorem spider_connected (A : Type*) [DecidableEq A] [Nonempty A] (L : ℕ) :
    (spider A L).Connected := by
  constructor
  intro x y
  exact ⟨(spider_walk x y).choose⟩

theorem delta_triangle (x y z : Vertex A L) : delta x z ≤ delta x y + delta y z := by
  obtain ⟨a,i,hi,rfl⟩ := vertex_cases x
  obtain ⟨b,j,hj,rfl⟩ := vertex_cases y
  obtain ⟨c,k,hk,rfl⟩ := vertex_cases z
  rw [delta_ray a c hi hk,delta_ray a b hi hj,delta_ray b c hj hk]
  unfold gap
  split_ifs <;> first | omega | grind

theorem delta_le_walk {x y : Vertex A L} (w : (spider A L).Walk x y) :
    delta x y ≤ w.length := by
  induction w with
  | nil =>
    obtain ⟨a,i,hi,rfl⟩ := vertex_cases ‹Vertex A L›
    simp [delta_ray a a hi hi,gap]
  | @cons x y z h w ih =>
    rw [SimpleGraph.Walk.length_cons]
    have h' : delta x y = 1 := h
    have := delta_triangle x y z
    omega

theorem spider_dist (x y : Vertex A L) : (spider A L).dist x y = delta x y := by
  obtain ⟨u,hu⟩ := spider_walk x y
  obtain ⟨v,hv⟩ := (spider_connected A L).exists_walk_length_eq_dist x y
  exact le_antisymm ((SimpleGraph.dist_le u).trans_eq hu) ((delta_le_walk v).trans_eq hv)

theorem spider_segment (a : A) (L : ℕ) : Segment (spider A L) (ray L a) L 0 := by
  constructor
  · intro i hi j hj
    simp only [spider_dist,delta_ray a a hi hj,↓reduceIte]
  · intro i hi j hj hne w hw
    obtain ⟨b,k,hk,rfl⟩ := vertex_cases w
    rw [spider_dist,spider_dist,delta_ray a b hi hk,delta_ray a b hj hk] at hw
    refine ⟨0,le_rfl,?_⟩
    rw [spider_dist,delta_ray a b hi hk]
    unfold gap at *
    split_ifs at * <;> omega

/-- Mathlib's extended distance adds on a Cartesian product. Here we convert
that statement to natural numbers only after establishing reachability. -/
theorem product_dist {T : SimpleGraph V} {G : SimpleGraph B}
    (ht : T.Connected) (hg : G.Connected) (x y : V × B) :
    (T □ G).dist x y = T.dist x.1 y.1 + G.dist x.2 y.2 := by
  unfold SimpleGraph.dist
  rw [edist_boxProd,ENat.toNat_add (edist_ne_top_iff_reachable.mpr (ht _ _))
    (edist_ne_top_iff_reachable.mpr (hg _ _))]

theorem Segment.product {T : SimpleGraph V} {p : ℕ → V} (seg : Segment T p L 0)
    (ht : T.Connected) {G : SimpleGraph B} (hg : G.Connected)
    (b : B) (bound : ∀ y, G.dist b y ≤ D) :
    Segment (T □ G) (fun i => (p i,b)) L D := by
  constructor
  · intro i hi j hj
    simp only [product_dist ht hg,seg.line i hi j hj,SimpleGraph.dist_self,add_zero]
  · rintro i hi j hj hne ⟨w,y⟩ hw
    simp only [product_dist ht hg,add_left_inj] at hw
    obtain ⟨t,ht',he⟩ := seg.mid i hi j hj hne w hw
    refine ⟨G.dist b y,bound _,?_⟩
    simp only [product_dist ht hg]
    omega

/-- The complete graph on two vertices is the two-vertex path. -/
abbrev edge : SimpleGraph (Fin 2) := ⊤

theorem edge_connected : edge.Connected := by
  constructor
  intro x y
  by_cases h : x = y
  · subst y; exact ⟨.nil⟩
  · have he : edge.Adj x y := h
    exact ⟨he.toWalk⟩

theorem edge_bound (y : Fin 2) : edge.dist 0 y ≤ 1 := by
  by_cases h : (0 : Fin 2) = y
  · subst y; simp
  · exact (SimpleGraph.dist_eq_one_iff_adj.mpr (show edge.Adj 0 y from h)).le

abbrev X (L : ℕ) := spider (Fin 4) L □ edge

noncomputable def a (L : ℕ) := aw (X L)

theorem vertex_count (L : ℕ) : Fintype.card (Vertex (Fin 4) L × Fin 2) = 8*L+2 := by
  simp [Vertex,Fintype.card_option]
  omega

theorem main_segment (L : ℕ) :
    Segment (X L) (fun i => (ray L (0 : Fin 4) i,(0 : Fin 2))) L 1 :=
  (spider_segment _ L).product (spider_connected _ _) edge_connected _ edge_bound

end RainbowFour
