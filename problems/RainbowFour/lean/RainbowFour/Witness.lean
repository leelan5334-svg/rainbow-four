import RainbowFour.Metric

/-! A concrete 35-colouring on 514 vertices. Only the 34 labelled points
have to be checked. Geometry eliminates the quantifier over the fourth vertex. -/

namespace RainbowFour.Witness
open Finset SimpleGraph

abbrev Code := Fin 2 × Fin 4 × Fin 64
abbrev V (L : ℕ) := Vertex (Fin 4) L × Fin 2
variable {L : ℕ}

/-- Layer, arm, and depth MINUS ONE. -/
def marks : List Code :=
  [ (0,0,24),(0,0,42),(0,0,44),(0,0,53),
    (0,1,33),(0,1,37),(0,1,55),(0,1,61),
    (0,2,35),(0,2,57),(0,2,58),(0,2,62),(0,2,63),
    (0,3,26),(0,3,28),(0,3,31),(0,3,46),(0,3,48),
    (1,0,26),(1,0,28),(1,0,31),(1,0,46),(1,0,48),
    (1,1,33),(1,1,37),(1,1,51),(1,1,55),
    (1,2,35),(1,2,39),(1,2,40),
    (1,3,24),(1,3,42),(1,3,44),(1,3,53) ]

def point (hL : 64 ≤ L) (v : Code) : V L :=
  (some (v.2.1,⟨v.2.2.val,lt_of_lt_of_le v.2.2.isLt hL⟩),v.1)

def d (x y : Code) : ℕ :=
  (if x.2.1 = y.2.1 then gap x.2.2.val y.2.2.val
   else x.2.2.val + 1 + (y.2.2.val + 1)) + (if x.1 = y.1 then 0 else 1)

private theorem ed (i j : Fin 2) : edge.dist i j = if i = j then 0 else 1 := by
  split
  · next he => rw [he,SimpleGraph.dist_self]
  · next he => exact SimpleGraph.dist_eq_one_iff_adj.mpr (show edge.Adj i j from he)

theorem metric (hL : 64 ≤ L) (x y : Code) : (X L).dist (point hL x) (point hL y) = d x y := by
  simp only [point,X,product_dist (spider_connected _ _) edge_connected,ed,spider_dist,delta,d]

private theorem tree_case {a b c : Fin 4} {i j k u v D : ℕ}
    (hi : 0 < i) (hj : 0 < j) (hu : u ≤ 1) (hv : v ≤ 1)
    (h₁ : (if a = c then gap i k else i+k) + u = D)
    (h₂ : (if b = c then gap j k else j+k) + v = D)
    (he : gap i j ≠ gap u v) :
    2*D = (if a = b then gap i j else i+j) + (u+v) := by
  unfold gap at *
  by_cases hac : a = c
  · subst c
    by_cases hab : a = b
    · subst b; simp only [↓reduceIte] at *; omega
    · simp only [hab,Ne.symm hab,↓reduceIte] at *; omega
  · by_cases hbc : b = c
    · subst c; simp only [hac,↓reduceIte] at *; omega
    · simp only [hac,hbc,↓reduceIte] at *; omega

theorem midpoint (hL : 64 ≤ L) (y z : Code) (w : V L)
    (hn : gap y.2.2.val z.2.2.val ≠ (if y.1 = z.1 then 0 else 1))
    (he : (X L).dist (point hL y) w = (X L).dist w (point hL z)) :
    2*(X L).dist (point hL y) w = d y z ∨
      (y.1 = z.1 ∧ 2*(X L).dist (point hL y) w = d y z+2) := by
  rcases w with ⟨w,l⟩
  obtain ⟨c,k,hk,rfl⟩ := vertex_cases w
  let u := if y.1 = l then 0 else 1
  let v := if z.1 = l then 0 else 1
  have layer : gap u v = if y.1 = z.1 then 0 else 1 := by
    unfold u v gap
    split_ifs <;> omega
  have hn' : gap (y.2.2.val+1) (z.2.2.val+1) ≠ gap u v := by
    rw [layer]
    simpa [gap] using hn
  let D := (X L).dist (point hL y) (ray L c k,l)
  have formula (x : Code) :
      (X L).dist (point hL x) (ray L c k,l) =
        (if x.2.1 = c then gap (x.2.2.val+1) k else x.2.2.val+1+k) +
          (if x.1 = l then 0 else 1) := by
    have hx : point hL x = (ray L x.2.1 (x.2.2.val+1),x.1) := by
      simp [point,ray,lt_of_lt_of_le x.2.2.isLt hL]
    rw [hx]
    simp only [X,product_dist (spider_connected _ _) edge_connected,ed,
      spider_dist,delta_ray x.2.1 c (lt_of_lt_of_le x.2.2.isLt hL) hk]
  rw [SimpleGraph.dist_comm (u := (ray L c k,l))] at he
  have hh := tree_case (a := y.2.1) (b := z.2.1) (c := c) (k := k) (D := D)
    (Nat.succ_pos _) (Nat.succ_pos _) (by split <;> decide) (by split <;> decide)
    (formula y).symm ((formula z).symm.trans he.symm) hn'
  change 2*D = _ ∨ (_ ∧ 2*D = _)
  unfold d
  simp only [gap] at hh ⊢
  split_ifs at * <;> omega

def ok (x y z : Code) : Prop :=
  x ≠ y → x ≠ z → y ≠ z →
  d x y ≠ d y z ∧ gap y.2.2.val z.2.2.val ≠ (if y.1 = z.1 then 0 else 1) ∧
  2*d x y ≠ d y z ∧ (y.1 = z.1 → 2*d x y ≠ d y z + 2)

instance (x y z : Code) : Decidable (ok x y z) := by unfold ok; infer_instance

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem verified :
    (marks.all fun x => marks.all fun y => marks.all fun z => decide (ok x y z)) = true := by
  decide +kernel

theorem triple {x y z : Code} (hx : x ∈ marks) (hy : y ∈ marks) (hz : z ∈ marks) :
    ok x y z :=
  of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp verified x hx) y hy) z hz)

theorem from64 (hL : 64 ≤ L) : 36 ≤ a L := by
  let S := marks.toFinset.image (point hL)
  have mem {v : V L} (h : v ∈ S) : ∃ x ∈ marks, point hL x = v := by
    simpa [S] using h
  have sep : Separated (X L) S := by
    constructor
    · intro a ha b hb c hc ab ac bc
      obtain ⟨x,hx,rfl⟩ := mem ha
      obtain ⟨y,hy,rfl⟩ := mem hb
      obtain ⟨z,hz,rfl⟩ := mem hc
      rw [metric,metric]
      exact (triple hx hy hz (mt (congrArg (point hL)) ab)
        (mt (congrArg (point hL)) ac) (mt (congrArg (point hL)) bc)).1
    · intro a ha b hb c hc ab ac bc w he hf
      obtain ⟨x,hx,rfl⟩ := mem ha
      obtain ⟨y,hy,rfl⟩ := mem hb
      obtain ⟨z,hz,rfl⟩ := mem hc
      obtain ⟨_,hn,h₁,h₂⟩ := triple hx hy hz (mt (congrArg (point hL)) ab)
        (mt (congrArg (point hL)) ac) (mt (congrArg (point hL)) bc)
      have hm := midpoint hL y z w hn hf
      rw [← he,metric] at hm
      exact hm.elim h₁ (fun h => h₂ h.1 h.2)
  have ho : (none,0) ∉ S := by
    intro h
    obtain ⟨x,_,he⟩ := mem h
    simp [point] at he
  have card : S.card = 34 := by
    have hi : Function.Injective (point hL) := by
      rintro ⟨b,a,i⟩ ⟨c,d,j⟩ he
      simpa [point,Fin.ext_iff,and_comm,and_left_comm,and_assoc] using he
    unfold S
    rw [card_image_of_injective _ hi,List.toFinset_card_of_nodup
      (by decide +kernel : marks.Nodup)]
    rfl
  have h := sep.lower ⟨_,ho⟩
  rw [card] at h
  exact h

theorem lower64 : 36 ≤ a 64 := from64 le_rfl

end RainbowFour.Witness
