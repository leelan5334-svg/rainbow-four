import RainbowFour.KTransfer

/-! Long unbranched paths in arbitrary ambient graphs, including cycles.
Shortest walks of bounded length cannot escape through the endpoints. -/
namespace RainbowFour.General
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} {H : SimpleGraph V} {p : ℕ → V} {L i j : ℕ}

/-- A simple path indexed from 0 to L with no exits at internal vertices.
There is no assumption that its endpoints are far apart in the graph. -/
structure Corridor (H : SimpleGraph V) (p : ℕ → V) (L : ℕ) : Prop where
  simple : ∀ i ≤ L, ∀ j ≤ L, p i = p j → i = j
  edge : ∀ i < L, H.Adj (p i) (p (i+1))
  inner : ∀ i, 0 < i → i < L → ∀ w, H.Adj (p i) w → w = p (i-1) ∨ w = p (i+1)

namespace Corridor

theorem forward (c : Corridor H p L) (hij : i ≤ j) (hj : j ≤ L) :
    ∃ w : H.Walk (p i) (p j), w.length = j-i := by
  induction j, hij using Nat.le_induction with
  | base => exact ⟨.nil,by simp⟩
  | succ j hij ih =>
    obtain ⟨w,hw⟩ := ih (by omega)
    exact ⟨w.append (c.edge _ hj).toWalk,by simp [hw]; omega⟩

theorem upper (c : Corridor H p L) (hi : i ≤ L) (hj : j ≤ L) :
    H.dist (p i) (p j) ≤ gap i j := by
  rcases le_total i j with h|h
  · obtain ⟨w,hw⟩ := c.forward h hj
    exact (SimpleGraph.dist_le w).trans (by unfold gap; omega)
  rw [SimpleGraph.dist_comm]
  obtain ⟨w,hw⟩ := c.forward h hi
  exact (SimpleGraph.dist_le w).trans (by unfold gap; omega)

theorem trapped (c : Corridor H p L) {x y : V} (w : H.Walk x y)
    (hx : x = p i) (lo : w.length ≤ i) (hi : i+w.length ≤ L) :
    ∃ j ≤ L, y = p j ∧ gap i j ≤ w.length := by
  induction w generalizing i with
  | nil => exact ⟨i,by omega,hx,by simp [gap]⟩
  | @cons x y z edge w ih =>
    rw [SimpleGraph.Walk.length_cons] at lo hi ⊢
    have ha : H.Adj (p i) y := hx ▸ edge
    rcases c.inner i (by omega) (by omega) y ha with he|he
    · obtain ⟨j,hj,eq,hg⟩ := ih he (by omega) (by omega)
      exact ⟨j,hj,eq,by unfold gap at hg ⊢; omega⟩
    obtain ⟨j,hj,eq,hg⟩ := ih he (by omega) (by omega)
    exact ⟨j,hj,eq,by unfold gap at hg ⊢; omega⟩

theorem locate (c : Corridor H p L) (hc : H.Connected) {x : V}
    (lo : H.dist (p i) x ≤ i) (hi : i+H.dist (p i) x ≤ L) :
    ∃ j ≤ L, x = p j ∧ H.dist (p i) x = gap i j := by
  obtain ⟨w,hw⟩ := hc.exists_walk_length_eq_dist (p i) x
  obtain ⟨j,hj,he,hg⟩ := c.trapped w rfl (by omega) (by omega)
  refine ⟨j,hj,he,le_antisymm ?_ (hg.trans_eq hw)⟩
  rw [he]
  exact c.upper (by omega) hj

theorem local_dist (c : Corridor H p L) (hc : H.Connected)
    (hj : j ≤ L) (lo : gap i j ≤ i) (hi : i+gap i j ≤ L) :
    H.dist (p i) (p j) = gap i j := by
  have hu := c.upper (i := i) (by omega) hj
  obtain ⟨r,hr,he,hg⟩ := c.locate hc (hu.trans lo) (by omega)
  rw [← c.simple _ hj _ hr he] at hg
  exact hg

/-- The first half of the interior is isometric. -/
theorem left (c : Corridor H p L) (hc : H.Connected) :
    OnLine H (fun i => p (i+1)) (L/2) := by
  intro i hi j hj
  rw [show gap i j = gap (i+1) (j+1) by unfold gap; omega]
  rcases le_total j i with h|h
  · exact c.local_dist hc (by omega) (by unfold gap; omega) (by unfold gap; omega)
  rw [SimpleGraph.dist_comm,show gap (i+1) (j+1) = gap (j+1) (i+1) by unfold gap; omega]
  exact c.local_dist hc (by omega) (by unfold gap; omega) (by unfold gap; omega)

/-- The other half may overlap the first one in the central vertex. -/
theorem right (c : Corridor H p L) (hc : H.Connected) :
    OnLine H (fun i => p (L-(i+1))) (L/2) := by
  intro i hi j hj
  rw [show gap i j = gap (L-(i+1)) (L-(j+1)) by unfold gap; omega]
  rcases le_total j i with h|h
  · exact c.local_dist hc (by omega) (by unfold gap; omega) (by unfold gap; omega)
  rw [SimpleGraph.dist_comm,
    show gap (L-(i+1)) (L-(j+1)) = gap (L-(j+1)) (L-(i+1)) by unfold gap; omega]
  exact c.local_dist hc (by omega) (by unfold gap; omega) (by unfold gap; omega)

/-- The central block has ceil(L/3) positions. Its short midpoint
condition is sufficient even when the two far ends are adjacent. -/
theorem middle (c : Corridor H p L) (hc : H.Connected) (hl : 0 < L) :
    Window H (fun i => p ((L+2)/3+i)) ((L+2)/3) 0 := by
  let M := (L+2)/3
  change Window H (fun i => p (M+i)) M 0
  have size : 0 < M ∧ 3*M ≤ L+2 := by unfold M; omega
  refine ⟨?_,⟨p 0,?_⟩,?_⟩
  · intro i hi j hj
    rw [show gap i j = gap (M+i) (M+j) by unfold gap; omega]
    exact c.local_dist hc (by omega) (by unfold gap; omega) (by unfold gap; omega)
  · intro i hi he
    have := c.simple (M+i) (by omega) 0 (by omega) he
    omega
  · intro i hi j hj hn w he hw
    obtain ⟨u,hu,eu,du⟩ := c.locate hc (i := M+i) (x := w) (by omega) (by omega)
    obtain ⟨v,hv,ev,dv⟩ := c.locate hc (i := M+j) (x := w) (by omega) (by omega)
    have := c.simple u hu v hv (eu.symm.trans ev)
    subst v
    refine ⟨0,le_rfl,?_⟩
    unfold gap at du dv ⊢
    omega

end Corridor
end
end RainbowFour.General
