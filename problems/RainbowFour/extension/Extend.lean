import Radii

/-! Embedding in any longer four-armed tree commutes with every rung.
The argument excludes all new midpoint witnesses, even beyond the first new layer. -/
namespace RainbowFour.Lift
open SimpleGraph Finset
variable {L M : ℕ} {S : Finset (V L)}

def lift (h : L ≤ M) (p : V L) : V M :=
  (p.1.map fun (a,i) => (a,Fin.castLE h i),p.2)

theorem liftP (h : L ≤ M) (a : Fin 4) {i : ℕ} (hi : i ≤ L) (b : Fin 2) :
    lift h (P L a i b) = P M a i b := by
  cases i with
  | zero => rfl
  | succ k =>
    have hk : k < L := hi
    simp [lift,P,ray,hk,hk.trans_le h,Fin.castLE]

theorem isometry (h : L ≤ M) (x y : V L) :
    (X M).dist (lift h x) (lift h y) = (X L).dist x y := by
  obtain ⟨a,i,b,hi,rfl⟩ := describe x
  obtain ⟨c,j,e,hj,rfl⟩ := describe y
  rw [liftP h a hi,liftP h c hj,dist a c (hi.trans h) (hj.trans h),dist a c hi hj]

theorem injective (h : L ≤ M) : Function.Injective (lift h) := by
  intro x y he
  by_contra ne
  have hpos := pos ne
  rw [← isometry h,he,SimpleGraph.dist_self] at hpos
  omega

/-- Two old points equidistant from an exterior vertex have radial
difference precisely equal to their layer difference. -/
theorem outside_rule {a c f : Fin 4} {i j k : ℕ} {b e l : Fin 2}
    (hi : i ≤ L) (hj : j ≤ L) (hk : L < k) (hu : k ≤ M)
    (he : (X M).dist (P M a i b) (P M f k l) =
          (X M).dist (P M c j e) (P M f k l)) :
    gap i j = gap b.val e.val := by
  rw [dist a f (by omega) hu,dist c f (by omega) hu] at he
  have layer : gap (gap b.val l.val) (gap e.val l.val) = gap b.val e.val := by
    unfold gap
    omega
  rw [← layer]
  have ub : gap b.val l.val ≤ 1 := by unfold gap; omega
  have ue : gap e.val l.val ≤ 1 := by unfold gap; omega
  generalize gap b.val l.val = r at ub he ⊢
  generalize gap e.val l.val = s at ue he ⊢
  clear layer
  split_ifs at he <;> simp only [gap] at he ⊢ <;> omega

theorem midpoint_old (h : L ≤ M) (sep : Separated (X L) S) (hs : 4 ≤ S.card)
    {y z : V L} (hy : y ∈ S) (hz : z ∈ S) (hn : y ≠ z) (w : V M)
    (hw : (X M).dist (lift h y) w = (X M).dist w (lift h z)) :
    ∃ v : V L, lift h v = w := by
  obtain ⟨f,k,l,hk,rfl⟩ := describe w
  by_cases old : k ≤ L
  · exact ⟨P L f k l,liftP h f old l⟩
  obtain ⟨a,i,b,hi,rfl⟩ := describe y
  obtain ⟨c,j,e,hj,rfl⟩ := describe z
  rw [liftP h a hi,liftP h c hj,SimpleGraph.dist_comm (u := P M f k l)] at hw
  exact (radii sep hs hi hj hy hz hn (outside_rule hi hj (by omega) hk hw)).elim

theorem stable (h : L ≤ M) (sep : Separated (X L) S) (hs : 4 ≤ S.card) :
    Separated (X M) (S.image (lift h)) := by
  constructor
  · intro x hx y hy z hz xy xz yz he
    obtain ⟨x,hx₀,rfl⟩ := mem_image.mp hx
    obtain ⟨y,hy₀,rfl⟩ := mem_image.mp hy
    obtain ⟨z,hz₀,rfl⟩ := mem_image.mp hz
    rw [isometry,isometry] at he
    exact sep.straight x hx₀ y hy₀ z hz₀ (mt (congrArg (lift h)) xy)
      (mt (congrArg (lift h)) xz) (mt (congrArg (lift h)) yz) he
  · intro x hx y hy z hz xy xz yz w e f
    obtain ⟨x,hx₀,rfl⟩ := mem_image.mp hx
    obtain ⟨y,hy₀,rfl⟩ := mem_image.mp hy
    obtain ⟨z,hz₀,rfl⟩ := mem_image.mp hz
    have neq := mt (congrArg (lift h)) yz
    obtain ⟨v,rfl⟩ := midpoint_old h sep hs hy₀ hz₀ neq w f
    rw [isometry,isometry] at e f
    exact sep.bent x hx₀ y hy₀ z hz₀ (mt (congrArg (lift h)) xy)
      (mt (congrArg (lift h)) xz) neq v e f

theorem paint_avoids (sep : Separated (X L) S) : ¬ Rainbow (X L) (paint S) := by
  have inside {u v : V L} (hne : paint S u ≠ paint S v) (hu : u ∉ S) : v ∈ S := by
    by_contra hv
    exact hne (by simp [paint,hu,hv])
  rintro ⟨a,b,c,d,⟨ab,ac,ad,bc,bd,cd⟩,h₁,h₂⟩
  have na := mt (congrArg (paint S)) ab
  have nb := mt (congrArg (paint S)) ac
  have nc := mt (congrArg (paint S)) ad
  have nd := mt (congrArg (paint S)) bc
  have ne := mt (congrArg (paint S)) bd
  have nf := mt (congrArg (paint S)) cd
  by_cases ha : a ∈ S
  · by_cases hb : b ∈ S
    · by_cases hc : c ∈ S
      · exact sep.straight a ha b hb c hc na nb nd h₁
      · exact sep.bent a ha b hb d (inside cd hc) na nc ne c h₁ h₂
    · exact sep.bent d (inside bd hb) c (inside bc hb) a ha (Ne.symm nf) (Ne.symm nc) (Ne.symm nb) b
        (SimpleGraph.dist_comm.trans (h₂.symm.trans SimpleGraph.dist_comm))
        (SimpleGraph.dist_comm.trans (h₁.symm.trans SimpleGraph.dist_comm))
  · exact sep.straight b (inside ab ha) c (inside ac ha) d (inside ad ha) nd ne nf h₂

theorem persistence (hL : 1 ≤ L) (h : L ≤ M) (hs : 4 ≤ S.card)
    (avoid : ¬ Rainbow (X L) (paint S)) :
    ¬ Rainbow (X M) (paint (S.image (lift h))) :=
  paint_avoids (stable h (separate hL avoid) hs)

theorem lower_forever (hL : 1 ≤ L) (h : L ≤ M) (hs : 4 ≤ S.card)
    (avoid : ¬ Rainbow (X L) (paint S)) (out : ∃ x, x ∉ S) :
    S.card + 2 ≤ a M := by
  obtain ⟨x,hx⟩ := out
  have ho : lift h x ∉ S.image (lift h) := by
    intro hmem
    obtain ⟨y,hy,he⟩ := mem_image.mp hmem
    exact hx (injective h he ▸ hy)
  have hh := (stable h (separate hL avoid) hs).lower ⟨_,ho⟩
  rw [card_image_of_injective _ (injective h)] at hh
  exact hh

theorem monotone_at_private_optimum (hL : 1 ≤ L) (h : L ≤ M)
    (avoid : ¬ Rainbow (X L) (paint S)) (out : ∃ x, x ∉ S)
    (opt : a L = S.card + 2) : a L ≤ a M := by
  rw [opt]
  by_cases big : 4 ≤ S.card
  · exact lower_forever hL h big avoid out
  · exact le_trans (by omega : S.card + 2 ≤ 5)
      (five_le (0 : Fin 4) 1 (by decide) (hL.trans h))

#print axioms RainbowFour.Lift.isometry
#print axioms RainbowFour.Lift.injective
#print axioms RainbowFour.Lift.outside_rule
#print axioms RainbowFour.Lift.midpoint_old
#print axioms RainbowFour.Lift.stable
#print axioms RainbowFour.Lift.paint_avoids
#print axioms RainbowFour.Lift.persistence
#print axioms RainbowFour.Lift.lower_forever
#print axioms RainbowFour.Lift.monotone_at_private_optimum

end RainbowFour.Lift
