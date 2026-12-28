import Three

/-! No colour whatsoever is available for a specific new vertex. -/
namespace RainbowFour.Lift
open Finset SimpleGraph
variable {L M : ℕ}

private theorem forced {D : Type*} {G : SimpleGraph D} {T : Type*} (g : D → T)
    (x y z p q w : D) (d : ℕ)
    (xy : g x ≠ g y) (xz : g x ≠ g z) (yz : g y ≠ g z)
    (xp : g x ≠ g p) (yp : g y ≠ g p) (zp : g z ≠ g p) (same : g p = g q)
    (f₁ : G.dist x y = d) (f₂ : G.dist y w = d) (f₃ : G.dist w z = d)
    (f₄ : G.dist p y = d) (f₅ : G.dist q x = d) (f₆ : G.dist w q = d) :
    Rainbow G g := by
  by_cases a : g w = g x
  · exact ⟨p,y,w,z,by rw [a]; unfold Different; grind,f₄.trans f₂.symm,f₂.trans f₃.symm⟩
  by_cases b : g w = g y
  · exact ⟨z,w,q,x,by rw [b,← same]; unfold Different; grind,
      SimpleGraph.dist_comm.trans (f₃.trans f₆.symm),f₆.trans f₅.symm⟩
  by_cases c : g w = g z
  · exact ⟨q,x,y,w,by rw [c,← same]; unfold Different; grind,f₅.trans f₁.symm,f₁.trans f₂.symm⟩
  exact ⟨x,y,w,z,by unfold Different; grind,f₁.trans f₂.symm,f₂.trans f₃.symm⟩

/-- Even an extension that renames colours and introduces arbitrarily many
new ones cannot respect the old partition. -/
theorem cannot_extend (hL : 2 ≤ L) (hm : L < M) {T : Type*} (g : V M → T)
    (keep : ∀ x y : V L, g (lift hm.le x) = g (lift hm.le y) ↔
      paint (trapped L) x = paint (trapped L) y) : Rainbow (X M) g := by
  have ma : A L ∈ trapped L := by simp [trapped]
  have mb : B L ∈ trapped L := by simp [trapped]
  have mc : C L ∈ trapped L := by simp [trapped]
  have ab : A L ≠ B L := off (by decide) le_rfl le_rfl (by omega)
  have bc : B L ≠ C L := off (by decide) le_rfl (by omega) (by omega)
  have ac : A L ≠ C L := by
    intro he
    have := congrArg ht he
    rw [height _ le_rfl,height _ (show L-1 ≤ L by omega)] at this
    omega
  have diff {x y : V L} (hx : x ∈ trapped L) (hne : x ≠ y) :
      g (lift hm.le x) ≠ g (lift hm.le y) := mt (keep x y).mp (unique hx hne)
  have old {x : V L} (hx : x ∈ trapped L) : x ≠ O L 0 :=
    fun e => unmarked hL 0 (e ▸ hx)
  have same : g (lift hm.le (O L 0)) = g (lift hm.le (O L 1)) :=
    (keep _ _).mpr (by simp [paint,unmarked hL])
  apply forced g (lift hm.le (A L)) (lift hm.le (B L)) (lift hm.le (C L))
    (lift hm.le (O L 0)) (lift hm.le (O L 1)) (P M 2 (L+1) 1) (2*L+1)
    (diff ma ab) (diff ma ac) (diff mb bc) (diff ma (old ma)) (diff mb (old mb))
    (diff mc (old mc)) same
  all_goals
    simp only [A,B,C,O,liftP hm.le _ le_rfl,liftP hm.le _ (show L-1 ≤ L by omega)]
    rw [dist _ _ (by omega) (by omega)]
    simp [gap]
    omega

#print axioms RainbowFour.Lift.cannot_extend
end RainbowFour.Lift
