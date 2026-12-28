import Extend

/-! Three marks are enough for sharpness. At some positions they persist for
every length. At others there is no extension even with arbitrary new colours. -/
namespace RainbowFour.Lift
open Finset SimpleGraph
variable {L M : ℕ} {x y z : V L}

private theorem odd_no_meet (h : (X L).dist x y % 2 = 1) (w : V L) :
    (X L).dist x w ≠ (X L).dist w y := by
  intro he
  have h₁ := distance_parity x y
  have h₂ := distance_parity x w
  have h₃ := distance_parity w y
  change (X L).dist _ _ % 2 = _ at h₁ h₂ h₃
  omega

private theorem triple
    (h₁ : (X L).dist x y % 2 = 1) (h₂ : (X L).dist x z % 2 = 1)
    (h₃ : (X L).dist y z % 2 = 0) (hd : (X L).dist x y ≠ (X L).dist x z)
    (f : ∀ w, (X L).dist x y = (X L).dist y w →
      (X L).dist y w = (X L).dist w z → False)
    (g : ∀ w, (X L).dist x z = (X L).dist z w →
      (X L).dist z w = (X L).dist w y → False) :
    Separated (X L) {x,y,z} := by
  have hxy := SimpleGraph.dist_comm (G := X L) (u := y) (v := x)
  have hxz := SimpleGraph.dist_comm (G := X L) (u := z) (v := x)
  have hyz := SimpleGraph.dist_comm (G := X L) (u := z) (v := y)
  have h₄ : (X L).dist y x % 2 = 1 := by omega
  have h₅ : (X L).dist z x % 2 = 1 := by omega
  constructor
  · intro a ha b hb c hc ab ac bc
    simp only [mem_insert,mem_singleton] at ha hb hc
    rcases ha with rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl <;>
      rcases hc with rfl | rfl | rfl <;> first | contradiction | omega
  · intro a ha b hb c hc ab ac bc w u v
    simp only [mem_insert,mem_singleton] at ha hb hc
    rcases ha with rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl <;>
      rcases hc with rfl | rfl | rfl <;>
      first | contradiction | exact f w u v | exact g w u v |
        exact odd_no_meet h₁ w v | exact odd_no_meet h₂ w v |
        exact odd_no_meet h₄ w v | exact odd_no_meet h₅ w v

def fixedThree (L : ℕ) : Finset (V L) :=
  {P L 1 2 1,P L 0 2 0,P L 0 0 0}

theorem fixed_ok (hL : 2 ≤ L) : Separated (X L) (fixedThree L) := by
  have a : (X L).dist (P L 1 2 1) (P L 0 2 0) = 5 := by
    rw [dist _ _ hL hL]
    decide
  have b : (X L).dist (P L 1 2 1) (P L 0 0 0) = 3 := by
    rw [dist _ _ hL (Nat.zero_le _)]
    decide
  have c : (X L).dist (P L 0 2 0) (P L 0 0 0) = 2 := by
    rw [dist _ _ hL (Nat.zero_le _)]
    decide
  have mid (w : V L) (hw : (X L).dist (P L 0 2 0) w = (X L).dist (P L 0 0 0) w) :
      (X L).dist (P L 0 0 0) w ≤ 2 := by
    obtain ⟨f,k,l,hk,rfl⟩ := describe w
    rw [dist _ _ hL hk,dist _ _ (Nat.zero_le _) hk] at hw
    rw [dist _ _ (Nat.zero_le _) hk]
    split_ifs at * <;> simp only [gap,Fin.val_zero] at hw ⊢ <;> omega
  apply triple (by rw [a]) (by rw [b]) (by rw [c]) (by omega)
  · intro w e₁ e₂
    rw [SimpleGraph.dist_comm (u := w)] at e₂
    have := mid w e₂
    omega
  · intro w e₁ e₂
    rw [SimpleGraph.dist_comm (u := w)] at e₂
    have := mid w e₂.symm
    omega

theorem fixed_card (hL : 2 ≤ L) : (fixedThree L).card = 3 := by
  have e : P L 0 2 0 ≠ P L 0 0 0 := by
    intro h
    have := congrArg ht h
    rw [height _ hL,height _ (Nat.zero_le _)] at this
    omega
  have a : P L 1 2 1 ≠ P L 0 2 0 := fun p => (by decide : (1 : Fin 2) ≠ 0) (congrArg Prod.snd p)
  have b : P L 1 2 1 ≠ P L 0 0 0 := fun p => (by decide : (1 : Fin 2) ≠ 0) (congrArg Prod.snd p)
  simp [fixedThree,card_insert_of_notMem,e,a,b]

abbrev A (L : ℕ) := P L 0 L 0
abbrev B (L : ℕ) := P L 1 L 1
abbrev C (L : ℕ) := P L 0 (L-1) 0
abbrev O (L : ℕ) (b : Fin 2) := P L 3 L b

def trapped (L : ℕ) : Finset (V L) := {A L,B L,C L}

theorem trapped_ok (hL : 2 ≤ L) : Separated (X L) (trapped L) := by
  have t : L-1 ≤ L := by omega
  have a : (X L).dist (A L) (B L) = 2*L+1 := by
    rw [dist _ _ le_rfl le_rfl]
    simp [gap]
    omega
  have b : (X L).dist (A L) (C L) = 1 := by
    rw [dist _ _ le_rfl t]
    simp [gap]
    omega
  have c : (X L).dist (B L) (C L) = 2*L := by
    rw [dist _ _ le_rfl t]
    simp [gap]
    omega
  apply triple (by omega) (by omega) (by omega) (by omega)
  · intro w p q
    have hw : (X L).dist w (C L) ≤ 2*L := by
      obtain ⟨f,k,l,hk,rfl⟩ := describe w
      rw [dist f _ hk t]
      split <;> simp only [gap,Fin.val_zero] <;> omega
    omega
  · intro w p q
    obtain ⟨f,k,l,hk,rfl⟩ := describe w
    rw [b,dist _ f t hk] at p
    rw [dist _ f t hk,dist f _ hk le_rfl] at q
    split_ifs at p q <;> simp only [gap,Fin.val_zero,Fin.val_one] at p q <;> omega

theorem trapped_card (hL : 2 ≤ L) : (trapped L).card = 3 := by
  have ab : A L ≠ B L := off (by decide) le_rfl le_rfl (by omega)
  have bc : B L ≠ C L := off (by decide) le_rfl (by omega) (by omega)
  have ac : A L ≠ C L := by
    intro he
    have := congrArg ht he
    rw [height _ le_rfl,height _ (show L-1 ≤ L by omega)] at this
    omega
  simp [trapped,card_insert_of_notMem,ab,ac,bc]

theorem unmarked (hL : 2 ≤ L) (b : Fin 2) : O L b ∉ trapped L := by
  simp only [trapped,mem_insert,mem_singleton]
  rintro (h|h|h)
  · exact off (by decide) le_rfl le_rfl (by omega) h
  · exact off (by decide) le_rfl le_rfl (by omega) h
  · exact off (by decide) le_rfl (by omega) (by omega) h

#print axioms RainbowFour.Lift.fixed_ok
#print axioms RainbowFour.Lift.fixed_card
#print axioms RainbowFour.Lift.trapped_ok
#print axioms RainbowFour.Lift.trapped_card
#print axioms RainbowFour.Lift.unmarked
end RainbowFour.Lift
