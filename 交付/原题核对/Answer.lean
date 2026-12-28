import Question
import RainbowFour

/-!
Bridge from the independent question to the three growth results.
Only this file imports the proof project.
-/
namespace Question
open SimpleGraph Finset RainbowFour
variable {L : ℕ}

theorem same_arm_edges (x y : Site L) :
    (spider (Fin 4) L).Adj x y ↔ nextOnArm x y ∨ nextOnArm y x := by
  change delta x y = 1 ↔ _
  rcases x with _|⟨a,i⟩ <;> rcases y with _|⟨b,j⟩
  · simp [delta,nextOnArm]
  · simp [delta,nextOnArm]
  · simp [delta,nextOnArm]
  · by_cases h : a = b
    · subst a
      simp only [delta,nextOnArm,gap,ite_true,true_and]
      omega
    · simp [delta,nextOnArm,h,Ne.symm h]
      omega

theorem same_graph (L : ℕ) : diagram L = X L := by
  ext x y
  change (_ ∧ (_ ∨ _)) ∨ (_ ∧ _) ↔
    ((spider (Fin 4) L).Adj x.1 y.1 ∧ x.2 = y.2) ∨ (x.2 ≠ y.2 ∧ x.1 = y.1)
  rw [same_arm_edges]
  tauto

theorem connected (L : ℕ) : (diagram L).Connected := by
  rw [same_graph]
  exact (spider_connected (Fin 4) L).boxProd edge_connected

theorem same_four (paint : Point L → ℕ) : finds paint ↔ Rainbow (X L) paint := by
  rw [← same_graph]
  constructor
  · rintro ⟨p,d,_,hc,_,h⟩
    have ne (i j : Fin 4) (hij : i ≠ j) : paint (p i) ≠ paint (p j) :=
      fun he => hij (hc he)
    exact ⟨p 0,p 1,p 2,p 3,
      ⟨ne 0 1 (by decide),ne 0 2 (by decide),ne 0 3 (by decide),
       ne 1 2 (by decide),ne 1 3 (by decide),ne 2 3 (by decide)⟩,
      (h 0).trans (h 1).symm,(h 1).trans (h 2).symm⟩
  · rintro ⟨a,b,c,d,⟨ab,ac,ad,bc,bd,cd⟩,h₁,h₂⟩
    let p : Fin 4 → Point L := ![a,b,c,d]
    have hi : Function.Injective (paint ∘ p) := by
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [p,ab,ac,ad,bc,bd,cd,Ne.symm ab,Ne.symm ac,Ne.symm ad,
          Ne.symm bc,Ne.symm bd,Ne.symm cd]
    have hp : 0 < (diagram L).dist a b :=
      Nat.pos_of_ne_zero fun e => ab (congrArg paint ((connected L).dist_eq_zero_iff.mp e))
    refine ⟨p,_,hi.of_comp,hi,hp,?_⟩
    intro i
    fin_cases i
    · rfl
    · exact h₁.symm
    · exact (h₁.trans h₂).symm

theorem same_colouring (L r : ℕ) :
    (∀ paint : Point L → ℕ, (univ.image paint).card = r → finds paint) ↔ Forces (X L) r := by
  constructor
  · intro h f hf
    let g : Fin r → ℕ := Fin.val
    have size : (univ.image (g ∘ f)).card = r := by
      rw [← image_image,image_univ_of_surjective hf,card_image_of_injective _ Fin.val_injective]
      simp
    exact ((same_four _).mp (h _ size)).of_comp
  · intro h paint hc
    let C := univ.image paint
    have card : Fintype.card ↥C = r := by rw [Fintype.card_coe]; exact hc
    let e := Fintype.equivFinOfCardEq card
    let u : Point L → ↥C := fun v => ⟨paint v,mem_image.mpr ⟨v,mem_univ _,rfl⟩⟩
    have hu : Function.Surjective u := by
      rintro ⟨z,hz⟩
      obtain ⟨v,_,hv⟩ := mem_image.mp hz
      exact ⟨v,Subtype.ext hv⟩
    obtain ⟨a,b,c,d,⟨ab,ac,ad,bc,bd,cd⟩,h₁,h₂⟩ := h (e ∘ u) (e.surjective.comp hu)
    have keep {v w} (hne : (e ∘ u) v ≠ (e ∘ u) w) : paint v ≠ paint w :=
      fun hx => hne (congrArg e (show u v = u w from Subtype.ext hx))
    exact (same_four paint).mpr ⟨a,b,c,d,⟨keep ab,keep ac,keep ad,keep bc,keep bd,keep cd⟩,h₁,h₂⟩

theorem same_threshold : threshold = RainbowFour.a := by
  funext L
  unfold threshold RainbowFour.a aw
  congr 1
  ext r
  exact and_congr_right fun _ => same_colouring L r

theorem least_forcing (L : ℕ) :
    IsLeast {r : ℕ | 0 < r ∧
      ∀ paint : Point L → ℕ, (univ.image paint).card = r → finds paint} (RainbowFour.a L) := by
  have hs := aw_spec (X L)
  exact ⟨⟨hs.1,(same_colouring L _).mpr hs.2⟩,
    fun r hr => aw_le hr.1 ((same_colouring L r).mp hr.2)⟩

theorem answered : conclusion := by
  unfold conclusion
  rw [same_threshold]
  exact ⟨fun L => ⟨vertex_count L,connected L⟩,least_forcing,a_one,fun _ _ h => elementary h,
    fun _ h => Witness.from64 h,fun L _ => ⟨lower L,upper L⟩,
    Torus.eventually_improved,Torus.eventually_2751,
    diverges,exponent_one,vanishing_density⟩

#print axioms Question.same_arm_edges
#print axioms Question.connected
#print axioms Question.same_graph
#print axioms Question.same_four
#print axioms Question.same_colouring
#print axioms Question.same_threshold
#print axioms Question.least_forcing
#print axioms Question.answered

end Question
