import Lift

/-! Pairs of marked vertices cannot have the same adjusted depth. -/
namespace RainbowFour.Lift
open SimpleGraph Finset
variable {L : ℕ} {S : Finset (V L)} {a c : Fin 4} {i j : ℕ} {b e : Fin 2}

def Meet (x y : V L) (d : ℕ) : Prop :=
  ∃ w, (X L).dist x w = d ∧ (X L).dist y w = d

theorem Meet.symm {x y : V L} {d : ℕ} (h : Meet x y d) : Meet y x d := by
  obtain ⟨w,hx,hy⟩ := h
  exact ⟨w,hy,hx⟩

theorem block {x y z : V L} (h : Separated (X L) S)
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (mid : Meet y z ((X L).dist x y)) : False := by
  obtain ⟨w,hw,hw'⟩ := mid
  exact h.bent x hx y hy z hz xy xz yz w hw.symm
    (hw.trans (hw'.symm.trans SimpleGraph.dist_comm))

private theorem spare_point (S : Finset (V L)) (hs : 4 ≤ S.card) (u v w : V L) :
    ∃ x ∈ S, x ≠ u ∧ x ≠ v ∧ x ≠ w := by
  by_contra! bad
  have sub : S ⊆ {u,v,w} := by
    intro x hx
    simp only [mem_insert,mem_singleton]
    by_cases hu : x = u
    · exact Or.inl hu
    by_cases hv : x = v
    · exact Or.inr (Or.inl hv)
    exact Or.inr (Or.inr (bad x hx hu hv))
  have aux : ({u,v,w} : Finset (V L)).card ≤ 3 :=
    (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
      (Nat.succ_le_succ (card_singleton _).le)))
  have := (card_le_card sub).trans aux
  omega

private theorem level_meet (hi : i ≤ L) (a c : Fin 4) (b : Fin 2)
    {d : ℕ} (hl : i ≤ d) (hu : d ≤ i + L + 1) :
    Meet (P L a i b) (P L c i b) d := by
  obtain ⟨f,fa,fc,_⟩ := spare a c c
  by_cases hd : d ≤ i+L
  · have hk : d-i ≤ L := by omega
    refine ⟨P L f (d-i) b,?_,?_⟩
    · rw [dist a f hi hk,ite_eq_right fa.symm]; unfold gap; omega
    · rw [dist c f hi hk,ite_eq_right fc.symm]; unfold gap; omega
  · refine ⟨P L f L (1-b),?_,?_⟩
    · rw [dist a f hi le_rfl,ite_eq_right fa.symm,flip]; omega
    · rw [dist c f hi le_rfl,ite_eq_right fc.symm,flip]; omega

theorem same_radius (h : Separated (X L) S) (hs : 4 ≤ S.card)
    (hi : i ≤ L) (hy : P L a i b ∈ S) (hz : P L c i b ∈ S)
    (hne : P L a i b ≠ P L c i b) : False := by
  obtain ⟨x,hx,xy,xz,_⟩ := spare_point S hs (P L a i b) (P L c i b) (P L c i b)
  obtain ⟨f,k,l,hk,rfl⟩ := describe x
  by_cases hf : f = a
  · have hn : f ≠ c := by intro e; subst f; subst c; contradiction
    apply block h hx hz hy xz xy hne.symm
    apply level_meet hi <;> rw [dist f c hk hi,ite_eq_right hn] <;> unfold gap <;> omega
  · apply block h hx hy hz xy xz hne
    apply level_meet hi <;> rw [dist f a hk hi,ite_eq_right hf] <;> unfold gap <;> omega

private theorem adjacent_meet (hi : i+1 ≤ L) (a c : Fin 4) (hne : b ≠ e) {d : ℕ}
    (hl : i+1 ≤ d) (hu : d ≤ i+1+L) :
    Meet (P L a (i+1) b) (P L c i e) d := by
  obtain ⟨f,fa,fc,_⟩ := spare a c c
  have hk : d-(i+1) ≤ L := by omega
  refine ⟨P L f (d-(i+1)) b,?_,?_⟩
  · rw [dist a f hi hk,ite_eq_right fa.symm]; unfold gap; omega
  · rw [dist c f (by omega) hk,ite_eq_right fc.symm]; unfold gap; omega

private theorem inward_meet (hi : i+1 ≤ L) (a : Fin 4) (hne : b ≠ e) {d : ℕ}
    (hp : 0 < d) (hu : d ≤ i+1) :
    Meet (P L a (i+1) b) (P L a i e) d := by
  have hk : i+1-d ≤ L := by omega
  refine ⟨P L a (i+1-d) b,?_,?_⟩
  · rw [dist a a hi hk,ite_eq_left rfl]; unfold gap; omega
  · rw [dist a a (by omega) hk,ite_eq_left rfl]; unfold gap; omega

/-- A diagonal pair has at most one possible companion in a separated set:
the outer end of the shallower point's arm, on the shallower point's layer. -/
theorem diagonal (h : Separated (X L) S) (hs : 4 ≤ S.card) (hi : i+1 ≤ L)
    (hne : b ≠ e) (hy : P L a (i+1) b ∈ S) (hz : P L c i e ∈ S) : False := by
  obtain ⟨x,hx,xy,xz,xt⟩ := spare_point S hs (P L a (i+1) b) (P L c i e) (P L c L e)
  have yz : P L a (i+1) b ≠ P L c i e := fun eq => hne (congrArg Prod.snd eq)
  have hp := pos xy
  have noY (lo : i+1 ≤ (X L).dist x (P L a (i+1) b))
      (up : (X L).dist x (P L a (i+1) b) ≤ i+1+L) : False :=
    block h hx hy hz xy xz yz (adjacent_meet hi a c hne lo up)
  have noZ (lo : i+1 ≤ (X L).dist x (P L c i e))
      (up : (X L).dist x (P L c i e) ≤ i+1+L) : False :=
    block h hx hz hy xz xy yz.symm (adjacent_meet hi a c hne lo up).symm
  obtain ⟨f,k,l,hk,rfl⟩ := describe x
  by_cases fc : f = c
  · by_cases hac : a = c
    · subst c
      subst f
      by_cases low : (X L).dist (P L a k l) (P L a (i+1) b) ≤ i+1
      · exact block h hx hy hz xy xz yz (inward_meet hi a hne hp low)
      apply noY (by omega)
      rw [dist a a hk hi,ite_eq_left rfl]
      unfold gap
      omega
    have fa : f ≠ a := fun e => hac (e.symm.trans fc)
    have nt : ¬ (k = L ∧ l = e) := by
      rintro ⟨rfl,rfl⟩
      exact xt (by rw [fc])
    apply noY <;> rw [dist f a hk hi,ite_eq_right fa] <;> unfold gap <;> omega
  · by_cases small : k + gap l.val e.val = 0
    · apply noY <;> rw [dist f a hk hi] <;> split <;> unfold gap at * <;> omega
    · apply noZ <;> rw [dist f c hk (by omega),ite_eq_right fc] <;> unfold gap at * <;> omega

theorem radii (h : Separated (X L) S) (hs : 4 ≤ S.card)
    (hi : i ≤ L) (hj : j ≤ L) (hy : P L a i b ∈ S) (hz : P L c j e ∈ S)
    (hne : P L a i b ≠ P L c j e) :
    gap i j ≠ gap b.val e.val := by
  intro bad
  unfold gap at bad
  by_cases eq : b = e
  · have : i = j := by omega
    subst j; subst e
    exact same_radius h hs hi hy hz hne
  rcases le_total i j with hij|hij
  · have hji : j = i+1 := by omega
    subst j
    exact diagonal h hs hj (Ne.symm eq) hz hy
  · have hij' : i = j+1 := by omega
    subst i
    exact diagonal h hs hi eq hy hz

#print axioms RainbowFour.Lift.same_radius
#print axioms RainbowFour.Lift.diagonal
#print axioms RainbowFour.Lift.radii
end RainbowFour.Lift
