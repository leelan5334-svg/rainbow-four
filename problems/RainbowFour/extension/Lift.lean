import RainbowFour.Star

/-! Geometry of three marked vertices. All distances refer to SimpleGraph.dist. -/
namespace RainbowFour.Lift
open SimpleGraph Finset
abbrev V (L : ℕ) := Vertex (Fin 4) L × Fin 2
abbrev P (L : ℕ) (a : Fin 4) (i : ℕ) (b : Fin 2) : V L := (ray L a i,b)
def ht {L : ℕ} (v : V L) := depth v.1
variable {L M : ℕ}

theorem describe (x : V L) : ∃ a i b, i ≤ L ∧ x = P L a i b := by
  rcases x with ⟨x,b⟩
  obtain ⟨a,i,hi,rfl⟩ := vertex_cases x
  exact ⟨a,i,b,hi,rfl⟩

theorem height (a : Fin 4) {i : ℕ} (hi : i ≤ L) (b : Fin 2) : ht (P L a i b) = i := by
  cases i with
  | zero => rfl
  | succ j => simp [ht,depth,ray,show j < L from hi]

theorem dist (a c : Fin 4) {i j : ℕ} (hi : i ≤ L) (hj : j ≤ L) (b e : Fin 2) :
    (X L).dist (P L a i b) (P L c j e) =
      (if a = c then gap i j else i+j) + gap b.val e.val := by
  simp only [X,P,product_dist (spider_connected _ _) edge_connected,spider_dist,
    delta_ray a c hi hj,edge_dist]

theorem pos {x y : V L} (h : x ≠ y) : 0 < (X L).dist x y :=
  Nat.pos_of_ne_zero fun e => h (((spider_connected (Fin 4) L).boxProd
    edge_connected).dist_eq_zero_iff.mp e)

theorem spare (a b c : Fin 4) : ∃ d : Fin 4, d ≠ a ∧ d ≠ b ∧ d ≠ c := by
  revert a b c
  decide

theorem flip (b : Fin 2) : gap b.val (1-b : Fin 2).val = 1 := by
  fin_cases b <;> decide

theorem off {a c : Fin 4} {i j : ℕ} {b e : Fin 2} (ha : a ≠ c)
    (hi : i ≤ L) (hj : j ≤ L) (hp : 0 < i) : P L a i b ≠ P L c j e := by
  intro h
  have hr := dist a c hi hj b e
  rw [h,SimpleGraph.dist_self,ite_eq_right ha] at hr
  omega

/-- A three-term progression can be continued at an end of smaller depth.
If there is a tie either end can be used. -/
theorem continuation (hL : 1 ≤ L) {x y z : V L} (hxy : x ≠ y)
    (h : (X L).dist x y = (X L).dist y z) (hs : ht x ≤ ht z) :
    ∃ w, w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ (X L).dist x w = (X L).dist x y := by
  obtain ⟨a,i,b,hi,rfl⟩ := describe x
  obtain ⟨c,j,e,hj,rfl⟩ := describe y
  obtain ⟨g,r,l,hr,rfl⟩ := describe z
  rw [height a hi,height g hr] at hs
  let x := P L a i b
  let y := P L c j e
  let z := P L g r l
  let d := (X L).dist x y
  have hd : 0 < d := pos hxy
  have he : d = (X L).dist y z := h
  have hu : d ≤ i+L+1 := by
    unfold d x y
    rw [dist a c hi hj]
    unfold gap
    split <;> omega
  by_cases hl : d ≤ i
  · let p := P L a (i-d) b
    let q := P L a (i-d+1) (1-b)
    have hp : i-d ≤ L := by omega
    have hq : i-d+1 ≤ L := by omega
    have ep : (X L).dist x p = d := by
      rw [dist a a hi hp,ite_eq_left rfl]
      unfold gap
      omega
    have eq : (X L).dist x q = d := by
      rw [dist a a hi hq,ite_eq_left rfl,flip]
      unfold gap
      omega
    have py : ht p = i-d := height a hp b
    have qy : ht q = i-d+1 := height a hq (1-b)
    have zz : ht z = r := height g hr l
    by_cases hy : p = y
    · refine ⟨q,?_,?_,?_,eq⟩
      · intro hqx
        rw [hqx,SimpleGraph.dist_self] at eq
        omega
      · intro hqy
        have := congrArg ht (hqy.trans hy.symm)
        omega
      · intro hqz
        have dih : (X L).dist p q = 2 := by
          rw [dist a a hp hq,ite_eq_left rfl,flip]
          unfold gap
          omega
        rw [hy,hqz] at dih
        have : ht q = ht z := congrArg ht hqz
        have hd2 : d = 2 := he.trans dih
        omega
    · refine ⟨p,?_,hy,?_,ep⟩
      · intro hpx
        rw [hpx,SimpleGraph.dist_self] at ep
        omega
      · intro hpz
        have : ht p = ht z := congrArg ht hpz
        omega
  · obtain ⟨m,ma,mc,mg⟩ := spare a c g
    obtain ⟨k,f,hk,hk',ed⟩ : ∃ (k : ℕ) (f : Fin 2),
        0 < k ∧ k ≤ L ∧ i+k+gap b.val f.val = d := by
      by_cases hb : d ≤ i+L
      · exact ⟨d-i,b,by omega,by omega,by unfold gap; omega⟩
      · exact ⟨L,1-b,hL,le_rfl,by rw [flip]; omega⟩
    exact ⟨P L m k f,off ma hk' hi hk,off mc hk' hj hk,off mg hk' hr hk,
      by rw [dist a m hi hk',ite_eq_right (Ne.symm ma)]; exact ed⟩

/-- Each marked vertex is alone in its colour class. -/
def paint (S : Finset (V L)) (v : V L) : Option (V L) :=
  if v ∈ S then some v else none

theorem unique {S : Finset (V L)} {v w : V L} (hv : v ∈ S) (hne : v ≠ w) :
    paint S v ≠ paint S w := by
  by_cases hw : w ∈ S <;> simp [paint,hv,hw,hne]

private theorem one_end (hL : 1 ≤ L) {S : Finset (V L)} (h : ¬ Rainbow (X L) (paint S))
    {x y z : V L} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (he : (X L).dist x y = (X L).dist y z) (hs : ht x ≤ ht z) : False := by
  obtain ⟨w,wx,wy,wz,e⟩ := continuation hL hxy he hs
  exact h ⟨z,y,x,w,⟨unique hz hyz.symm,unique hz hxz.symm,unique hz wz.symm,
    unique hy hxy.symm,unique hy wy.symm,unique hx wx.symm⟩,
    SimpleGraph.dist_comm.trans (he.symm.trans SimpleGraph.dist_comm),
    SimpleGraph.dist_comm.trans e.symm⟩

theorem separate (hL : 1 ≤ L) {S : Finset (V L)} (h : ¬ Rainbow (X L) (paint S)) :
    Separated (X L) S := by
  have straight : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → x ≠ z → y ≠ z →
      (X L).dist x y ≠ (X L).dist y z := by
    intro x hx y hy z hz ab ac bc he
    rcases le_total (ht x) (ht z) with hs|hs
    · exact one_end hL h hx hy hz ab ac bc he hs
    · exact one_end hL h hz hy hx bc.symm ac.symm ab.symm
        (SimpleGraph.dist_comm.trans (he.symm.trans SimpleGraph.dist_comm)) hs
  refine ⟨straight,?_⟩
  intro x hx y hy z hz ab ac bc w h₁ h₂
  have ax : x ≠ w := by
    intro e
    subst w
    exact straight y hy x hx z hz ab.symm bc ac h₂
  have bx : y ≠ w := by
    intro e
    subst w
    exact (pos ab).ne' (h₁.trans SimpleGraph.dist_self)
  have cx : z ≠ w := by
    intro e
    subst w
    exact (pos bc).ne' (h₂.trans SimpleGraph.dist_self)
  exact h ⟨x,y,w,z,⟨unique hx ab,unique hx ax,unique hx ac,unique hy bx,
    unique hy bc,(unique hz cx).symm⟩,h₁,h₂⟩

#print axioms RainbowFour.Lift.continuation
#print axioms RainbowFour.Lift.separate

end RainbowFour.Lift
