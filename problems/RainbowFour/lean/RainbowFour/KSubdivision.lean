import RainbowFour.KPaths

/-! A subdivision theorem stated directly in terms of replacement paths.
It also allows overlapping paths as long as all internal-neighbour hypotheses
hold. Neither equal edge lengths nor acyclicity is required. -/
namespace RainbowFour.General
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V U ι : Type*} {H : SimpleGraph V} {G : SimpleGraph U}
  {k m n r L D : ℕ} {p : ℕ → V}

theorem Bk_partition (hk : 2 ≤ k) (hm : 0 < m) (hn : n ≤ r*m) :
    Bk k n ≤ r * Bk k m := by
  obtain ⟨s,hs,hb,he⟩ := Bk_spec hk n
  let R := fun i => s.filter fun x => x/m=i
  let f : ℕ → ℕ := fun x => x%m
  have part : s.card = ∑ i ∈ range r, (R i).card := by
    apply card_eq_sum_card_fiberwise (f := fun x => x/m)
    exact fun x hx => mem_range.mpr ((Nat.div_lt_iff_lt_mul hm).mpr ((hb _ hx).trans_le hn))
  have bound (i : ℕ) (_ : i ∈ range r) : (R i).card ≤ Bk k m := by
    have eq (x : ℕ) (hx : x ∈ R i) : f x + m*i = x := by
      rw [← (mem_filter.mp hx).2]
      exact Nat.mod_add_div x m
    have inj : Set.InjOn f ↑(R i) := by
      intro x hx y hy e
      exact (eq _ hx).symm.trans ((congrArg (· + m*i) e).trans (eq _ hy))
    rw [← card_image_of_injOn inj]
    apply le_Bk
    · rintro ⟨a,d,hd,j,hj,hit⟩
      apply hs
      refine ⟨a+(m:ℤ)*i,d,hd,j,hj,?_⟩
      intro l hl hl'
      obtain ⟨u,hu,eu⟩ := hit l hl hl'
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
      refine ⟨x,(mem_filter.mp hx).1,?_⟩
      calc
        (x:ℤ) = f x + (m:ℤ)*i := by exact_mod_cast (eq x hx).symm
        _ = _ := by rw [eu]; unfold term; ring
    · intro x hx
      obtain ⟨u,_,rfl⟩ := mem_image.mp hx
      exact Nat.mod_lt _ hm
  have h := sum_le_sum bound
  rwa [← part,he,sum_const,card_range,smul_eq_mul] at h

/-- One sufficiently long path without exits already gives the lower bound,
irrespective of how many vertices occur in the rest of the graph. -/
theorem Corridor.product_lower [Fintype V] [Fintype U] (c : Corridor H p L)
    (hk : 4 ≤ k) (hl : 0 < L) (hc : H.Connected) (hg : G.Connected)
    (b : U) (bound : ∀ y, G.dist b y ≤ D) :
    Bk k L + 6*(2*D+1) ≤ 3*(2*D+1) * awK k (H □ G) := by
  have h := ((c.middle hc hl).product hc hg b bound).lower hk
  have hpart := Bk_partition (k := k) (m := (L+2)/3) (n := L) (r := 3)
    (by omega) (by omega) (by omega)
  rw [Nat.mul_assoc 3]
  omega

theorem path_cover_upper [Fintype ι] [Fintype U] (hk : 4 ≤ k)
    (hc : H.Connected) (hg : G.Connected)
    (Z : Finset V) (P : ι → ℕ → V) (l : ι → ℕ)
    (paths : ∀ i, Corridor H (P i) (l i))
    (len : ∀ i, l i ≤ L)
    (cover : ∀ x, x ∈ Z ∨ ∃ i j, 0 < j ∧ j < l i ∧ P i j = x) :
    awK k (H □ G) ≤ Fintype.card U * (Z.card + 384 * Fintype.card ι * Bk k L) + 1 := by
  let R := fun t : (ι × Bool) × U => fun j : ℕ =>
    (P t.1.1 (if t.1.2 then l t.1.1-(j+1) else j+1),t.2)
  let sz := fun t : (ι × Bool) × U => l t.1.1 / 2
  have iso (t : (ι × Bool) × U) : OnLine (H □ G) (R t) (sz t) := by
    rcases t with ⟨⟨i,bit⟩,b⟩
    intro a ha y hy
    simp only [sz] at ha hy
    simp only [R,product_dist hc hg,SimpleGraph.dist_self,add_zero]
    cases bit
    · exact (paths i).left hc a ha y hy
    exact (paths i).right hc a ha y hy
  have sub : ∀ x : V × U, x ∈ Z ×ˢ univ ∨ ∃ t j, j < sz t ∧ R t j = x := by
    rintro ⟨x,b⟩
    rcases cover x with hx|⟨i,j,hj,hj',rfl⟩
    · exact Or.inl (mem_product.mpr ⟨hx,mem_univ _⟩)
    right
    by_cases h : j ≤ l i / 2
    · refine ⟨((i,false),b),j-1,show j-1 < l i / 2 by omega,?_⟩
      simp [R,show j-1+1=j by omega]
    refine ⟨((i,true),b),l i-j-1,show l i-j-1 < l i / 2 by omega,?_⟩
    simp [R,show l i-(l i-j-1+1)=j by omega]
  have ub := cover_upper hk L (Z ×ˢ univ) R sz
    (fun t => (Nat.div_le_self _ 2).trans (len t.1.1)) iso sub
  simp only [card_product,card_univ,Fintype.card_prod,Fintype.card_bool] at ub
  exact ub.trans_eq (by ring)

/-- In a subdivision, Z is the set of original vertices, ι indexes the
replaced edges, and P gives the consecutive vertices on each such path. -/
theorem subdivision [Fintype V] [Fintype ι] [Fintype U]
    (hk : 4 ≤ k) (hl : 0 < L) (hc : H.Connected) (hg : G.Connected)
    (b : U) (bound : ∀ y, G.dist b y ≤ D)
    (Z : Finset V) (P : ι → ℕ → V) (l : ι → ℕ)
    (paths : ∀ i, Corridor H (P i) (l i))
    (len : ∀ i, l i ≤ L) (longest : ∃ i, l i = L)
    (cover : ∀ x, x ∈ Z ∨ ∃ i j, 0 < j ∧ j < l i ∧ P i j = x) :
    Bk k L + 6*(2*D+1) ≤ 3*(2*D+1) * awK k (H □ G) ∧
    awK k (H □ G) ≤ Fintype.card U * (Z.card + 384 * Fintype.card ι * Bk k L) + 1 := by
  obtain ⟨i,hi⟩ := longest
  have c : Corridor H (P i) L := hi ▸ paths i
  exact ⟨c.product_lower hk hl hc hg b bound,path_cover_upper hk hc hg Z P l paths len cover⟩

end
end RainbowFour.General
