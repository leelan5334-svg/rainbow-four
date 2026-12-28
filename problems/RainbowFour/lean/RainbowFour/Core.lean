import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

/-! Exact colourings, the graph metric, and a transfer from subsets of the integers.
All distances here are Mathlib's shortest-walk distances. -/

namespace RainbowFour
open Finset SimpleGraph
variable {V C : Type*} {H : SimpleGraph V}

/-- Distinctness of colours implies distinctness of the four vertices. -/
def Different (a b c d : C) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d

def Rainbow (H : SimpleGraph V) (f : V → C) : Prop :=
  ∃ a b c d, Different (f a) (f b) (f c) (f d) ∧
    H.dist a b = H.dist b c ∧ H.dist b c = H.dist c d

def Forces (H : SimpleGraph V) (r : ℕ) : Prop :=
  ∀ f : V → Fin r, Function.Surjective f → Rainbow H f

/-- Minimum positive number of colours forcing a rainbow four-term progression. -/
noncomputable def aw (H : SimpleGraph V) : ℕ := sInf {r | 0 < r ∧ Forces H r}

theorem aw_le {r : ℕ} (hr : 0 < r) (hf : Forces H r) : aw H ≤ r :=
  Nat.sInf_le (s := {n | 0 < n ∧ Forces H n}) ⟨hr, hf⟩

theorem aw_spec [Fintype V] (H : SimpleGraph V) : 0 < aw H ∧ Forces H (aw H) := by
  apply Nat.sInf_mem (s := {n | 0 < n ∧ Forces H n})
  refine ⟨Fintype.card V + 1, Nat.succ_pos _, fun f hf => ?_⟩
  have h := Fintype.card_le_of_surjective f hf
  rw [Fintype.card_fin] at h
  omega

theorem Rainbow.of_comp {T : Type*} {f : V → C} {g : C → T} (h : Rainbow H (g ∘ f)) :
    Rainbow H f := by
  obtain ⟨a,b,c,d,⟨ab,ac,ad,bc,bd,cd⟩,h₁,h₂⟩ := h
  exact ⟨a,b,c,d,⟨mt (congrArg g) ab,mt (congrArg g) ac,mt (congrArg g) ad,
    mt (congrArg g) bc,mt (congrArg g) bd,mt (congrArg g) cd⟩,h₁,h₂⟩

/-- Merging colours cannot turn an old non-rainbow tuple into a rainbow one. -/
theorem lt_aw [Fintype V] [Fintype C] {f : V → C} (hs : Function.Surjective f)
    (hn : ¬ Rainbow H f) : Fintype.card C < aw H := by
  by_contra! h
  obtain ⟨hpos,hforce⟩ := aw_spec H
  let g : Fin (Fintype.card C) → Fin (aw H) := fun i => ⟨min i.val (aw H - 1), by omega⟩
  have hg : Function.Surjective g := by
    intro j
    refine ⟨⟨j.val, by omega⟩, Fin.ext ?_⟩
    exact min_eq_left (by change j.val ≤ aw H - 1; omega)
  exact hn (Rainbow.of_comp (g := g ∘ Fintype.equivFin C)
    (hforce _ ((hg.comp (Fintype.equivFin C).surjective).comp hs)))

/-- The complement may occupy an end or an internal position. The second
condition also handles the case when all four vertices lie in the set. -/
structure Separated (H : SimpleGraph V) (S : Finset V) : Prop where
  straight : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c →
    H.dist a b ≠ H.dist b c
  bent : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c → ∀ w,
    H.dist a b = H.dist b w → H.dist b w = H.dist w c → False

theorem Separated.lower [Fintype V] {S : Finset V} (sep : Separated H S)
    (outside : ∃ v, v ∉ S) : S.card + 2 ≤ aw H := by
  classical
  let f : V → Option ↥S := fun v => if h : v ∈ S then some ⟨v,h⟩ else none
  have hs : Function.Surjective f := by
    rintro (_ | ⟨v,hv⟩)
    · obtain ⟨v,hv⟩ := outside
      exact ⟨v, by simp [f,hv]⟩
    · exact ⟨v, by simp [f,hv]⟩
  have inside : ∀ {u v}, f u ≠ f v → u ∉ S → v ∈ S := by
    intro u v huv hu
    by_contra hv
    exact huv (by simp [f,hu,hv])
  have hn : ¬ Rainbow H f := by
    rintro ⟨a,b,c,d,⟨ab,ac,ad,bc,bd,cd⟩,h₁,h₂⟩
    have ab' := mt (congrArg f) ab
    have ac' := mt (congrArg f) ac
    have ad' := mt (congrArg f) ad
    have bc' := mt (congrArg f) bc
    have bd' := mt (congrArg f) bd
    have cd' := mt (congrArg f) cd
    by_cases ha : a ∈ S
    · by_cases hb : b ∈ S
      · by_cases hc : c ∈ S
        · exact sep.straight a ha b hb c hc ab' ac' bc' h₁
        · exact sep.bent a ha b hb d (inside cd hc) ab' ad' bd' c h₁ h₂
      · exact sep.bent d (inside bd hb) c (inside bc hb) a ha (Ne.symm cd') (Ne.symm ad')
          (Ne.symm ac') b
          (SimpleGraph.dist_comm.trans (h₂.symm.trans SimpleGraph.dist_comm))
          (SimpleGraph.dist_comm.trans (h₁.symm.trans SimpleGraph.dist_comm))
    · exact sep.straight b (inside ab ha) c (inside ac ha) d (inside ad ha) bc' bd' cd' h₂
  have h := lt_aw hs hn
  rw [Fintype.card_option, Fintype.card_coe] at h
  exact h

/-- Absolute difference on natural numbers, written for linear arithmetic. -/
def gap (x y : ℕ) := x - y + (y - x)

theorem gap_scale (q x y : ℕ) : gap (q*x+1) (q*y+1) = q * gap x y := by
  simp only [gap, Nat.add_sub_add_right, Nat.mul_add, Nat.mul_sub]

/-- No three distinct points from any four-term integer progression,
including one whose missing end lies outside the ambient interval. -/
structure Clean (s : Finset ℕ) : Prop where
  two : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x + y = 2*z → x = z
  three : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x + 2*y = 3*z → x = z

theorem Clean.forbid {s : Finset ℕ} (h : Clean s) {x y z : ℕ}
    (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s) (_hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    gap x y ≠ gap y z ∧ gap y z ≠ 2 * gap x y := by
  have h₁ := h.two x hx z hz y hy
  have h₂ := h.two y hy z hz x hx
  have h₃ := h.three z hz x hx y hy
  unfold gap
  omega

/-- A segment in a graph whose equidistant witnesses have bounded excess. -/
structure Segment (H : SimpleGraph V) (p : ℕ → V) (L D : ℕ) : Prop where
  line : ∀ i ≤ L, ∀ j ≤ L, H.dist (p i) (p j) = gap i j
  mid : ∀ i ≤ L, ∀ j ≤ L, i ≠ j → ∀ w, H.dist (p i) w = H.dist (p j) w →
    ∃ t ≤ D, gap i j + 2*t = 2 * H.dist (p i) w

private theorem remove_offset {q a b t : ℕ} (hq : 2*t < q)
    (he : q*b + 2*t = 2*(q*a)) : b = 2*a := by
  have h₁ : q*b ≤ q*(2*a) := by rw [mul_left_comm]; omega
  have h₂ : q*(2*a) < q*(b+1) := by rw [mul_left_comm q, Nat.mul_add, mul_one]; omega
  have := Nat.le_of_mul_le_mul_left h₁ (by omega)
  have := Nat.lt_of_mul_lt_mul_left h₂
  omega

/-- Transfer with spacing 2D+1. All selected coordinates are positive. -/
theorem Segment.transfer [Fintype V] {p : ℕ → V} {L D : ℕ} (seg : Segment H p L D)
    {s : Finset ℕ} (h : Clean s) (fits : ∀ x ∈ s, (2*D+1)*x+1 ≤ L) :
    s.card + 2 ≤ aw H := by
  classical
  let q := 2*D+1
  let pos := fun x : ℕ => q*x+1
  let f := p ∘ pos
  have hq : 0 < q := Nat.succ_pos _
  have eqd : ∀ x ∈ s, ∀ y ∈ s, H.dist (f x) (f y) = q * gap x y := by
    intro x hx y hy
    exact (seg.line _ (fits x hx) _ (fits y hy)).trans (gap_scale q x y)
  have hi : Set.InjOn f ↑s := by
    intro x hx y hy he
    have he' := eqd x hx y hy
    rw [he,SimpleGraph.dist_self] at he'
    have := (mul_eq_zero.mp he'.symm).resolve_left hq.ne'
    unfold gap at this
    omega
  have ho : p 0 ∉ s.image f := by
    rintro he
    obtain ⟨x,hx,he⟩ := mem_image.mp he
    have he' : H.dist (f x) (p 0) = gap (pos x) 0 := seg.line _ (fits x hx) 0 (Nat.zero_le _)
    rw [he,SimpleGraph.dist_self] at he'
    simp [pos,gap] at he'
  have sep : Separated H (s.image f) := by
    constructor
    · intro a ha b hb c hc ab ac bc he
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hc
      rw [eqd x hx y hy,eqd y hy z hz] at he
      exact (h.forbid hx hy hz (mt (congrArg f) ab) (mt (congrArg f) ac)
        (mt (congrArg f) bc)).1 (Nat.eq_of_mul_eq_mul_left hq he)
    · intro a ha b hb c hc ab ac bc w e₁ e₂
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hc
      rw [SimpleGraph.dist_comm (u := w)] at e₂
      obtain ⟨t,ht,he⟩ := seg.mid _ (fits y hy) _ (fits z hz) (mt (congrArg p) bc) w e₂
      change gap (q*y+1) (q*z+1) + 2*t = 2 * H.dist (f y) w at he
      rw [gap_scale, ← e₁, eqd x hx y hy] at he
      exact (h.forbid hx hy hz (mt (congrArg f) ab) (mt (congrArg f) ac)
        (mt (congrArg f) bc)).2 (remove_offset (by unfold q; omega) he)
  rw [← card_image_of_injOn hi]
  exact sep.lower ⟨_,ho⟩

end RainbowFour
