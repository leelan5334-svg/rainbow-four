import RainbowFour.KExtract
import RainbowFour.KAmplify
import RainbowFour.Comparison

/-! A uniform comparison on integer intervals, for every k ≥ 4. -/
namespace RainbowFour.General
open Finset Restriction
open scoped Classical
noncomputable section

variable {C : Type*} {f : ℕ → C} {k n : ℕ} {a d : ℤ}

theorem term_injective (a : ℤ) (hd : d ≠ 0) : Function.Injective (term a d) := by
  intro i j e
  unfold term at e
  have h := mul_right_cancel₀ hd (add_left_cancel e)
  exact_mod_cast h

/-- Equivalence with a list of k terms in the interval having pairwise
different colours. The signed step can be positive or negative. -/
theorem avoiding_iff :
    Avoid k n f ↔ ¬∃ (a d : ℤ) (v : ℕ → ℕ), d ≠ 0 ∧
      (∀ i < k, v i < n ∧ (v i : ℤ) = term a d i) ∧
      Set.InjOn (f ∘ v) ↑(range k) := by
  constructor
  · rintro h ⟨a,d,v,hd,hv,hi⟩
    let s := (range k).image v
    have sub : s ⊆ range n := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact mem_range.mpr (hv i (mem_range.mp hi)).1
    have inj : Set.InjOn f ↑s := by
      intro x hx y hy e
      obtain ⟨i,hi',rfl⟩ := mem_image.mp hx
      obtain ⟨j,hj',rfl⟩ := mem_image.mp hy
      exact congrArg v (hi hi' hj' e)
    exact h _ sub inj ⟨a,d,hd,fun i hi => ⟨v i,mem_image_of_mem v
      (mem_range.mpr hi),(hv _ hi).2⟩⟩
  · rintro h s sub inj ⟨a,d,hd,ha⟩
    unfold Contains at ha
    choose! v hv ev using ha
    apply h
    refine ⟨a,d,v,hd,fun i hi => ⟨mem_range.mp (sub (hv _ hi)),ev i hi⟩,?_⟩
    intro i hi j hj e
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    have eq := inj (hv _ hi') (hv _ hj') e
    apply term_injective a hd
    rw [← ev _ hi',← ev _ hj',eq]

/-- Every rainbow-free colouring, with arbitrary colour type. -/
theorem uniform_bound [DecidableEq C] (hk : 4 ≤ k) (h : Avoid k n f) :
    ((range n).image f).card ≤ 192 * Bk k n := by
  apply interval_of_levels
  apply level_bound_of_cap (b := Bk k)
  · intro p m hp hpn hpm hm g ha T hits
    exact cap hk h hpn ha hpm hm hits
  · intro m i hmn
    exact (amplify hk m i).trans (Bk_mono (by omega) hmn)

/-- The maximum number of colours. Natural-number labels suffice, since
only a finite interval is used. The explicit range makes zero unambiguous. -/
def Wk (k n : ℕ) : ℕ :=
  ((range (n+1)).filter fun r => ∃ f : ℕ → ℕ,
    Avoid k n f ∧ ((range n).image f).card = r).sup id

theorem private_colours {s : Finset ℕ} (hk : 0 < k) (h : ¬Punctured k s) (n : ℕ) :
    Avoid k n (fun x => if x ∈ s then x+1 else 0) := by
  rintro T _ inj ⟨a,d,hd,ha⟩
  unfold Contains at ha
  choose! v hv ev using ha
  apply h
  refine ⟨a,d,hd,?_⟩
  by_cases all : ∀ i < k, v i ∈ s
  · exact ⟨0,hk,fun i hi _ => ⟨v i,all i hi,ev i hi⟩⟩
  push Not at all
  obtain ⟨j,hj,miss⟩ := all
  refine ⟨j,hj,?_⟩
  intro i hi hn
  refine ⟨v i,?_,ev i hi⟩
  by_contra hne
  have e : v i = v j := inj (hv _ hi) (hv _ hj) (by simp [hne,miss])
  apply hn
  apply term_injective a hd
  rw [← ev _ hi,← ev _ hj,e]

theorem Bk_le_Wk (hk : 2 ≤ k) (n : ℕ) : Bk k n ≤ Wk k n := by
  obtain ⟨s,hs,hb,he⟩ := Bk_spec hk n
  let f := fun x => if x ∈ s then x+1 else 0
  have inj : Set.InjOn f ↑s := by
    intro x hx y hy e
    simp [f,show x ∈ s from hx,show y ∈ s from hy] at e
    exact e
  have sub : s ⊆ range n := fun x hx => mem_range.mpr (hb _ hx)
  have le : s.card ≤ ((range n).image f).card := by
    rw [← card_image_of_injOn inj]
    exact card_le_card (image_mono f sub)
  rw [← he]
  apply le.trans
  have size : ((range n).image f).card ≤ n := card_image_le.trans (card_range n).le
  exact le_sup (f := id) (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le size),
    f,private_colours (by omega) hs n,rfl⟩)

theorem comparison_all (hk : 4 ≤ k) (n : ℕ) :
    Bk k n ≤ Wk k n ∧ Wk k n ≤ 192 * Bk k n := by
  refine ⟨Bk_le_Wk (by omega) n,?_⟩
  unfold Wk
  apply Finset.sup_le
  intro r hr
  obtain ⟨f,hf,rfl⟩ := (mem_filter.mp hr).2
  exact uniform_bound hk hf

end
end RainbowFour.General
