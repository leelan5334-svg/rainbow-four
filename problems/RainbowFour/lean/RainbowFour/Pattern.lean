import RainbowFour.Punctured

/-! General length. A missing term is allowed to be anywhere in the integers.
Only relations involving one step or two consecutive steps need to be lifted. -/

namespace RainbowFour.General
open Finset
open scoped Classical
noncomputable section

def term (a d : ℤ) (i : ℕ) : ℤ := a + (i : ℤ)*d

def Contains (s : Finset ℕ) (z : ℤ) : Prop := ∃ x ∈ s, (x:ℤ) = z

def Full (k : ℕ) (s : Finset ℕ) : Prop :=
  ∃ a d : ℤ, d ≠ 0 ∧ ∀ i < k, Contains s (term a d i)

/-- No restriction at all on the missing term, even its sign. -/
def Punctured (k : ℕ) (s : Finset ℕ) : Prop :=
  ∃ a d : ℤ, d ≠ 0 ∧ ∃ j < k, ∀ i < k, i ≠ j → Contains s (term a d i)

def Bk (k n : ℕ) : ℕ := ((range n).powerset.filter fun s => ¬Punctured k s).sup card

/-- A set of points of distinct colours cannot contain a full progression. -/
def Avoid {C : Type*} (k n : ℕ) (f : ℕ → C) : Prop :=
  ∀ s : Finset ℕ, s ⊆ range n → Set.InjOn f ↑s → ¬Full k s

variable {k n m j : ℕ} {s t : Finset ℕ} {a d : ℤ}

theorem le_Bk (h : ¬Punctured k s) (hs : ∀ x ∈ s, x < n) : s.card ≤ Bk k n :=
  le_sup (f := card) (mem_filter.mpr ⟨mem_powerset.mpr
    (fun x hx => mem_range.mpr (hs x hx)),h⟩)

theorem Bk_spec (hk : 2 ≤ k) (n : ℕ) :
    ∃ s : Finset ℕ, ¬Punctured k s ∧ (∀ x ∈ s, x < n) ∧ s.card = Bk k n := by
  have hn : ((range n).powerset.filter fun s => ¬Punctured k s).Nonempty := by
    refine ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),?_⟩⟩
    rintro ⟨a,d,hd,j,hj,h⟩
    obtain ⟨x,hx,_⟩ := h (if j = 0 then 1 else 0) (by split <;> omega) (by split <;> omega)
    exact notMem_empty x hx
  obtain ⟨s,hs,he⟩ := exists_mem_eq_sup _ hn card
  exact ⟨s,(mem_filter.mp hs).2,fun x hx => mem_range.mp
    (mem_powerset.mp (mem_filter.mp hs).1 hx),he.symm⟩

theorem Bk_mono (hk : 2 ≤ k) (h : m ≤ n) : Bk k m ≤ Bk k n := by
  obtain ⟨s,hs,hb,he⟩ := Bk_spec hk m
  exact he.symm.le.trans (le_Bk hs fun x hx => (hb x hx).trans_le h)

/-- For k ≥ 2 we can omit the last term instead of the first by shifting. -/
theorem normalized (hk : 2 ≤ k) (h : Punctured k s) :
    ∃ a d : ℤ, d ≠ 0 ∧ ∃ j < k, 0 < j ∧
      ∀ i < k, i ≠ j → Contains s (term a d i) := by
  obtain ⟨a,d,hd,j,hj,h⟩ := h
  by_cases hz : j = 0
  · subst j
    refine ⟨a+d,d,hd,k-1,by omega,by omega,?_⟩
    intro i hi hne
    have he : term (a+d) d i = term a d (i+1) := by simp [term]; ring
    rw [he]
    exact h (i+1) (by omega) (by omega)
  exact ⟨a,d,hd,j,hj,by omega,h⟩

def base (j : ℕ) : ℕ := if j = 1 then 2 else 0

theorem base_bounds (hk : 4 ≤ k) (hj : 0 < j) :
    base j + 1 < k ∧ base j ≠ j ∧ base j + 1 ≠ j := by
  unfold base
  split <;> omega

/-- Identities with an adjacent reference pair determine the full signed step. -/
def Tracks (k j : ℕ) (v : ℕ → ℕ) : Prop :=
  ∀ i h : ℕ, (h = 1 ∨ h = 2) → i+h < k → i ≠ j → i+h ≠ j →
    v (i+h) + h*v (base j) = v i + h*v (base j+1)

theorem tracks_of_terms (hk : 4 ≤ k) (hj : 0 < j) {v : ℕ → ℕ}
    (ht : ∀ i < k, i ≠ j → (v i : ℤ) = term a d i) : Tracks k j v := by
  obtain ⟨hb,hne,hne'⟩ := base_bounds hk hj
  intro i h _ hx hi hi'
  have eq : (v (i+h):ℤ) + h*v (base j) = v i + (h:ℤ)*v (base j+1) := by
    rw [ht _ hx hi',ht _ (by omega) hne,ht _ (by omega) hi,ht _ hb hne']
    simp only [term,Nat.cast_add,Nat.cast_one]
    ring
  exact_mod_cast eq

theorem Tracks.terms {v : ℕ → ℕ} (tr : Tracks k j v) (hj : 0 < j) :
    ∀ i < k, i ≠ j →
    (v i : ℤ) = term (v 0) ((v (base j+1):ℤ) - v (base j)) i := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi hn
    by_cases hz : i = 0
    · subst i; simp [term]
    obtain ⟨l,h,hh,hl,he⟩ :
        ∃ l h : ℕ, (h=1 ∨ h=2) ∧ l ≠ j ∧ l+h=i := by
      by_cases h : i-1=j
      · exact ⟨i-2,2,Or.inr rfl,by omega,by omega⟩
      exact ⟨i-1,1,Or.inl rfl,h,by omega⟩
    have hrec := ih l (by omega) (by omega) hl
    have ht := tr l h hh (by omega) hl (by omega)
    have ht' : (v (l+h):ℤ) + h*v (base j) = v l + (h:ℤ)*v (base j+1) := by
      exact_mod_cast ht
    rw [← he]
    simp only [term,Nat.cast_add] at hrec ⊢
    linear_combination ht' + hrec

theorem punctured_of_tracks {v : ℕ → ℕ} (hj : 0 < j) (he : j < k)
    (tr : Tracks k j v) (mem : ∀ i < k, i ≠ j → v i ∈ s)
    (hne : v (base j+1) ≠ v (base j)) : Punctured k s := by
  refine ⟨v 0,(v (base j+1):ℤ)-v (base j),by omega,j,he,?_⟩
  exact fun i hi hn => ⟨v i,mem i hi hn,tr.terms hj i hi hn⟩

end
end RainbowFour.General
