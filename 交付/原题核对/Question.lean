import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import Mathlib.Combinatorics.Additive.Corner.Roth
import Mathlib.Tactic

/-!
The original problem stated without importing any solution file.
A positive depth is represented by its predecessor in Fin L.
An arbitrary natural number may be used as the name of a colour.
-/
namespace Question
open SimpleGraph Finset Filter Real

abbrev Site (L : ℕ) := Option (Fin 4 × Fin L)
abbrev Point (L : ℕ) := Site L × Fin 2

variable {L : ℕ}

/-- A single outward move along an arm, with the first edge starting at the hub. -/
def nextOnArm : Site L → Site L → Prop
  | none, some (_,j) => j.val = 0
  | some (a,i), some (b,j) => a = b ∧ i.val + 1 = j.val
  | _, _ => False

def diagram (L : ℕ) : SimpleGraph (Point L) where
  Adj x y := (x.2 = y.2 ∧ (nextOnArm x.1 y.1 ∨ nextOnArm y.1 x.1)) ∨
             (x.1 = y.1 ∧ x.2 ≠ y.2)
  symm.symm := by
    rintro x y (⟨h,k⟩|⟨h,k⟩)
    · exact .inl ⟨h.symm,k.symm⟩
    · exact .inr ⟨h.symm,k.symm⟩
  loopless.irrefl := by
    rintro ⟨x,b⟩
    cases x <;> simp [nextOnArm]

/-- Four distinct vertices in order. The common step is positive.
No shortest walk through all four vertices is required. -/
def finds (paint : Point L → ℕ) : Prop :=
  ∃ (p : Fin 4 → Point L) (d : ℕ),
    Function.Injective p ∧ Function.Injective (paint ∘ p) ∧ 0 < d ∧
    ∀ i : Fin 3, (diagram L).dist (p i.castSucc) (p i.succ) = d

/-- Count colours actually used, irrespective of their names. -/
noncomputable def threshold (L : ℕ) : ℕ :=
  sInf {r : ℕ | 0 < r ∧
    ∀ paint : Point L → ℕ, (univ.image paint).card = r → finds paint}

/-- Growth question with numerical and asymptotic bounds. -/
def conclusion : Prop :=
  (∀ L, Fintype.card (Point L) = 8*L+2 ∧ (diagram L).Connected) ∧
  (∀ L, IsLeast {r : ℕ | 0 < r ∧
      ∀ paint : Point L → ℕ, (univ.image paint).card = r → finds paint} (threshold L)) ∧
  threshold 1 = 5 ∧
  (∀ L m : ℕ, 4^m ≤ L → 2^m + 2 ≤ threshold L) ∧
  (∀ L : ℕ, 64 ≤ L → 36 ≤ threshold L) ∧
  (∀ L : ℕ, 1 ≤ L →
    (L:ℝ) * exp (-(4 + log 2) * √(log L)) ≤ threshold L ∧
    threshold L ≤ 10 * rothNumberNat L + 3) ∧
  (∀ᶠ L : ℕ in atTop, (L:ℝ) * exp (-(2 * √(2 * log (2500/971))) * √(log L)) ≤ threshold L) ∧
  (∀ᶠ L : ℕ in atTop, (L:ℝ) * exp (-(2751/1000) * √(log L)) ≤ threshold L) ∧
  Tendsto threshold atTop atTop ∧
  Tendsto (fun L => log (threshold L) / log (L:ℝ)) atTop (nhds 1) ∧
  Tendsto (fun L => (threshold L : ℝ) / L) atTop (nhds 0)

end Question
