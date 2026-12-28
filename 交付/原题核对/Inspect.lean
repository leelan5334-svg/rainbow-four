import Answer

/-! Direct checks on the quantifiers of the problem and the two finite examples. -/
namespace Question
open Finset
variable {L r : ℕ}

/-- For every positive number of colours the forcing property has the expected direction. -/
theorem forcing_iff (hr : 0 < r) :
    (∀ paint : Point L → ℕ, (univ.image paint).card = r → finds paint) ↔
      threshold L ≤ r := by
  rw [same_colouring,same_threshold]
  constructor
  · exact RainbowFour.aw_le hr
  · intro high paint onto
    by_contra avoids
    have h := RainbowFour.lt_aw onto avoids
    rw [Fintype.card_fin] at h
    exact (not_lt_of_ge high) h

/-- In particular an actual colouring exists at each positive count below the threshold. -/
theorem available_iff (hr : 0 < r) :
    (∃ paint : Point L → ℕ, (univ.image paint).card = r ∧ ¬ finds paint) ↔
      r < threshold L := by
  rw [← not_le,← forcing_iff hr]
  push Not
  rfl

theorem last_avoiding (hL : 1 ≤ L) :
    IsGreatest {r | 0 < r ∧
      ∃ paint : Point L → ℕ, (univ.image paint).card = r ∧ ¬ finds paint} (threshold L-1) := by
  have lo : 2^0 + 2 ≤ threshold L := by
    rw [same_threshold]
    exact RainbowFour.elementary hL
  have hr : 0 < threshold L - 1 := by omega
  refine ⟨⟨hr,(available_iff hr).mpr (by omega)⟩,?_⟩
  intro r h
  have := (available_iff h.1).mp h.2
  omega

theorem four_colours_at_one :
    ∃ paint : Point 1 → ℕ, (univ.image paint).card = 4 ∧ ¬ finds paint := by
  rw [available_iff (by decide),same_threshold,RainbowFour.a_one]
  decide

theorem thirty_five (hL : 64 ≤ L) :
    ∃ paint : Point L → ℕ, (univ.image paint).card = 35 ∧ ¬ finds paint := by
  rw [available_iff (by decide),same_threshold]
  exact RainbowFour.Witness.from64 hL

#print axioms Question.forcing_iff
#print axioms Question.available_iff
#print axioms Question.last_avoiding
#print axioms Question.four_colours_at_one
#print axioms Question.thirty_five

end Question
