import RainbowFour.TorusGrid
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.SpecificLimits.Basic

/-! The independent translations are finite. A double count works for any
prescribed family of points, so the later choice of an orbit is deterministic. -/
noncomputable section
namespace RainbowFour.Torus
open Finset Profile
open scoped Classical

def Rich (d : ℕ) : Prop :=
  ∀ {q : ℕ} [Fact q.Prime], 30000000 ≤ q →
    ∀ (g : Fin d → ZMod q → ℝ), (∀ i, Grid q (g i)) →
      4*((q:ℝ)*rate)^d ≤ mass 1 g

theorem exists_rich : ∃ d : ℕ, 0 < d ∧ Rich d := by
  have hr : 0 < rate := by norm_num [rate]
  have hs : rate < speed := by norm_num [rate,speed,lam,drift]
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (100*rate) ((one_lt_div hr).mpr hs)
  rw [div_pow,lt_div_iff₀ (pow_pos hr _)] at hn
  refine ⟨n+1,Nat.succ_pos _,?_⟩
  intro q hprime hq g hg
  have hb := mass_lower (show (0:ℝ) ≤ 1 by norm_num) hq hg
  rw [f_one,mul_one] at hb
  apply le_trans _ hb
  rw [pow_succ,mul_pow,mul_pow]
  have hm := mul_le_mul_of_nonneg_left hn.le (show 0 ≤ (q:ℝ)^(n+1) by positivity)
  rw [pow_succ (q:ℝ)] at hm
  linarith only [hm]

abbrev Shift (q d m : ℕ) := Fin m → Fin d → ZMod q

def grids {q d m : ℕ} (x : Fin m → Fin d → ℝ)
    (j : Fin m) (i : Fin d) (a : ZMod q) := x j i + a.val * mesh q

def Hits {q d m : ℕ} (x : Fin m → Fin d → ℝ) (a : Shift q d m) :=
  ∀ j, Success 1 (grids x j) (a j)

lemma hit_count {q d m : ℕ} [Fact q.Prime] (hq : 30000000 ≤ q) (hd : Rich d)
    (x : Fin m → Fin d → ℝ) :
    (Fintype.card (Shift q d m) : ℝ)*(4^m*rate^(d*m)) ≤ ∑ a : Shift q d m, indicator (Hits x a) := by
  let r (j : Fin m) (b : Fin d → ZMod q) := indicator (Success 1 (grids x j) b)
  have he (a : Shift q d m) : indicator (Hits x a) = ∏ j, r j (a j) := by
    unfold r indicator Hits
    simp only [prod_boole,mem_univ,forall_const]
    split <;> simp_all only
  have hr : 0 < rate := by norm_num [rate]
  calc
    _ = ∏ _j : Fin m, 4*((q:ℝ)*rate)^d := by
      simp only [Fintype.card_fun,Fintype.card_fin,ZMod.card,Nat.cast_pow,
        prod_const,card_univ,pow_mul,mul_pow]
      ring
    _ ≤ ∏ j : Fin m, ∑ b, r j b := by
      apply prod_le_prod₀ (fun _ _ => by positivity)
      intro j _
      exact hd hq (grids x j) (fun i => basic_grid _)
    _ = _ := by rw [Fintype.prod_sum]; exact sum_congr rfl fun a _ => (he a).symm

theorem selection {d : ℕ} (hd : Rich d) (N m : ℕ)
    (v : ℕ → Fin m → Fin d → ℝ) :
    ∃ (c : Fin m → Fin d → ℝ) (S : Finset ℕ), S ⊆ range N ∧
      (N:ℝ)*(4^m*rate^(d*m)) ≤ S.card ∧
      ∀ n ∈ S, ∀ j, ∃ z, Good d 1 (fun i => v n j i + c j i) z := by
  obtain ⟨q,hq,hp⟩ := Nat.exists_infinite_primes 30000000
  let _ : Fact q.Prime := ⟨hp⟩
  let A := Shift q d m
  let S (a : A) := (range N).filter (fun n => Hits (v n) a)
  have he (a : A) : (S a).card = ∑ n ∈ range N, indicator (Hits (v n) a) := by
    unfold indicator S
    rw [sum_boole]
  have hl : (∑ _a : A, (N:ℝ)*(4^m*rate^(d*m))) ≤ ∑ a : A, ((S a).card:ℝ) := by
    have h := sum_le_sum (s := range N) fun n _ => hit_count hq hd (v n)
    simp only [sum_const,card_range,nsmul_eq_mul] at h
    simp_rw [he]
    rw [sum_comm]
    rw [sum_const,card_univ,nsmul_eq_mul]
    apply le_trans _ h
    unfold A
    exact le_of_eq (by ring)
  obtain ⟨a,_,ha⟩ := exists_le_of_sum_le univ_nonempty hl
  refine ⟨fun j i => (a j i).val * mesh q,S a,filter_subset _ _,ha,?_⟩
  intro n hn j
  exact (mem_filter.mp hn).2 j

end RainbowFour.Torus
