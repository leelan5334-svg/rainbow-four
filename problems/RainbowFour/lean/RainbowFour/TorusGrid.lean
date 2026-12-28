import RainbowFour.TorusBins
import RainbowFour.Sampling
import Mathlib.Algebra.Order.Floor.Ring

/-! A prime denominator ensures that multiplication by -3 still permutes every
translated grid. The point of a cell need not be its left endpoint. -/
noncomputable section
namespace RainbowFour.Torus
open Finset Profile
open scoped Classical

variable {q : ℕ} [Fact q.Prime]

def mesh (q : ℕ) : ℝ := 3 / q

def Grid (q : ℕ) (g : ZMod q → ℝ) : Prop :=
  ∃ c : ℝ, ∃ m : ℤ, (m : ZMod q) ≠ 0 ∧
    ∀ j, g j = c + (m:ℝ) * j.val * mesh q

lemma basic_grid (c : ℝ) : Grid q (fun j => c + j.val * mesh q) :=
  ⟨c,1,by simp,by simp⟩

omit [Fact q.Prime] in
lemma mesh_spec (hq : 30000000 ≤ q) : Fine (mesh q) ∧ q*mesh q = 3 := by
  have he : (30000000:ℝ) ≤ q := by exact_mod_cast hq
  have hp : 0 < (q:ℝ) := by linarith
  exact ⟨⟨div_pos (by norm_num) hp,(div_le_iff₀ hp).2 (by linarith)⟩,mul_div_cancel₀ _ hp.ne'⟩

lemma grid_turn {g : ZMod q → ℝ} (hq : 30000000 ≤ q) (hg : Grid q g) (z : ℝ) :
    Grid q (fun j => turn z (g j)) := by
  by_cases h : z < 1
  · simpa [turn,h] using hg
  obtain ⟨c,m,hm,he⟩ := hg
  have h₃ : (3 : ZMod q) ≠ 0 := by
    have hval := ZMod.val_natCast_of_lt (show 3 < q by omega)
    norm_num at hval
    intro hh
    simp [hh] at hval
  refine ⟨1-3*c,-3*m,?_,?_⟩
  · push_cast
    exact mul_ne_zero (neg_ne_zero.mpr h₃) hm
  · intro j
    simp only [turn,h,↓reduceIte,he]
    push_cast
    ring

lemma grid_cells {g : ZMod q → ℝ} (hq : 30000000 ≤ q) (hg : Grid q g) :
    ∃ e : Fin q ≃ ZMod q, ∃ r : ℝ, 0 ≤ r ∧ r < mesh q ∧
      ∀ j : Fin q, Cong (g (e j)) (j.val * mesh q + r) := by
  obtain ⟨c,m,hm,he⟩ := hg
  obtain ⟨⟨hpos,_⟩,hmesh⟩ := mesh_spec hq
  let k : ℤ := ⌊c / mesh q⌋
  let r := c - k * mesh q
  have hk : (k:ℝ) ≤ c / mesh q := Int.floor_le _
  have hk' : c / mesh q < (k:ℝ)+1 := Int.lt_floor_add_one _
  let perm := (Equiv.mulLeft₀ (m:ZMod q) hm).trans (Equiv.addRight (k:ZMod q))
  let e := (ZMod.finEquiv q).toEquiv.trans perm.symm
  refine ⟨e,r,sub_nonneg.mpr ((le_div_iff₀ hpos).mp hk),?_,?_⟩
  · unfold r
    linarith only [(div_lt_iff₀ hpos).mp hk']
  · intro j
    have hcast : (m:ZMod q)*e j+(k:ZMod q) = (j.val : ZMod q) := by
      change perm (perm.symm ((ZMod.finEquiv q) j)) = _
      rw [Equiv.apply_symm_apply]
      have hf {p : ℕ} [NeZero p] (l : Fin p) : ((ZMod.finEquiv p) l).val = l.val := by
        cases p with
        | zero => exact Fin.elim0 l
        | succ p => rfl
      apply ZMod.val_injective q
      rw [hf,ZMod.val_natCast_of_lt j.isLt]
    have hd : (q:ℤ) ∣ m*((e j).val:ℤ)+k-(j.val:ℤ) := by
      apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp
      push_cast
      rw [ZMod.natCast_zmod_val]
      exact hcast.symm
    obtain ⟨d,hd⟩ := hd
    have he' : (m:ℝ)*(e j).val+k-j.val = (q:ℝ)*d := by exact_mod_cast hd
    refine ⟨d,?_⟩
    rw [he]
    unfold r
    linarith only [congrArg (fun u : ℝ => u * mesh q) he',congrArg (fun u : ℝ => u*d) hmesh]

def indicator (p : Prop) : ℝ := if p then 1 else 0

lemma ind_nonneg (p : Prop) : 0 ≤ indicator p := by unfold indicator; split <;> norm_num

lemma ind_mono {p q : Prop} (h : p → q) : indicator p ≤ indicator q := by
  by_cases hp : p
  · simp [indicator,hp,h hp]
  · rw [indicator,ite_eq_right hp]
    exact ind_nonneg _

def Success {n : ℕ} (s : ℝ) (g : Fin n → ZMod q → ℝ) (j : Fin n → ZMod q) : Prop :=
  ∃ z, Good n s (fun i => g i (j i)) z

def mass {n : ℕ} (s : ℝ) (g : Fin n → ZMod q → ℝ) :=
  ∑ j : Fin n → ZMod q, indicator (Success s g j)

lemma mass_nonneg {n : ℕ} (s : ℝ) (g : Fin n → ZMod q → ℝ) : 0 ≤ mass s g :=
  sum_nonneg fun _ _ => ind_nonneg _

def remGrid {n : ℕ} (g : Fin (n+1) → ZMod q → ℝ) (z : ℝ) (i : Fin n) (j : ZMod q) :=
  turn z (g i.succ j)

lemma mass_split {n : ℕ} (s : ℝ) (g : Fin (n+1) → ZMod q → ℝ) (e : Fin q ≃ ZMod q) :
    mass s g = ∑ i : Fin q, ∑ j : Fin n → ZMod q,
      indicator (Success s g (Fin.cons (e i) j)) := by
  unfold mass
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => ZMod q)).sum_comp,
    Fintype.sum_prod_type,← e.sum_comp]
  rfl

omit [Fact q.Prime] in
lemma success_cons {n : ℕ} {s z : ℝ} {g : Fin (n+1) → ZMod q → ℝ} {i : ZMod q}
    {j : Fin n → ZMod q} (hz : Row s (g 0 i) z) (hl : n=0 → 1/4 < z ∧ z < 2/3)
    (h : Success (state z) (remGrid g z) j) : Success s g (Fin.cons i j) := by
  obtain ⟨a,ha⟩ := h
  refine ⟨Fin.cons z a,?_⟩
  rw [Good]
  simp only [Fin.cons_zero]
  refine ⟨hz,hl,?_⟩
  have ht : tail (Fin.cons z a) = a := by funext k; simp [tail]
  have hr : rest (fun l => g l (Fin.cons (α := fun _ => ZMod q) i j l)) z = fun l => remGrid g z l (j l) := by
    funext k
    simp [rest,remGrid]
  rw [ht,hr]
  exact ha

lemma mass_one {s : ℝ} (hs : 0 ≤ s) (hq : 30000000 ≤ q)
    {g : Fin 1 → ZMod q → ℝ} (hg : ∀ i, Grid q (g i)) : (q:ℝ)/25 ≤ mass s g := by
  obtain ⟨e,r,hr,hr',he⟩ := grid_cells hq (hg 0)
  let low := q/9
  let high := q/6
  let ok (j : ℕ) := low ≤ j ∧ j < high
  have hl : low ≤ high := by unfold low high; omega
  have hi : high ≤ q := by unfold high; omega
  have hsz : (q:ℝ)/25 ≤ ((high-low:ℕ):ℝ) := by
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<25)]
    exact_mod_cast (show q ≤ (high-low)*25 by unfold low high; omega)
  have hc : ∑ i : Fin q, indicator (ok i.val) = ((high-low:ℕ):ℝ) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => indicator (ok i))]
    have hsub : (range q).filter ok = Ico low high := by
      ext i
      simp only [mem_filter,mem_range,ok,mem_Ico]
      omega
    unfold indicator
    calc
      _ = ∑ _i ∈ (range q).filter ok, (1:ℝ) := by
        rw [sum_filter]
        apply sum_congr rfl
        intro j _
        by_cases hj : low ≤ j ∧ j < high <;> simp [ok,hj]
      _ = _ := by rw [hsub,sum_const,Nat.card_Ico,nsmul_eq_mul,mul_one]
  rw [mass_split s g e]
  apply hsz.trans
  rw [← hc]
  apply sum_le_sum
  intro i _
  have haux : (∑ j : Fin 0 → ZMod q, indicator (Success s g (Fin.cons (e i) j))) =
      indicator (Success s g (Fin.cons (e i) (fun k => Fin.elim0 k))) := by
    rw [Fintype.sum_unique]
    congr 2
  rw [haux]
  apply ind_mono
  intro h
  let z := i.val * mesh q + r
  have hpos := (mesh_spec hq).1.1
  have hmesh := (mesh_spec hq).2
  have hu : (q:ℝ) < 9*((i.val:ℝ)+1) := by
    exact_mod_cast (show q < 9*(i.val+1) by have := h.1; unfold low at this; omega)
  have hv : 6*((i.val:ℝ)+1) ≤ q := by
    exact_mod_cast (show 6*(i.val+1) ≤ q by have := h.2; unfold high at this; omega)
  have hm := (mesh_spec hq).1.2
  have hz1 : 1/4 < z := by
    unfold z
    linarith only [mul_lt_mul_of_pos_right hu hpos,hmesh,hm,hr]
  have hz2 : z < 2/3 := by
    unfold z
    linarith only [mul_le_mul_of_nonneg_right hv hpos.le,hmesh,hr']
  have hw : Row s (g 0 (e i)) z :=
    ⟨he i,by linarith,by linarith,by linarith,.inl (by unfold gap; linarith)⟩
  refine success_cons hw (fun _ => ⟨hz1,hz2⟩) ?_
  exact ⟨fun k => Fin.elim0 k, trivial⟩

def speed := (lam+drift)/3

lemma speed_pos : 0 < speed := by norm_num [speed,lam,drift]

theorem mass_lower {n : ℕ} {s : ℝ} (hs : 0 ≤ s) (hq : 30000000 ≤ q)
    {g : Fin (n+1) → ZMod q → ℝ} (hg : ∀ i, Grid q (g i)) :
    (q:ℝ)/25 * ((q:ℝ)*speed)^n * f s ≤ mass s g := by
  induction n generalizing s with
  | zero =>
    rw [pow_zero,mul_one]
    exact (mul_le_of_le_one_right (by positivity) (f_bounds hs).2).trans (mass_one hs hq hg)
  | succ n ih =>
    obtain ⟨e,r,hr,hr',he⟩ := grid_cells hq (hg 0)
    obtain ⟨hmesh,hm⟩ := mesh_spec hq
    let C := (q:ℝ)/25 * ((q:ℝ)*speed)^n
    have hC : 0 ≤ C := by have := speed_pos; unfold C; positivity
    have hcount := bins hs hmesh hm
    rw [← Fin.sum_univ_eq_sum_range (fun j => score s (mesh q) (j*mesh q))] at hcount
    rw [mass_split s g e,pow_succ,← mul_assoc, mul_assoc _ ((q:ℝ)*speed)]
    apply le_trans (mul_le_mul_of_nonneg_left hcount hC)
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    let z := i.val * mesh q + r
    have h0 : i.val * mesh q ≤ z := le_add_of_nonneg_right hr
    have h1 : z < i.val * mesh q + mesh q := by unfold z; linarith
    by_cases ha : Accept s (mesh q) (i.val * mesh q)
    · obtain ⟨hw,hz,hs'⟩ := score_row h0 h1 (he i) ha
      have htail (l : Fin (n+1)) : Grid q (remGrid g z l) := grid_turn hq (hg l.succ) _
      apply (mul_le_mul_of_nonneg_left hs' hC).trans
      apply (ih hz htail).trans
      exact sum_le_sum fun _ _ => ind_mono (success_cons hw (by omega))
    · rw [score,ite_eq_right ha,mul_zero]
      exact sum_nonneg fun _ _ => ind_nonneg _

end RainbowFour.Torus
