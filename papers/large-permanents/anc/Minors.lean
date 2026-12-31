import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The Berkowitz–Devlin conjecture on large permanents
Kenny Daniel (platypii@gmail.com)

The main theorem, `PermanentStability.permanent_deficit`, gives the
Berkowitz–Devlin bound with constant 1/5. The final theorem,
`PermanentStability.permanent_rate_cap`, bounds any such constant by log(2)/2.
To follow the proof, start with `Occupancy.scaled_minors`. It combines
`Occupancy.path_bound` (the reduction to one row) and
`Occupancy.averaged_signs` (Lemma 1). In the application, w = 1/R and
μ = E|Y|, so the gap L in the paper is 1 - μ.

Run `lake build` in this directory. The only dependency is Mathlib v4.34.1.
-/

noncomputable section
namespace PermanentStability
open Finset Real intervalIntegral
open scoped ComplexConjugate

variable {I : Type*} [Fintype I] (A : Matrix I I ℂ)

/-- The operator norm of A on complex Euclidean space is at most one. -/
abbrev Contracts := ∀ x : I → ℂ, ∑ i, ‖∑ j, A i j * x j‖^2 ≤ ∑ j, ‖x j‖^2

namespace Occupancy

private lemma transpose_bound (hc : Contracts A) (b : I → ℂ) :
    ∑ j, ‖∑ i, b i * A i j‖^2 ≤ ∑ i, ‖b i‖^2 := by
  let x := fun j => conj (∑ i, b i * A i j)
  have e : ∑ i, b i * ∑ j, A i j * x j = ∑ j, (∑ i, b i * A i j) * x j := by
    simp only [sum_mul, mul_sum, mul_assoc]
    rw [sum_comm]
  have v := congrArg Complex.re e
  have u (r s : ℂ) : 2 * (r*s).re ≤ ‖r‖^2 + ‖s‖^2 := by
    have a := Complex.re_le_norm (r*s)
    rw [norm_mul] at a
    linarith only [a, sq_nonneg (‖r‖-‖s‖)]
  have t := sum_le_sum (s := univ) fun i _ => u (b i) (∑ j, A i j * x j)
  rw [← mul_sum, sum_add_distrib] at t
  have h := hc x
  simp only [x, Complex.re_sum, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq, Complex.norm_conj] at h v t
  linarith only [t, v, h]

/-! ## 1. The vector of minors and its column expansion

Coordinates are indexed by row sets T. A bijection from S to T assigns
each selected column to a distinct row. -/
section
abbrev State (I : Type*) := Finset I → ℂ

variable [DecidableEq I]

def raiseAt (i : I) (v : State I) (T : Finset I) : ℂ :=
  if i ∈ T then v (T.erase i) else 0

def lowerAt (i : I) (v : State I) (T : Finset I) : ℂ :=
  if i ∈ T then 0 else v (insert i T)

def create (j : I) (v : State I) (T : Finset I) : ℂ :=
  ∑ i, A i j * raiseAt i v T

def remove (j : I) (v : State I) (T : Finset I) : ℂ :=
  ∑ i, conj (A i j) * lowerAt i v T

/-- The permanent of the submatrix on columns S and rows T. -/
def state (S T : Finset I) : ℂ := ∑ σ : S ≃ T, ∏ k : S, A (σ k) k

omit [Fintype I] in
lemma state_degree {S T : Finset I} (h : S.card ≠ T.card) : state A S T = 0 := by
  have : IsEmpty (S ≃ T) := ⟨fun σ => h (by simpa using Fintype.card_congr σ)⟩
  simp [state]

omit [Fintype I] in
lemma state_empty (T : Finset I) : state A ∅ T = if T = ∅ then 1 else 0 := by
  split_ifs with h
  · simp [h, state]
  · exact state_degree A (by simpa [eq_comm] using h)

lemma state_top : state A univ univ = A.permanent := by
  let e : (univ : Finset I) ≃ I := Equiv.subtypeUnivEquiv mem_univ
  refine Fintype.sum_equiv e.permCongr _ _ fun σ => ?_
  refine Fintype.prod_equiv e _ _ fun i => ?_
  simp [Equiv.permCongr_apply, e]

/-- Erasing the chosen row is the same as excluding it from the row type. -/
private def eraseRow {T : Finset I} (i : T) : {k : T // k ≠ i} ≃ ↥(T.erase (i : I)) where
  toFun k := ⟨k.val, mem_erase.mpr ⟨fun h => k.property (Subtype.ext h), k.val.property⟩⟩
  invFun k := ⟨⟨k.val, (mem_erase.mp k.property).2⟩,
    fun h => (mem_erase.mp k.property).1 (congrArg Subtype.val h)⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma state_insert {S : Finset I} {j : I} (h : j ∉ S) :
    state A (insert j S) = create A j (state A S) := by
  funext T
  simp only [create, raiseAt, mul_ite, mul_zero, sum_ite_mem, univ_inter]
  rw [← Finset.sum_coe_sort T]
  -- Represent the new column by none, then group bijections by its image.
  let col := (subtypeInsertEquivOption h).symm
  let term (σ : Option S ≃ T) := ∏ k : Option S, A (σ k) (col k)
  have expand : state A (insert j S) T = ∑ σ, term σ := by
    refine Fintype.sum_equiv (col.symm.equivCongr (Equiv.refl T)) _ _ fun σ => ?_
    exact (col.prod_comp (fun k => A (σ k) k)).symm
  rw [expand, ← Fintype.sum_fiberwise (fun σ : Option S ≃ T => σ none) term]
  refine sum_congr rfl fun i _ => ?_
  -- After fixing the image i, restrict to a bijection from S to T without i.
  let restrict := (Equiv.optionSubtype (α := S) i).trans ((Equiv.refl S).equivCongr (eraseRow i))
  rw [state, mul_sum]
  refine Fintype.sum_equiv restrict _ _ fun σ => ?_
  dsimp only [term]
  rw [Fintype.prod_option, σ.property]
  rfl

end

/-! ## 2. Adding a row and taking the adjoint -/
section
def mass (v : State I) : ℝ := ∑ T, ‖v T‖^2

lemma mass_nonneg (v : State I) : 0 ≤ mass v := sum_nonneg fun _ _ => sq_nonneg _

def pair (v w : State I) : ℂ := ∑ T, conj (v T) * w T

lemma pair_self (v : State I) : pair v v = (mass v : ℂ) := by
  unfold pair mass
  rw [Complex.ofReal_sum]
  refine sum_congr rfl fun T _ => ?_
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma conj_pair (v w : State I) : conj (pair v w) = pair w v := by
  simp only [pair, map_sum, map_mul, starRingEnd_self_apply, mul_comm]

variable [DecidableEq I]

def sign (i : I) (T : Finset I) : ℝ := if i ∈ T then -1 else 1

/-- Sum over the same pairs of row sets, indexed by the larger or the smaller set. -/
private lemma sum_row_pairs {M : Type*} [AddCommMonoid M] (i : I)
    (f : Finset I → Finset I → M) :
    (∑ T, if i ∈ T then f (T.erase i) T else 0) =
    ∑ T, if i ∉ T then f T (insert i T) else 0 := by
  simp only [← sum_filter]
  refine sum_bij' (fun T _ => T.erase i) (fun T _ => insert i T) (by simp) (by simp) ?_ ?_ ?_
  · exact fun T ht => insert_erase (mem_filter.mp ht).2
  · exact fun T ht => erase_insert (mem_filter.mp ht).2
  · intro T ht
    rw [insert_erase (mem_filter.mp ht).2]

lemma free (i : I) (v : State I) :
    mass (raiseAt i v) = ∑ T : Finset I, if i ∉ T then ‖v T‖^2 else 0 := by
  simpa [mass, raiseAt, apply_ite norm, ite_pow] using sum_row_pairs i (fun S _ => ‖v S‖^2)

lemma occupied (i : I) (v : State I) :
    mass (lowerAt i v) = ∑ T : Finset I, if i ∈ T then ‖v T‖^2 else 0 := by
  simpa [mass, lowerAt, apply_ite norm, ite_pow] using (sum_row_pairs i (fun _ T => ‖v T‖^2)).symm

lemma adjointAt (i : I) (v w : State I) :
    pair (raiseAt i v) w = pair v (lowerAt i w) := by
  simpa [pair, raiseAt, lowerAt, apply_ite (conj : ℂ → ℂ), ite_mul, mul_ite]
    using sum_row_pairs i (fun S T => conj (v S) * w T)

variable (j : I)

lemma adjoint (v w : State I) :
    pair (create A j v) w = pair v (remove A j w) := by
  simp only [pair, create, remove, map_sum, map_mul, sum_mul, mul_sum]
  rw [sum_comm, sum_comm (f := fun T i => conj (v T) * (conj (A i j) * lowerAt i w T))]
  refine sum_congr rfl fun i _ => ?_
  simp only [mul_assoc, mul_left_comm (conj (v _)) (conj (A i j)), ← mul_sum]
  exact congrArg (conj (A i j) * ·) (adjointAt i v w)

omit [Fintype I] in
lemma commuteAt (i k : I) (v : State I) (T : Finset I) :
    lowerAt i (raiseAt k v) T = raiseAt k (lowerAt i v) T +
      if k = i then (sign i T : ℂ) * v T else 0 := by
  by_cases e : k = i
  · subst k
    by_cases h : i ∈ T <;> simp [raiseAt, lowerAt, sign, h]
  by_cases h : i ∈ T <;> by_cases g : k ∈ T <;>
    simp [raiseAt, lowerAt, h, g, e, Ne.symm e, erase_insert_of_ne (Ne.symm e)]

def balance (T : Finset I) : ℝ := ∑ i, ‖A i j‖^2 * sign i T

lemma commute (v : State I) (T : Finset I) :
    remove A j (create A j v) T =
      create A j (remove A j v) T + (balance A j T : ℂ) * v T := by
  have e (i : I) : lowerAt i (create A j v) T = ∑ k, A k j * lowerAt i (raiseAt k v) T := by
    by_cases hi : i ∈ T <;> simp [lowerAt, create, hi]
  have f (k : I) : raiseAt k (remove A j v) T = ∑ i, conj (A i j) * raiseAt k (lowerAt i v) T := by
    by_cases hk : k ∈ T <;> simp [raiseAt, remove, hk]
  rw [remove, create]
  simp only [e, f, commuteAt, mul_add, mul_ite, mul_zero, sum_add_distrib, sum_ite_eq', mem_univ,
    ↓reduceIte, balance, Complex.ofReal_sum, Complex.ofReal_mul, sum_mul, mul_sum]
  congr 1
  · rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  · refine sum_congr rfl fun i _ => ?_
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    ring

/-- The contributions from distinct rows cancel when we reverse the two moves. -/
lemma reverse_mass (v : State I) :
    mass (create A j v) = mass (remove A j v) + ∑ T, balance A j T * ‖v T‖^2 := by
  have h : pair v (create A j (remove A j v)) = (mass (remove A j v) : ℂ) := by
    rw [← conj_pair, adjoint, pair_self, Complex.conj_ofReal]
  apply Complex.ofReal_injective
  rw [← pair_self, adjoint, Complex.ofReal_add, ← h, Complex.ofReal_sum]
  simp only [pair, commute, mul_add, sum_add_distrib]
  congr 1
  refine sum_congr rfl fun T _ => ?_
  rw [Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  ring

/-- Cauchy–Schwarz bounds the column ratio when the column is already present. -/
private lemma mass_create_sq_le (v : State I) :
    mass (create A j v) ^ 2 ≤ mass v * mass (remove A j (create A j v)) := by
  let u := remove A j (create A j v)
  have e : (mass (create A j v) : ℂ) = pair v u := by rw [← pair_self, adjoint]
  have b : mass (create A j v) ≤ ∑ T, ‖v T‖ * ‖u T‖ := by
    have a := norm_sum_le univ (fun T => conj (v T) * u T)
    change ‖pair v u‖ ≤ _ at a
    rw [← e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mass_nonneg _)] at a
    simpa only [norm_mul, Complex.norm_conj] using a
  exact (pow_le_pow_left₀ (mass_nonneg _) b 2).trans
    (sum_mul_sq_le_sq_mul_sq univ (fun T => ‖v T‖) (fun T => ‖u T‖))

end

/-! ## 3. The squared norm and row weights -/
section
variable (w : I → ℝ)

/-- Row i is scaled by √(w i), where w i is the reciprocal of the paper's Rᵢ. -/
def tilt : Matrix I I ℂ := Matrix.of fun i j => (Real.sqrt (w i) : ℂ) * A i j

omit [Fintype I] in
lemma tilt_sq (hw : ∀ i, 0 ≤ w i) (i j : I) :
    ‖tilt A w i j‖^2 = w i * ‖A i j‖^2 := by
  simp [tilt, mul_pow, Real.sq_sqrt (hw i)]

private lemma tilt_dual (hc : Contracts A) (hw : ∀ i, 0 ≤ w i) (x : I → ℂ) :
    ∑ j, ‖∑ i, x i * tilt A w i j‖^2 ≤ ∑ i, w i * ‖x i‖^2 := by
  simpa only [tilt, Matrix.of_apply, mul_assoc, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (hw _), mul_comm (w _)] using
    transpose_bound A hc fun i => x i * (Real.sqrt (w i) : ℂ)

/-- Sum a coordinatewise contraction estimate over all row sets. -/
private lemma sum_mass_le {u v : I → State I}
    (bound : ∀ T, ∑ j, ‖v j T‖^2 ≤ ∑ i, w i * ‖u i T‖^2) :
    ∑ j, mass (v j) ≤ ∑ i, w i * mass (u i) := by
  simp only [mass, mul_sum]
  rw [sum_comm, sum_comm (s := univ) (f := fun i T => w i * ‖u i T‖^2)]
  exact sum_le_sum fun T _ => bound T

variable [DecidableEq I]

/-- Squared norm of the unnormalized vector of minors. -/
def energy (S : Finset I) := mass (state A S)

lemma energy_empty : energy A ∅ = 1 := by
  simp [energy, mass, state_empty, apply_ite norm, ite_pow]

lemma energy_top : energy A univ = ‖A.permanent‖^2 := by
  unfold energy mass
  rw [sum_eq_single_of_mem univ (mem_univ _), state_top]
  intro T _ ht
  rw [state_degree A (by rw [card_univ]; exact fun e => ht (eq_univ_of_card T e.symm))]
  simp

lemma energy_pos (hne : A.permanent ≠ 0) (S : Finset I) : 0 < energy A S := by
  refine Finset.strongDownwardInductionOn S ?_ (card_le_univ _)
  intro T ih _
  by_cases h : T = univ
  · rw [h, energy_top]
    positivity
  obtain ⟨j, hj⟩ := not_forall.mp (mt eq_univ_iff_forall.mpr h)
  have next_pos := ih (card_le_univ _) (ssubset_insert hj)
  have bound := mass_create_sq_le A j (state A T)
  rw [← state_insert A hj] at bound
  exact pos_of_mul_pos_left ((pow_pos next_pos 2).trans_le bound) (mass_nonneg _)

lemma create_tilt (hc : Contracts A) (hw : ∀ i, 0 ≤ w i) (v : State I) :
    (∑ j, mass (create (tilt A w) j v)) ≤
      ∑ T : Finset I, (∑ i, if i ∉ T then w i else 0) * ‖v T‖^2 := by
  have aux (T : Finset I) : (∑ j, ‖create (tilt A w) j v T‖^2) ≤
      ∑ i, w i * ‖raiseAt i v T‖^2 := by
    simpa only [create, mul_comm] using tilt_dual A w hc hw (fun i => raiseAt i v T)
  refine (sum_mass_le w aux).trans_eq ?_
  simp only [free, mul_sum, sum_mul, mul_ite, ite_mul, mul_zero, zero_mul]
  rw [sum_comm]

lemma remove_tilt (hc : Contracts A) (hw : ∀ i, 0 ≤ w i) (v : State I) :
    (∑ j, mass (remove (tilt A w) j v)) ≤
      ∑ T : Finset I, (∑ i, if i ∈ T then w i else 0) * ‖v T‖^2 := by
  have aux (T : Finset I) : (∑ j, ‖remove (tilt A w) j v T‖^2) ≤
      ∑ i, w i * ‖lowerAt i v T‖^2 := by
    have e (j : I) : conj (remove (tilt A w) j v T) =
        ∑ i, conj (lowerAt i v T) * tilt A w i j := by
      simp only [remove, map_sum, map_mul, starRingEnd_self_apply, mul_comm]
    simpa only [← e, Complex.norm_conj] using
      tilt_dual A w hc hw (fun i => conj (lowerAt i v T))
  refine (sum_mass_le w aux).trans_eq ?_
  simp only [occupied, mul_sum, sum_mul, mul_ite, ite_mul, mul_zero, zero_mul]
  rw [sum_comm]

end

/-! ## 4. One ratio for each column

For the weighted matrix B, exp (edge (value B) S j) is the ratio rⱼ in (3).
We multiply by the energy of S to avoid normalizing the vector of minors. -/
section
variable [DecidableEq I]

def edge (F : Finset I → ℝ) (S : Finset I) (j : I) := F (insert j S) - F (S.erase j)

def hit (S : Finset I) (j : I) : ℝ := if j ∈ S then 1 else 0

def bias (w : I → ℝ) (S : Finset I) (p : ℝ) := ∑ j, (hit S j - p) * w j

variable (hne : A.permanent ≠ 0) (S : Finset I)

def value (S : Finset I) := log (energy A S)

def weight (i j : I) := ‖A i j‖^2

include hne in
private lemma edge_ratio_le (j : I) :
    energy A S * exp (edge (value A) S j) ≤
      if j ∈ S then mass (remove A j (state A S)) else mass (create A j (state A S)) := by
  have e := energy_pos A hne
  rw [edge, value, value, exp_sub, exp_log (e _), exp_log (e _)]
  by_cases h : j ∈ S
  · rw [ite_eq_left h, insert_eq_of_mem h, ← mul_div_assoc, div_le_iff₀ (e _),
      mul_comm _ (energy A (S.erase j))]
    have a := mass_create_sq_le A j (state A (S.erase j))
    rw [← state_insert A (notMem_erase _ _), insert_erase h, sq] at a
    exact a
  rw [ite_eq_right h, erase_eq_of_notMem h, mul_div_cancel₀ _ (e _).ne']
  rw [energy, state_insert A h]

private lemma sum_centered_balance (p : ℝ) (T : Finset I) :
    (∑ j, (hit S j-p) * balance A j T) =
      ∑ i, bias (weight A i) S p * sign i T := by
  simp only [balance, bias, weight, mul_sum, sum_mul, mul_assoc]
  rw [sum_comm]

include hne in
/-- Sum (3) over columns, retaining the term from the centered indicators. -/
lemma edge_budget (p : ℝ) :
    energy A S * (∑ j, exp (edge (value A) S j)) +
      (∑ T, (∑ i, bias (weight A i) S p * sign i T) * ‖state A S T‖^2) ≤
      (1-p)*(∑ j, mass (create A j (state A S))) + p*(∑ j, mass (remove A j (state A S))) := by
  let v := state A S
  have e (j : I) :
      energy A S * exp (edge (value A) S j) +
        (hit S j-p) * (∑ T, balance A j T * ‖v T‖^2) ≤
      (1-p) * mass (create A j v) + p * mass (remove A j v) := by
    refine (add_le_add_left (edge_ratio_le A hne S j) _).trans_eq ?_
    dsimp only [v]
    rw [reverse_mass]
    unfold hit
    split <;> ring
  have h := sum_le_sum (s := univ) fun j _ => e j
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at h
  refine le_trans (le_of_eq ?_) h
  congr 1
  conv_rhs => simp only [mul_sum]; rw [sum_comm]
  exact sum_congr rfl fun T _ => by simp only [← mul_assoc, ← sum_mul, sum_centered_balance, v]

end

/-! ## 5. Differentiating an average over random subsets -/
section
omit [Fintype I]

def prob (D S : Finset I) (p : ℝ) := p^S.card * (1-p)^(D.card-S.card)

/-- Expectation over subsets of D, including each element independently with probability p. -/
def avg (D : Finset I) (p : ℝ) (f : Finset I → ℝ) := ∑ S ∈ D.powerset, prob D S p * f S

variable (D : Finset I) (p : ℝ) (f g : Finset I → ℝ)

lemma avg_mono (hp : p ∈ Set.Icc (0 : ℝ) 1) (e : ∀ S, f S ≤ g S) :
    avg D p f ≤ avg D p g := by
  have a := hp.1
  have b := sub_nonneg.mpr hp.2
  exact sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (e S) (by unfold prob; positivity)

lemma avg_add : avg D p (fun S => f S + g S) = avg D p f + avg D p g := by
  simp only [avg, mul_add, sum_add_distrib]

lemma avg_sub : avg D p (fun S => f S - g S) = avg D p f - avg D p g := by
  simp only [avg, mul_sub, sum_sub_distrib]

lemma avg_mul (a : ℝ) : avg D p (fun S => a * f S) = a * avg D p f := by
  simp only [avg, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

@[simp] lemma avg_empty : avg ∅ p f = f ∅ := by simp [avg, prob]

variable [DecidableEq I]

lemma avg_insert {j : I} (h : j ∉ D) :
    avg (insert j D) p f = (1-p) * avg D p f + p * avg D p (fun S => f (insert j S)) := by
  simp only [avg, sum_powerset_insert h, mul_sum]
  congr 1 <;> refine sum_congr rfl fun S hS => ?_
  · have e := card_le_card (mem_powerset.mp hS)
    rw [prob, prob, card_insert_of_notMem h,
      show D.card + 1 - S.card = D.card - S.card + 1 by omega, pow_succ]
    ring
  · have e : j ∉ S := fun hj => h (mem_powerset.mp hS hj)
    rw [prob, prob, card_insert_of_notMem h, card_insert_of_notMem e,
      Nat.succ_sub_succ_eq_sub, pow_succ]
    ring

@[simp] lemma avg_const (r : ℝ) : avg D p (fun _ => r) = r := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert j D hj ih => rw [avg_insert _ _ _ hj, ih]; ring

lemma avg_zero : avg D 0 f = f ∅ := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert j D hj ih => simp [avg_insert _ _ _ hj, ih]

lemma avg_one : avg D 1 f = f D := by
  induction D using Finset.induction_on generalizing f with
  | empty => simp
  | @insert j D hj ih => simp [avg_insert _ _ _ hj, ih]

def slope (D : Finset I) (f : Finset I → ℝ) (S : Finset I) := ∑ j ∈ D, edge f S j

private lemma slope_insert {j : I} (hj : j ∉ D) :
    avg (insert j D) p (slope (insert j D) f) =
      -avg D p f + (1-p)*avg D p (slope D f) +
      (avg D p (fun S => f (insert j S)) + p*avg D p (slope D fun S => f (insert j S))) := by
  -- The new coordinate contributes the same difference on both halves of the cube.
  have jump : avg D p (fun S => edge f S j) =
      avg D p (fun S => f (insert j S)) - avg D p f := by
    rw [← avg_sub]
    refine sum_congr rfl fun S hS => ?_
    have h : j ∉ S := fun t => hj (mem_powerset.mp hS t)
    simp only [edge, erase_eq_of_notMem h]
  have added (S : Finset I) :
      slope D f (insert j S) = slope D (fun T => f (insert j T)) S := by
    refine sum_congr rfl fun i hi => ?_
    have h : j ≠ i := fun e => hj (e.symm ▸ hi)
    rw [edge, edge, insert_comm i j, erase_insert_of_ne h]
  have split : slope (insert j D) f = fun S => edge f S j + slope D f S :=
    funext fun _ => sum_insert hj
  have same (S : Finset I) : edge f (insert j S) j = edge f S j := by simp [edge]
  simp only [avg_insert _ _ _ hj, split, added, same, avg_add, jump]
  ring

/-- Differentiating a product measure gives one difference for each coordinate. -/
theorem derivative :
    HasDerivAt (fun r => avg D r f) (avg D p (slope D f)) p := by
  induction D using Finset.induction_on generalizing f with
  | empty => simpa [slope] using hasDerivAt_const p (f ∅)
  | @insert j D hj ih =>
    simp_rw [avg_insert _ _ f hj]
    rw [slope_insert _ _ _ hj]
    simpa only [one_mul, neg_mul] using!
      ((((hasDerivAt_id' p).const_sub 1).mul (ih f)).add
        ((hasDerivAt_id' p).mul (ih (fun S => f (insert j S)))))

end

/-! ## 6. The derivative of the row weights -/
section
variable [DecidableEq I]

omit [Fintype I] in
lemma tilt_state (w : I → ℝ) (S T : Finset I) :
    state (tilt A w) S T = (∏ i ∈ T, (√(w i) : ℂ)) * state A S T := by
  unfold state
  rw [mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  simp only [tilt, Matrix.of_apply, prod_mul_distrib]
  rw [← Finset.prod_coe_sort T, σ.prod_comp (fun i : T => (√(w i) : ℂ))]

omit [Fintype I] in
lemma tilt_energy_term (w : I → ℝ) (hw : ∀ i, 0 < w i) (S T : Finset I) :
    ‖state (tilt A w) S T‖^2 = (∏ i ∈ T, w i) * ‖state A S T‖^2 := by
  rw [tilt_state, norm_mul, mul_pow, norm_prod, ← prod_pow]
  simp [Real.sq_sqrt (hw _).le]

lemma tilt_top (w : I → ℝ) (hw : ∀ i, 0 < w i) :
    ‖(tilt A w).permanent‖^2 = (∏ i, w i) * ‖A.permanent‖^2 := by
  simpa only [state_top] using tilt_energy_term A w hw univ univ

lemma tilt_ne (hne : A.permanent ≠ 0) (w : I → ℝ) (hw : ∀ i, 0 < w i) :
    (tilt A w).permanent ≠ 0 := by
  have t : 0 < ∏ i, w i := prod_pos fun i _ => hw i
  have e : 0 < ‖(tilt A w).permanent‖^2 := by rw [tilt_top A w hw]; positivity
  exact fun h => by simp [h] at e

/-- Subtracting half the total log weight gives exponents ±1/2 on the
squared coordinates of the vector of minors. -/
def centered (w : I → ℝ) (S : Finset I) :=
  value (tilt A w) S - (∑ i, log (w i))/2

def drift (g : I → ℝ) (S : Finset I) :=
  (∑ T, (∑ i, -(g i/2) * sign i T) * ‖state A S T‖^2) / energy A S

lemma endpoints (hne : A.permanent ≠ 0) (w : I → ℝ) (hw : ∀ i, 0 < w i) :
    centered A w univ - centered A w ∅ = log (‖A.permanent‖^2) + ∑ i, log (w i) := by
  have t : 0 < ∏ i, w i := prod_pos fun i _ => hw i
  rw [centered, centered, value, value, energy_empty, log_one, energy_top, tilt_top A w hw,
    log_mul t.ne' (by positivity), log_prod (fun i _ => (hw i).ne')]
  ring

variable {w : ℝ → I → ℝ} {p : ℝ} {g : I → ℝ}
    (hw : ∀ r i, 0 < w r i) (dw : ∀ i, HasDerivAt (fun r => w r i) (w p i * g i) p)

include hw dw in
private lemma energy_deriv (S : Finset I) :
    HasDerivAt (fun r => energy (tilt A (w r)) S)
      (∑ T, (∑ i ∈ T, g i) * ‖state (tilt A (w p)) S T‖^2) p := by
  unfold energy mass
  simp_rw [tilt_energy_term A _ (hw _)]
  refine HasDerivAt.fun_sum (A := fun T r => (∏ i ∈ T, w r i)*‖state A S T‖^2) fun T _ => ?_
  have h := HasDerivAt.fun_finsetProd (u := T) (f := fun i r => w r i) fun i _ => dw i
  refine (h.mul_const _).congr_deriv ?_
  rw [← mul_assoc]
  congr 1
  rw [sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [smul_eq_mul, ← mul_assoc, prod_erase_mul _ _ hi, mul_comm]

include hw dw in
private lemma centered_deriv (hne : A.permanent ≠ 0) (S : Finset I) :
    HasDerivAt (fun r => centered A (w r) S) (drift (tilt A (w p)) g S) p := by
  have e := (energy_pos _ (tilt_ne A hne (w p) (hw p)) S).ne'
  have l (i : I) : HasDerivAt (fun r => log (w r i)) (g i) p :=
    ((dw i).log (hw p i).ne').congr_deriv (mul_div_cancel_left₀ _ (hw p i).ne')
  have t := HasDerivAt.fun_sum (u := univ) (A := fun i r => log (w r i)) fun i _ => l i
  refine (((energy_deriv A hw dw S).log e).sub (t.div_const 2)).congr_deriv ?_
  rw [drift, eq_div_iff e, sub_mul, div_mul_cancel₀ _ e]
  rw [energy, mass, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun T _ => ?_
  rw [← sub_mul]
  congr 1
  rw [← show (∑ i, if i ∈ T then g i else 0) = ∑ i ∈ T, g i by simp,
    sum_div, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by by_cases h : i ∈ T <;> simp [sign, h]; ring

omit [Fintype I] in
lemma moving_avg (D : Finset I) (f : ℝ → Finset I → ℝ) {v : Finset I → ℝ}
    (h : ∀ S, HasDerivAt (fun r => f r S) (v S) p) :
    HasDerivAt (fun r => avg D r (f r))
      (avg D p (fun S => slope D (f p) S + v S)) p := by
  have d : HasDerivAt (fun r => avg D r (fun S => f r S - f p S)) (avg D p v) p := by
    unfold avg
    refine HasDerivAt.fun_sum (A := fun S r => prob D S r * (f r S - f p S)) fun S _ => ?_
    have g : DifferentiableAt ℝ (prob D S) p := by unfold prob; fun_prop
    exact (g.hasDerivAt.fun_mul ((h S).sub_const (f p S))).congr_deriv (by simp)
  have t := (derivative D p (f p)).fun_add d
  simpa only [avg_add, avg_sub, add_sub_cancel] using t

include hw dw in
lemma tilt_deriv (hne : A.permanent ≠ 0) :
    HasDerivAt (fun r => avg univ r (centered A (w r)))
      (avg univ p (fun S => slope univ (value (tilt A (w p))) S + drift (tilt A (w p)) g S)) p := by
  refine (moving_avg univ (fun r => centered A (w r)) (centered_deriv A hw dw hne)).congr_deriv ?_
  simp [slope, edge, centered]

end

/-! ## 7. Bounding the derivative of the expected log norm -/
section
variable [DecidableEq I]
    (hc : Contracts A) (hne : A.permanent ≠ 0)
    (w g : I → ℝ) (hw : ∀ i, 0 < w i) (S : Finset I) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)

/-- Row contribution to the ratio bound plus the derivative of the weights. -/
def expense (p : ℝ) (T : Finset I) (i : I) :=
  w i/2 + (w i*((1-2*p)/2 - bias (weight A i) S p) - g i/2)*sign i T

include hw in
private lemma row_terms_eq_expense (p : ℝ) (T : Finset I) (i : I) :
    (1-p)*(if i ∉ T then w i else 0) + p*(if i ∈ T then w i else 0) -
      bias (weight (tilt A w) i) S p * sign i T + -(g i/2)*sign i T =
    expense A w g S p T i := by
  have b : bias (weight (tilt A w) i) S p = w i * bias (weight A i) S p := by
    unfold bias weight
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by rw [tilt_sq A w (fun k => (hw k).le)]; ring
  rw [b, expense]
  by_cases h : i ∈ T <;> simp [sign, h] <;> ring

include hc hne hw hp in
theorem weighted_edges {t : ℝ} (ht : 0 < t) (b : I → ℝ)
    (bound : ∀ T i, expense A w g S p T i ≤ b i) :
    slope univ (value (tilt A w)) S + drift (tilt A w) (fun i => t*g i) S ≤
      ∑ i, (t*b i - (1 + log t)) := by
  let B := tilt A w
  let v := state B S
  have h := tilt_ne A hne w hw
  have pos := energy_pos B h S
  have hw' (i : I) := (hw i).le
  have u := (edge_budget B h S p).trans (add_le_add
    (mul_le_mul_of_nonneg_left (create_tilt A w hc hw' v) (sub_nonneg.mpr hp.2))
    (mul_le_mul_of_nonneg_left (remove_tilt A w hc hw' v) hp.1))
  -- Combine the ratios with the derivative of the row weights at fixed S.
  have ratios : (∑ j, exp (edge (value B) S j)) + drift B g S ≤ ∑ i, b i := by
    apply le_of_mul_le_mul_left _ pos
    rw [mul_add, drift, mul_div_cancel₀ _ pos.ne']
    refine (add_le_add_left (le_sub_iff_add_le.mpr u) _).trans ?_
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib, ← sum_add_distrib,
      energy, mass, sum_mul]
    refine sum_le_sum fun T _ => ?_
    rw [← mul_assoc, ← mul_assoc, ← add_mul, ← sub_mul, ← add_mul, mul_comm (‖state B S T‖^2)]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_le_sum fun i _ => (row_terms_eq_expense A w g hw S p T i).le.trans (bound T i)
  -- Apply log r ≤ t*r - (1 + log t) to each column ratio r.
  have tangent := sum_le_sum (s := univ) fun j _ => add_one_le_exp (log t + edge (value B) S j)
  simp only [exp_add, exp_log ht, sum_add_distrib, ← mul_sum] at tangent
  have scaled : drift B (fun i => t*g i) S = t * drift B g S := by
    simp only [drift, ← mul_div_assoc, mul_sum, mul_neg, ← mul_assoc]
  rw [scaled, slope, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  linarith only [tangent, mul_le_mul_of_nonneg_left ratios ht.le]

end

/-! ## 8. Integrating the derivative bound -/
section
lemma comparison {f F g : ℝ → ℝ} (d : ∀ p ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (F p) p)
    (c : Continuous g) (h : ∀ p ∈ Set.Icc (0 : ℝ) 1, F p ≤ g p) :
    f 1 - f 0 ≤ ∫ p in (0 : ℝ)..1, g p :=
  sub_le_integral_of_hasDeriv_right_of_le (g' := F) zero_le_one
    (fun p hp => (d p hp).continuousAt.continuousWithinAt)
    (fun p hp => (d p (Set.Ioo_subset_Icc_self hp)).hasDerivWithinAt)
    c.integrableOn_Icc (fun p hp => h p (Set.Ioo_subset_Icc_self hp))

variable [DecidableEq I]

/-- Integrated bound with row weights w and logarithmic derivatives t*g.
In the proof below the tangent parameter t is identically one. -/
theorem path_bound (hc : Contracts A) (hne : A.permanent ≠ 0)
    (t : ℝ → ℝ) (ht : ∀ p ∈ Set.Icc (0 : ℝ) 1, 0 < t p)
    (w g : ℝ → I → ℝ) (hw : ∀ p i, 0 < w p i) (endpts : w 1 = w 0)
    (dw : ∀ p ∈ Set.Icc (0 : ℝ) 1, ∀ i, HasDerivAt (fun r => w r i) (w p i*(t p*g p i)) p)
    (b : ℝ → Finset I → I → ℝ) (F : I → ℝ → ℝ)
    (hb : ∀ p ∈ Set.Icc (0 : ℝ) 1, ∀ S T i, expense A (w p) (g p) S p T i ≤ b p S i)
    (c : ∀ i, Continuous (F i))
    (e : ∀ p ∈ Set.Icc (0 : ℝ) 1, ∀ i,
      avg univ p (fun S => t p * b p S i - (1 + log (t p))) ≤ F i p) :
    log (‖A.permanent‖^2) ≤ ∑ i, ((∫ p in (0 : ℝ)..1, F i p) - log (w 0 i)) := by
  have h := comparison (fun p hp => tilt_deriv A hw (dw p hp) hne)
    (continuous_finsetSum univ fun i _ => c i) (by
      intro p hp
      refine (avg_mono univ p _ _ hp
        (fun S => weighted_edges A hc hne _ _ (hw p) S hp (ht p hp) (b p S) (hb p hp S))).trans ?_
      -- Exchange the average over column sets with the sum over rows.
      simp only [avg, mul_sum]
      rw [sum_comm]
      exact sum_le_sum fun i _ => e p hp i)
  rw [avg_zero, avg_one, endpts, endpoints A hne _ (hw 0),
    integral_finsetSum (fun i _ => (c i).intervalIntegrable _ _)] at h
  rw [sum_sub_distrib]
  exact le_sub_iff_add_le.mpr h

end

/-! ## 9. Moments of a weighted sum of independent, centered signs

The draw has mean x. Each sign has mean u = 1 - 2p and s k is the kth power sum
of the coefficients. The κ terms below are the cumulants in the paper.
We verify the moment formulas by conditioning on one sign at a time. -/
namespace Spin
omit [Fintype I]
variable [DecidableEq I]

def draw (p x : ℝ) (a : I → ℝ) (D S : Finset I) :=
  x + ∑ j ∈ D, a j * (2*(p-hit S j))

def powers (a : I → ℝ) (D : Finset I) (k : ℕ) := ∑ j ∈ D, a j ^ k

def second (x u : ℝ) (s : ℕ → ℝ) := x^2 + (1-u^2)*s 2

def fourth (x u : ℝ) (s : ℕ → ℝ) :=
  let v := 1-u^2
  x^4 + 6*x^2*v*s 2 - 8*x*u*v*s 3 + 3*(v*s 2)^2 + (6*u^2-2)*v*s 4

def sixth (x u : ℝ) (s : ℕ → ℝ) :=
  let v := 1-u^2
  let κ₂ := v*s 2
  let κ₃ := -2*u*v*s 3
  let κ₄ := (6*u^2-2)*v*s 4
  let κ₅ := (16*u-24*u^3)*v*s 5
  let κ₆ := (120*u^4-120*u^2+16)*v*s 6
  x^6 + 15*x^4*κ₂ + 20*x^3*κ₃ + 15*x^2*(3*κ₂^2+κ₄) +
    6*x*(10*κ₂*κ₃+κ₅) + 15*κ₂^3 + 10*κ₃^2 + 15*κ₂*κ₄ + κ₆

variable (p x : ℝ) (a : I → ℝ) (D : Finset I)

/-- To verify an nth moment formula, check the empty sum and condition on one more sign. -/
private lemma moment_of_insert (n : ℕ) (M : ℝ → (ℕ → ℝ) → ℝ)
    (base : ∀ y, M y (fun _ => 0) = y^n)
    (step : ∀ (y t : ℝ) (s : ℕ → ℝ), M y (fun k => t^k + s k) =
      (1-p) * M (y + 2*t*p) s + p * M (y + 2*t*(p-1)) s) :
    avg D p (fun S => draw p x a D S ^ n) = M x (powers a D) := by
  induction D using Finset.induction_on generalizing x with
  | empty =>
    have z : powers a ∅ = fun _ => 0 := by funext; simp [powers]
    simp [z, base, draw]
  | @insert j D hj ih =>
    have eq : powers a (insert j D) = fun k => a j ^ k + powers a D k := by
      funext k; rw [powers, sum_insert hj]; rfl
    have rest (S : Finset I) :
        (∑ i ∈ D, a i * (2*(p-hit (insert j S) i))) =
        ∑ i ∈ D, a i * (2*(p-hit S i)) := by
      refine sum_congr rfl fun i hi => ?_
      have e : i ≠ j := fun h => hj (h ▸ hi)
      simp [hit, e]
    rw [avg_insert _ _ _ hj, eq, step, ← ih, ← ih]
    simp only [← avg_mul, ← avg_add]
    refine sum_congr rfl fun S hS => ?_
    have h : j ∉ S := fun t => hj (mem_powerset.mp hS t)
    dsimp only [draw]
    rw [sum_insert hj, sum_insert hj, rest, show hit S j = 0 from ite_eq_right h,
      show hit (insert j S) j = 1 from ite_eq_left (mem_insert_self _ _)]
    ring

lemma moment_two : avg D p (fun S => draw p x a D S ^ 2) = second x (1-2*p) (powers a D) := by
  refine moment_of_insert p x a D 2 (second · (1-2*p)) (by simp [second]) ?_
  intro y t s
  dsimp [second]
  ring

lemma moment_four : avg D p (fun S => draw p x a D S ^ 4) = fourth x (1-2*p) (powers a D) := by
  refine moment_of_insert p x a D 4 (fourth · (1-2*p)) (by simp [fourth]) ?_
  intro y t s
  dsimp [fourth]
  ring

lemma moment_six : avg D p (fun S => draw p x a D S ^ 6) = sixth x (1-2*p) (powers a D) := by
  refine moment_of_insert p x a D 6 (sixth · (1-2*p)) (by simp [sixth]) ?_
  intro y t s
  dsimp [sixth]
  ring

def meanAbs (p : ℝ) := avg D p (fun S => |draw p (1-2*p) a D S|)

lemma meanAbs_le_one (v : powers a D 2 ≤ 1) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    meanAbs a D p ≤ 1 := by
  let x := 1-2*p
  have b (S : Finset I) : 2*|draw p x a D S| ≤ draw p x a D S ^ 2 + 1 := by
    nlinarith only [sq_nonneg (|draw p x a D S|-1), sq_abs (draw p x a D S)]
  have g := avg_mono D p _ _ hp b
  rw [avg_mul, avg_add, avg_const, moment_two, second] at g
  change 2 * meanAbs a D p ≤ x^2 + (1-x^2)*powers a D 2 + 1 at g
  have h : 0 ≤ 1-x^2 := by unfold x; nlinarith [hp.1, hp.2]
  linarith only [g, mul_le_mul_of_nonneg_left v h]

end Spin

open Spin

section
omit [Fintype I]

/-! ## 10. The gain over the second moment bound

The polynomial below bounds 108(1 - |y|) from below, with equality at
|y| = 1 and 2. Its expectation depends only on the three moments above. -/

private lemma gap_minorant (y : ℝ) :
    64 - 75*y^2 + 12*y^4 - y^6 ≤ 108*(1-|y|) := by
  have h : 0 ≤ (|y|-1)^2 * (|y|-2)^2 * (|y|^2 + 6*|y| + 11) := by positivity
  have e : 108*(1-|y|) - (64 - 75*|y|^2 + 12*|y|^4 - |y|^6) =
      (|y|-1)^2 * (|y|-2)^2 * (|y|^2 + 6*|y| + 11) := by ring
  rw [← e, Even.pow_abs (by decide : Even 6), Even.pow_abs (by decide : Even 4), sq_abs] at h
  exact sub_nonneg.mp h

private def gapPoly (s : ℕ → ℝ) (p : ℝ) :=
  let u := 1-2*p
  (64 - 75*second u u s + 12*fourth u u s - sixth u u s)/108

private lemma gapPoly_le [DecidableEq I] (a : I → ℝ) (D : Finset I)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) : gapPoly (powers a D) p ≤ 1 - meanAbs a D p := by
  have h := avg_mono D p _ _ hp fun S => gap_minorant (draw p (1-2*p) a D S)
  rw [avg_sub, avg_add, avg_sub, avg_const, avg_mul, avg_mul, moment_two,
    moment_four, moment_six, avg_mul, avg_sub, avg_const] at h
  exact (div_le_iff₀' (by norm_num : (0 : ℝ) < 108)).mpr h

private lemma gapPoly_continuous (s : ℕ → ℝ) : Continuous (gapPoly s) := by
  unfold gapPoly second fourth sixth
  fun_prop

/-- Integrate a cubic in 4p(1-p) by taking a primitive in 2p-1. -/
private lemma cubic_integral (f : ℝ → ℝ) (A B C D : ℝ)
    (e : ∀ p, f p = A + B*(4*p*(1-p)) + C*(4*p*(1-p))^2 + D*(4*p*(1-p))^3) :
    (∫ p in (0 : ℝ)..1, f p) = A + B*(2/3) + C*(8/15) + D*(16/35) := by
  let H (p : ℝ) := (A+B+C+D)/2*(2*p-1) - (B+2*C+3*D)/6*(2*p-1)^3 +
    (C+3*D)/10*(2*p-1)^5 - D/14*(2*p-1)^7
  have d (p : ℝ) : HasDerivAt H (f p) p := by
    have t := ((hasDerivAt_id' p).const_mul 2).sub_const 1
    refine ((((t.const_mul ((A+B+C+D)/2)).fun_sub ((t.pow 3).const_mul ((B+2*C+3*D)/6))).fun_add
      ((t.pow 5).const_mul ((C+3*D)/10))).fun_sub ((t.pow 7).const_mul (D/14))).congr_deriv ?_
    rw [e]
    ring
  have c : Continuous f := by rw [funext e]; fun_prop
  rw [integral_eq_sub_of_hasDerivAt (fun p _ => d p) (c.intervalIntegrable _ _)]
  unfold H
  ring

private lemma integral_gapPoly (s : ℕ → ℝ) :
    (∫ p in (0 : ℝ)..1, gapPoly s p) =
      (2*(117 - 18*s 3 + 21*s 4 - 40*s 3^2 - 60*s 5 - 20*s 6) +
       3*(1-s 2)*(283 - 78*s 2 + 60*s 2^2 - 80*(s 3+s 4)))/2835 := by
  let b := 54 - 18*s 2 - 56*s 3 - 12*s 4 + 48*s 5 - 16*s 6
  let c := 9 - 42*s 2 - 9*s 2^2 + (16+120*s 2)*s 3 - 40*s 3^2 +
    (78-60*s 2)*s 4 - 192*s 5 + 120*s 6
  let d := 1 - 15*s 2 + 45*s 2^2 - 15*s 2^3 + 40*s 3^2 +
    (40-120*s 2)*s 3 + (90*s 2-90)*s 4 + 144*s 5 - 120*s 6
  rw [cubic_integral _ 0 (b/108) (c/108) (d/108) (by
    intro p
    dsimp only [gapPoly, second, fourth, sixth, b, c, d]
    ring)]
  dsimp only [b, c, d]
  ring

/-- The last term in `integral_gapPoly` is nonnegative when the sum of
squared coefficients is below one. This avoids adding extra signs to
fill out the variance as in the paper. -/
private lemma integral_gapPoly_ge (a : I → ℝ) (D : Finset I) {m : ℝ}
    (hm : 0 ≤ m) (hi : m ≤ 1) (ha : ∀ j, 0 ≤ a j ∧ a j ≤ m) (v : powers a D 2 ≤ 1) :
    (2/25)*(1-m^2) ≤ ∫ p in (0 : ℝ)..1, gapPoly (powers a D) p := by
  let s := powers a D
  have cs : s 3^2 ≤ s 4 := by
    have h := sum_mul_sq_le_sq_mul_sq D a (fun j => a j ^ 2)
    simp_rw [← pow_succ' (a _) 2, ← pow_mul (a _) 2 2] at h
    exact h.trans (mul_le_of_le_one_left (sum_nonneg fun j _ => pow_nonneg (ha j).1 _) v)
  have pw (k : ℕ) : s (k+2) ≤ m^k := by
    refine le_trans ?_ (mul_le_of_le_one_right (pow_nonneg hm k) v)
    unfold s powers
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (ha j).1 (ha j).2 _) (sq_nonneg _)
  have s3 : s 3 ≤ m := by simpa using pw 1
  have s4 : s 4 ≤ m^2 := pw 2
  have s5 : s 5 ≤ m^3 := pw 3
  have s6 : s 6 ≤ m^4 := pw 4
  have m2 : m^2 ≤ 1 := pow_le_one₀ hm hi
  have spare : 0 ≤ (1-s 2)*(283 - 78*s 2 + 60*s 2^2 - 80*(s 3+s 4)) :=
    mul_nonneg (sub_nonneg.mpr v) (by
      change s 2 ≤ 1 at v
      linarith only [v, sq_nonneg (s 2), s3, s4, hi, m2])
  have u : 114*(1-m^2) ≤ 117 - 18*m - 19*m^2 - 60*m^3 - 20*m^4 := by
    have k : 0 ≤ 3-15*m+80*m^2+20*m^3 := by
      linarith only [sq_nonneg (32*m-3), pow_nonneg hm 3]
    linarith only [mul_nonneg (sub_nonneg.mpr hi) k]
  rw [integral_gapPoly, show powers a D = s from rfl]
  linarith only [cs, s3, s4, s5, s6, u, spare, m2]

private lemma meanAbs_continuous [DecidableEq I] (a : I → ℝ) (D : Finset I) :
    Continuous (meanAbs a D) := by unfold meanAbs avg prob draw; fun_prop

/-- Lemma 1. The average gap in the absolute first moment. -/
theorem averaged_signs [DecidableEq I] (a : I → ℝ) (D : Finset I) {m : ℝ}
    (hm : 0 ≤ m) (hi : m ≤ 1) (ha : ∀ j, 0 ≤ a j ∧ a j ≤ m) (v : powers a D 2 ≤ 1) :
    (2/25)*(1-m^2) ≤ ∫ p in (0 : ℝ)..1, (1 - meanAbs a D p) := by
  refine (integral_gapPoly_ge a D hm hi ha v).trans (integral_mono_on zero_le_one
    ((gapPoly_continuous _).intervalIntegrable _ _)
    ((continuous_const.sub (meanAbs_continuous a D)).intervalIntegrable _ _) ?_)
  exact fun _ hp => gapPoly_le a D hp

end

variable [DecidableEq I]

/-! ## 11. The row weights and their integrals

Write d = 1-m for the deficit of one row and R = 1-d(1/5+p(1-p)).
For the Jensen step in (5), use the tangent to 1/y at y = 1-19d/100.
It bounds both 1/R and the integrand in the endpoint term -log R(0). -/

private def R (d p : ℝ) := 1 - d*(1/5 + p*(1-p))
private def scale (d : ℝ) := (1 - 19*d/100)⁻¹

private lemma R_pos {d : ℝ} (lo : 0 ≤ d) (hi : d ≤ 1) (p : ℝ) : 0 < R d p := by
  unfold R
  nlinarith only [hi, mul_nonneg lo (sq_nonneg (p-1/2))]

private lemma scale_pos {d : ℝ} (hi : d ≤ 1) : 0 < scale d :=
  inv_pos.mpr (by linarith)

private lemma scale_id {d : ℝ} (hi : d ≤ 1) :
    scale d * (1 - 19*d/100) = 1 := inv_mul_cancel₀ (by linarith)

private def baseCost (d p : ℝ) :=
  -d*(3/10 - p*(1-p)) * (2*scale d - scale d^2*R d p)

private lemma baseCost_continuous (d : ℝ) : Continuous (baseCost d) := by
  unfold baseCost R
  fun_prop

/-- The reciprocal lies above its tangent at 1/b when b is positive. -/
private lemma inv_tangent (b : ℝ) {x : ℝ} (hx : 0 < x) :
    2*b - b^2*x ≤ x⁻¹ := by
  apply le_of_mul_le_mul_right _ hx
  rw [inv_mul_cancel₀ hx.ne']
  linarith only [sq_nonneg (1-b*x)]

/-- Integrate the same supporting line from r to 1 for the endpoint term. -/
private lemma log_tangent {r : ℝ} (hr : 0 < r) (hi : r ≤ 1) (b : ℝ) :
    log r ≤ (r-1)*(2*b - b^2*(1+r)/2) := by
  let f (x : ℝ) := log x - 2*b*x + b^2/2*x^2
  have df (x : ℝ) (hx : 0 < x) : HasDerivAt f (x⁻¹ - (2*b - b^2*x)) x := by
    have d := hasDerivAt_id' x
    refine (((Real.hasDerivAt_log hx.ne').sub (d.const_mul (2*b))).add
      ((d.pow 2).const_mul (b^2/2))).congr_deriv ?_
    ring
  have mono : MonotoneOn f (Set.Ioi 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi _)
      (fun x hx => (df x hx).continuousAt.continuousWithinAt)
      (fun x hx => (df x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx => sub_nonneg.mpr (inv_tangent b (interior_subset hx)))
  have h := mono hr (Set.mem_Ioi.mpr zero_lt_one) hi
  simp only [f, log_one] at h
  linarith only [h]

private lemma integral_baseCost_le {d : ℝ} (lo : 0 ≤ d) (hi : d ≤ 1) :
    (∫ p in (0 : ℝ)..1, baseCost d p) - log (R d 0)⁻¹ ≤ -d*scale d/3 := by
  let b := scale d
  let h := 2*b - b^2*(1-d/5)
  have t := log_tangent (R_pos lo hi 0) (by unfold R; linarith) b
  rw [cubic_integral _ (-d*(3/10)*h) (d/4*(h - 3/10*b^2*d)) (b^2*d^2/16) 0
    (by intro p; unfold baseCost R h b; ring), log_inv]
  unfold R b at t
  unfold R h b
  linarith only [t, congrArg (fun z => d * scale d * z) (scale_id hi)]

private lemma le_baseCost {d p : ℝ} (lo : 0 ≤ d) (hi : d ≤ 1) :
    -d*(3/10 - p*(1-p))*(R d p)⁻¹ ≤ baseCost d p := by
  exact mul_le_mul_of_nonpos_left (inv_tangent (scale d) (R_pos lo hi p))
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr lo) (by nlinarith [sq_nonneg (p-1/2)]))

/-- Upper bound for one row's contribution to F′, with μ p = Eₚ|Y|. -/
private def rowCost (m : ℝ) (μ : ℝ → ℝ) (p : ℝ) :=
  baseCost (1-m) p - (m/2*scale (1-m))*(1-μ p)

private lemma rowCost_continuous {m : ℝ} {μ : ℝ → ℝ} (h : Continuous μ) :
    Continuous (rowCost m μ) :=
  (baseCost_continuous _).sub (continuous_const.mul (continuous_const.sub h))

private lemma le_rowCost {m p : ℝ} {μ : ℝ → ℝ} (hm : 0 ≤ m) (hi : m ≤ 1)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hμ : μ p ≤ 1) :
    (R (1-m) p)⁻¹ * (1 + m * μ p)/2 - 1 ≤ rowCost m μ p := by
  let d := 1-m
  have lo : 0 ≤ d := sub_nonneg.mpr hi
  have up : d ≤ 1 := sub_le_self 1 hm
  have r := R_pos lo up p
  have a : scale d ≤ (R d p)⁻¹ := by
    apply inv_anti₀ r
    unfold R
    linarith only [lo, mul_nonneg lo (mul_nonneg hp.1 (sub_nonneg.mpr hp.2))]
  have t := mul_le_mul_of_nonneg_left a (mul_nonneg hm (sub_nonneg.mpr hμ))
  have h : (R d p)⁻¹ * (1-d*(1/5+p*(1-p))) = 1 := inv_mul_cancel₀ r.ne'
  have v := le_baseCost (p := p) lo up
  change (R d p)⁻¹ * (1 + m * μ p)/2 - 1 ≤ baseCost d p - m/2*scale d*(1-μ p)
  unfold d at *
  linarith only [v, t, h]

private lemma integral_rowCost_le {m k : ℝ} {μ : ℝ → ℝ} (hm : 0 ≤ m) (hi : m ≤ 1)
    (c : Continuous μ) (h : (2/25)*(1-k^2) ≤ ∫ p in (0 : ℝ)..1, (1-μ p)) :
    (∫ p in (0 : ℝ)..1, rowCost m μ p) - log (R (1-m) 0)⁻¹ ≤
      -2*scale (1-m)*((1-m)/6 + m*(1-k^2)/50) := by
  have up := sub_le_self 1 hm
  have e := mul_le_mul_of_nonneg_left h (mul_nonneg hm (scale_pos up).le)
  unfold rowCost
  rw [integral_sub ((baseCost_continuous _).intervalIntegrable _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), integral_const_mul]
  linarith only [e, integral_baseCost_le (sub_nonneg.mpr hi) up]

/-! ## 12. Applying the estimates to the squared entries of each row -/

omit [DecidableEq I] in
private lemma normalize_row (a : I → ℝ) {m k : ℝ} (hm : 0 ≤ m) (hk : 0 ≤ k)
    (ha : ∀ j, 0 ≤ a j ∧ a j ≤ m*k) (h : ∑ j, a j^2 ≤ m^2) :
    let b := fun j => a j / m
    (∀ j, m*b j = a j) ∧ (∀ j, 0 ≤ b j ∧ b j ≤ k) ∧ powers b univ 2 ≤ 1 := by
  rcases hm.eq_or_lt with rfl | hpos
  · have e (j : I) : a j = 0 := (le_antisymm (by simpa using (ha j).2) (ha j).1)
    simp [e, powers, hk]
  refine ⟨fun j => mul_div_cancel₀ _ hpos.ne',
    fun j => ⟨div_nonneg (ha j).1 hm, (div_le_iff₀' hpos).mpr (ha j).2⟩, ?_⟩
  simp only [powers, div_pow, ← sum_div]
  exact (div_le_one (by positivity)).mpr h

/-- The absolute first moment of the shifted row sum is m times E|Y|. -/
lemma Spin.avg_abs_bias (a b : I → ℝ) {m : ℝ} (hm : 0 ≤ m) (e : ∀ j, m*a j = b j) (p : ℝ) :
    avg univ p (fun S => |m*(1-2*p) - 2*bias b S p|) = m * meanAbs a univ p := by
  have scaled (S : Finset I) :
      m*(1-2*p) - 2*bias b S p = m * draw p (1-2*p) a univ S := by
    rw [bias, draw, mul_add, mul_sum, mul_sum, sub_eq_add_neg, ← sum_neg_distrib]
    exact congrArg (m*(1-2*p) + ·) (sum_congr rfl fun j _ => by rw [← e j]; ring)
  simp only [scaled, abs_mul, abs_of_nonneg hm, avg_mul, meanAbs]

/-- Bound each row using a scale m and a cap k on its normalized coefficients.
Theorem 1 takes both to be the largest entry in modulus. -/
theorem scaled_minors (hc : Contracts A) (m k : I → ℝ)
    (hm : ∀ i, m i ∈ Set.Icc (0 : ℝ) 1) (hk : ∀ i, k i ∈ Set.Icc (0 : ℝ) 1)
    (cap : ∀ i j, weight A i j ≤ m i*k i) (v : ∀ i, ∑ j, weight A i j ^ 2 ≤ m i ^ 2) :
    ‖A.permanent‖ ≤ exp (-(∑ i, ((1-m i)/6 + m i*(1-k i^2)/50) / (1-19*(1-m i)/100))) := by
  by_cases hne : A.permanent = 0
  · rw [hne, norm_zero]; exact (exp_pos _).le
  let a (i j : I) := weight A i j / m i
  have row (i : I) : (∀ j, m i*a i j = weight A i j) ∧
      (∀ j, 0 ≤ a i j ∧ a i j ≤ k i) ∧ powers (a i) univ 2 ≤ 1 :=
    normalize_row _ (hm i).1 (hk i).1 (fun j => ⟨sq_nonneg _, cap i j⟩) (v i)
  -- This choice of weights makes the shifted row sum X equal to mY.
  let d (i : I) := 1-m i
  have lo (i : I) : 0 ≤ d i := sub_nonneg.mpr (hm i).2
  have hi (i : I) : d i ≤ 1 := sub_le_self _ (hm i).1
  let w (p : ℝ) (i : I) := (R (d i) p)⁻¹
  let g (p : ℝ) (i : I) := w p i * (d i * (1-2*p))
  let X (p : ℝ) (S : Finset I) (i : I) :=
    m i*(1-2*p) - 2*bias (weight A i) S p
  let b (p : ℝ) (S : Finset I) (i : I) := w p i / 2 * (1 + |X p S i|)
  let μ (i : I) := meanAbs (a i) univ
  have pos (p : ℝ) (i : I) : 0 < w p i := inv_pos.mpr (R_pos (lo i) (hi i) p)
  have dw (p : ℝ) (i : I) : HasDerivAt (fun u => w u i) (w p i * g p i) p := by
    have h := hasDerivAt_id' p
    have r : HasDerivAt (R (d i)) (-(d i * (1-2*p))) p :=
      ((((h.fun_mul (h.const_sub 1)).const_add (1/5)).const_mul (d i)).const_sub 1).congr_deriv
        (by ring)
    refine (r.inv (R_pos (lo i) (hi i) p).ne').congr_deriv ?_
    dsimp only [g, w]
    ring
  -- Remove the dependence on the row set T using |sign i T| = 1.
  have hb (p : ℝ) (S T : Finset I) (i : I) :
      expense A (w p) (g p) S p T i ≤ b p S i := by
    have u : X p S i * sign i T ≤ |X p S i| := by
      unfold sign
      split
      · simpa using neg_le_abs (X p S i)
      simpa using le_abs_self (X p S i)
    have h := mul_le_mul_of_nonneg_left u (half_pos (pos p i)).le
    dsimp only [b, expense, g, X, d] at *
    linarith only [h]
  have bound (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (i : I) :
      avg univ p (fun S => b p S i - 1) ≤ rowCost (m i) (μ i) p := by
    obtain ⟨rescale, _, variance⟩ := row i
    simp only [b, X, avg_sub, avg_mul, avg_add, avg_const,
      avg_abs_bias (a i) _ (hm i).1 rescale]
    rw [div_mul_eq_mul_div]
    exact le_rowCost (hm i).1 (hm i).2 hp (meanAbs_le_one _ _ variance hp)
  -- Use the tangent log r ≤ r - 1 at t = 1.
  have h := path_bound A hc hne (fun _ => 1) (fun _ _ => zero_lt_one)
    w g pos (by funext i; simp [w, R]) (fun p _ => by simpa only [one_mul] using dw p)
    b (fun i => rowCost (m i) (μ i)) (fun p _ => hb p)
    (fun i => rowCost_continuous (meanAbs_continuous (a i) univ))
    (by simpa only [one_mul, log_one, add_zero] using bound)
  rw [log_pow] at h
  push_cast at h
  apply (log_le_iff_le_exp (norm_pos_iff.mpr hne)).mp
  apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < 2)
  rw [mul_neg, ← neg_mul, mul_sum]
  refine h.trans (sum_le_sum fun i _ => ?_)
  obtain ⟨_, coeff, variance⟩ := row i
  have t := averaged_signs (a i) univ (hk i).1 (hk i).2 coeff variance
  refine (integral_rowCost_le (hm i).1 (hm i).2 (meanAbs_continuous _ _) t).trans_eq ?_
  unfold scale
  ring

lemma row_norm (hc : Contracts A) (i : I) : ∑ j, weight A i j ≤ 1 := by
  simpa [weight, Pi.single_apply, ite_mul, apply_ite norm, ite_pow] using
    transpose_bound A hc (Pi.single i 1)

end Occupancy

open Occupancy
variable [DecidableEq I]

private lemma row_rate_ge_fifth {m : ℝ} (hm : 0 ≤ m) (hi : m ≤ 1) :
    (1-m)/5 ≤ ((1-m)/6 + m*(1-m^2)/50) / (1-19*(1-m)/100) := by
  apply (le_div_iff₀ (by linarith : 0 < 1-19*(1-m)/100)).mpr
  have h : 0 ≤ 30*m^2-27*m+7 := by linarith only [sq_nonneg (20*m-9)]
  linarith only [mul_nonneg (sub_nonneg.mpr hi) h]

def rowMax (i : I) := univ.sup' ⟨i, mem_univ i⟩ (fun j => ‖A i j‖)

def rowDeficit := ∑ i, (1 - rowMax A i)

private lemma row_max_bounds (hc : Contracts A) (i : I) : rowMax A i ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨(norm_nonneg _).trans (le_sup' (fun k => ‖A i k‖) (mem_univ i)), ?_⟩
  refine sup'_le _ _ fun j hj => ?_
  have h : ‖A i j‖^2 ≤ 1 :=
    (single_le_sum (f := weight A i) (fun _ _ => sq_nonneg _) hj).trans (row_norm A hc i)
  nlinarith

/-- Theorem 1. The Berkowitz–Devlin bound for all square complex contractions. -/
theorem permanent_deficit (hc : Contracts A) :
    ‖A.permanent‖ ≤ exp (-rowDeficit A / 5) := by
  let m := rowMax A
  have bounds := row_max_bounds A hc
  have cap (i j : I) : weight A i j ≤ m i * m i := by
    rw [← sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (le_sup' (fun k => ‖A i k‖) (mem_univ j)) _
  have v (i : I) : ∑ j, weight A i j ^ 2 ≤ m i ^ 2 := by
    calc
      _ ≤ ∑ j, weight A i j * (m i * m i) := sum_le_sum fun j _ => by
        rw [sq]; exact mul_le_mul_of_nonneg_left (cap i j) (sq_nonneg _)
      _ ≤ m i ^ 2 := by
        rw [← sum_mul, ← sq]
        exact mul_le_of_le_one_left (sq_nonneg _) (row_norm A hc i)
  refine (scaled_minors A hc m m bounds bounds cap v).trans (exp_le_exp.mpr ?_)
  rw [rowDeficit, neg_div, sum_div]
  exact neg_le_neg (sum_le_sum fun i _ => row_rate_ge_fifth (bounds i).1 (bounds i).2)

/-- The dimension-free example in the introduction. -/
theorem few_small_rows (hc : Contracts A) (hp : 1/2 ≤ ‖A.permanent‖)
    (T : Finset I) (small : ∀ i ∈ T, ∀ j, ‖A i j‖ ≤ 9/10) : T.card ≤ 34 := by
  have h := (log_le_iff_le_exp (by norm_num)).mpr (hp.trans (permanent_deficit A hc))
  rw [one_div, log_inv] at h
  have r : (T.card:ℝ)/10 ≤ rowDeficit A := by
    calc
      _ = ∑ _i ∈ T, (1 : ℝ)/10 := by simp [div_eq_mul_inv]
      _ ≤ ∑ i ∈ T, (1-rowMax A i) := sum_le_sum fun i hi => by
        have t : rowMax A i ≤ 9/10 := sup'_le _ _ fun j _ => small i hi j
        linarith
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ =>
        sub_nonneg.mpr (row_max_bounds A hc i).2
  by_contra! t
  have g : (35:ℝ) ≤ T.card := by exact_mod_cast Nat.succ_le_of_lt t
  linarith only [r, g, h, log_two_lt_d9]

/-! ## 13. A reflection in dimension four bounds the optimal constant -/

def reflection : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j => if i = j then 1/2 else -(1/2)

lemma reflection_contracts : Contracts reflection := by
  intro x
  apply le_of_eq
  simp only [Fin.sum_univ_four, reflection, Matrix.of_apply, ← Complex.normSq_eq_norm_sq]
  norm_num [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
  ring

lemma reflection_rowDeficit : rowDeficit reflection = 2 := by
  have hm (i : Fin 4) : rowMax reflection i = 1/2 := by
    refine sup'_eq_of_forall _ _ fun j _ => ?_
    by_cases e : i = j <;> norm_num [reflection, e]
  norm_num [rowDeficit, hm]

lemma reflection_perm : reflection.permanent = 1/2 := by
  have h : (∑ σ : Equiv.Perm (Fin 4), ∏ i, if σ i = i then (1:ℤ) else -1) = 8 := by
    decide
  have w := congrArg (fun k : ℤ => (k : ℂ)) h
  push_cast at w
  have e (i j : Fin 4) : reflection i j = (if i = j then (1 : ℂ) else -1)/2 := by
    by_cases h : i = j <;> simp [reflection, h, neg_div]
  simp only [Matrix.permanent, e, prod_div_distrib, prod_const, card_univ,
    Fintype.card_fin, ← sum_div, w]
  norm_num

lemma reflection_cap (C : ℝ)
    (t : ‖reflection.permanent‖ ≤ exp (-C * rowDeficit reflection)) : C ≤ log 2 / 2 := by
  rw [reflection_rowDeficit, reflection_perm] at t
  have k : (1 : ℝ)/2 ≤ exp (-C*2) := by simpa using t
  rw [← log_le_iff_le_exp (by norm_num), one_div, log_inv] at k
  linarith

lemma reflection_rate_decimal : 0.34657 < log 2 / 2 ∧ log 2 / 2 < 0.34658 := by
  constructor <;> linarith only [log_two_gt_d9, log_two_lt_d9]

/-- Any constant working even just in dimension four is at most log(2)/2. -/
theorem permanent_rate_cap (C : ℝ)
    (h : ∀ A : Matrix (Fin 4) (Fin 4) ℂ, Contracts A →
      ‖A.permanent‖ ≤ exp (-C * rowDeficit A)) : C ≤ log 2 / 2 :=
  reflection_cap C (h reflection reflection_contracts)

end PermanentStability
