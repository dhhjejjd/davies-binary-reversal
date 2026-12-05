import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Nat.Choose.Basic

namespace Davies.Palette

-- Exponential generating-function coefficients i! S(x,i), via insertion
-- of the last point in a word over a fixed palette.
def ontoWords : ℕ → ℕ → ℕ
  | 0, i => if i = 0 then 1 else 0
  | _+1, 0 => 0
  | x+1, i+1 => (i+1)*(ontoWords x i + ontoWords x (i+1))

def Cross (v : ℕ → ℕ) := ∀ i j, i ≤ j → v i * v (j+1) ≤ v (i+1)*v j

private theorem cross_add (v : ℕ → ℕ) (hv : Cross v) :
    Cross (fun i => v i + v (i+1)) := by
  intro i j hij
  rcases Nat.eq_or_lt_of_le hij with rfl | h
  · exact Nat.le_of_eq (Nat.mul_comm _ _)
  · have h₁ := hv i j hij
    have h₂ := hv (i+1) (j+1) (by omega)
    have h₃ := hv i (j+1) (by omega)
    have h₄ := hv (i+1) j (by omega)
    dsimp
    nlinarith only [h₁,h₂,h₃,h₄]

theorem onto_cross (x : ℕ) : Cross (ontoWords x) := by
  induction x with
  | zero => intro i j _; simp [ontoWords]
  | succ x ih =>
    intro i j hij
    cases i with
    | zero => simp [ontoWords]
    | succ i =>
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
      have h := cross_add _ ih i j (by omega)
      have m : (i+1)*(j+2) ≤ (i+2)*(j+1) := by nlinarith
      have prod := Nat.mul_le_mul m h
      simp only [ontoWords]
      dsimp at prod
      nlinarith only [prod]

theorem symmetric_weight_increases (x i j : ℕ) (h : i ≤ j) :
    ontoWords x i * ontoWords x (j+1) ≤ ontoWords x (i+1)*ontoWords x j :=
  onto_cross x i j h

def row (l : ℕ) (f : ℕ → ℚ) := ∑ i ∈ Finset.range (l+1), (l.choose i : ℚ)*f i

private theorem row_step (l : ℕ) (f : ℕ → ℚ) :
    row (l+1) f = row l (fun i => f i + f (i+1)) := by
  unfold row
  rw [Finset.sum_range_succ']
  simp only [Nat.choose_succ_succ, Nat.cast_add, add_mul, Finset.sum_add_distrib,
    Nat.choose_zero_right, Nat.cast_one, one_mul, mul_add]
  have e := Finset.sum_range_succ' (fun i => (l.choose i : ℚ)*f i) (l+1)
  rw [Finset.sum_range_succ] at e
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.choose_eq_zero_of_lt
    (Nat.lt_succ_self l), Nat.cast_zero, zero_mul, add_zero] at e
  linarith

theorem row_mass (l : ℕ) : row l (fun _ => 1) = 2^l := by
  induction l with
  | zero => simp [row]
  | succ l ih =>
    rw [row_step]
    unfold row at *
    simp only [mul_add, Finset.sum_add_distrib]
    rw [ih,pow_succ]
    ring

theorem centered_square (l : ℕ) (r : ℚ) :
    row l (fun i => (2*(i:ℚ)-l+r)^2) = 2^l*((l:ℚ)+r^2) := by
  induction l generalizing r with
  | zero => simp [row]
  | succ l ih =>
    rw [row_step]
    have ea : (fun (i : ℕ) => (2*(i:ℚ)-↑(l+1)+r)^2+(2*↑(i+1)-↑(l+1)+r)^2) =
        fun (i : ℕ) => (2*(i:ℚ)-l+(r-1))^2+(2*(i:ℚ)-l+(r+1))^2 := by
      funext i
      push_cast
      ring
    rw [ea]
    unfold row
    simp only [mul_add, Finset.sum_add_distrib]
    change row l _ + row l _ = _
    rw [ih,ih,pow_succ]
    push_cast
    ring

-- Unnormalised covariance; no division or nonempty-support assumption.
theorem opposite_covariance {ι : Type*} (s : Finset ι) (w f g : ι → ℚ)
    (weight : ∀ i ∈ s, 0 ≤ w i)
    (opposite : ∀ i ∈ s, ∀ j ∈ s, (f i-f j)*(g i-g j) ≤ 0) :
    (∑ i ∈ s, w i) * (∑ i ∈ s, w i*f i*g i) ≤
      (∑ i ∈ s, w i*f i) * (∑ i ∈ s, w i*g i) := by
  have neg : ∑ i ∈ s, ∑ j ∈ s,
      w i*w j*((f i-f j)*(g i-g j)) ≤ 0 :=
    Finset.sum_nonpos fun i hi => Finset.sum_nonpos fun j hj =>
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (weight i hi) (weight j hj))
        (opposite i hi j hj)
  have expand : ∀ i j, w i*w j*((f i-f j)*(g i-g j)) =
      w i*f i*g i * w j - (w i*f i)*(w j*g j) -
      (w i*g i)*(w j*f j) + w i*(w j*f j*g j) := by intros; ring
  simp_rw [expand, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul] at neg
  nlinarith

def paired (x l i : ℕ) := ontoWords x i * ontoWords x (l-i)

private theorem paired_mono (x l : ℕ) {i j : ℕ} (h : i ≤ j) (hj : 2*j ≤ l) :
    paired x l i ≤ paired x l j := by
  induction j, h using Nat.le_induction with
  | base => rfl
  | succ j hij ih =>
    apply le_trans (ih (by omega))
    have h := onto_cross x j (l-(j+1)) (by omega)
    simpa only [paired, show l-(j+1)+1 = l-j by omega] using h

private def folded (l i : ℕ) := min i (l-i)

private theorem fold_weight (x l i : ℕ) (hi : i ≤ l) :
    paired x l (folded l i) = paired x l i := by
  unfold folded
  rcases le_total i (l-i) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h]
    simp only [paired, show l-(l-i) = i by omega, Nat.mul_comm]

private theorem fold_sq (l i : ℕ) (hi : i ≤ l) :
    (2*(i:ℚ)-l)^2 = ((l:ℚ)-2*(folded l i : ℚ))^2 := by
  unfold folded
  rcases le_total i (l-i) with h | h
  · rw [min_eq_left h]
    ring
  · rw [min_eq_right h,Nat.cast_sub hi]
    ring

private theorem fold_half (l i : ℕ) : 2*folded l i ≤ l := by
  unfold folded
  omega

private theorem folded_opposite (x l i j : ℕ) (hi : i ≤ l) (hj : j ≤ l)
    (h : folded l i ≤ folded l j) :
    ((2*(i:ℚ)-l)^2-(2*(j:ℚ)-l)^2)*((paired x l i:ℚ)-paired x l j) ≤ 0 := by
  have hw := paired_mono x l h (fold_half l j)
  rw [fold_weight _ _ _ hi,fold_weight _ _ _ hj] at hw
  apply mul_nonpos_of_nonneg_of_nonpos _ (sub_nonpos.mpr (by exact_mod_cast hw))
  rw [fold_sq l i hi,fold_sq l j hj]
  apply sub_nonneg.mpr
  have hl : 2*(folded l j : ℚ) ≤ l := by exact_mod_cast fold_half l j
  have hab : (folded l i : ℚ) ≤ folded l j := by exact_mod_cast h
  exact pow_le_pow_left₀ (by linarith) (by linarith) _

-- The numerator bound for the actual binomial/surjection weight.
-- The centered variable used here is 2*i-l, twice the paper's u.
theorem palette_variance (x l : ℕ) :
    row l (fun i => (2*(i:ℚ)-l)^2*(paired x l i : ℚ)) ≤
      (l:ℚ)*row l (fun i => (paired x l i : ℚ)) := by
  have cv := opposite_covariance (Finset.range (l+1)) (fun i => (l.choose i : ℚ))
    (fun i => (2*(i:ℚ)-l)^2) (fun i => (paired x l i : ℚ))
    (fun i _ => Nat.cast_nonneg _) (by
      intro i hi j hj
      have hi' := Finset.mem_range.mp hi
      have hj' := Finset.mem_range.mp hj
      rcases le_total (folded l i) (folded l j) with h | h
      · exact folded_opposite _ _ _ _ (by omega) (by omega) h
      · have rev := folded_opposite x l j i (by omega : j ≤ l) (by omega : i ≤ l) h
        nlinarith only [rev])
  have mass := row_mass l
  simp only [row, mul_one] at mass
  have mom := centered_square l 0
  simp only [row, add_zero, zero_pow (by decide : 2 ≠ 0)] at mom
  simp only [mul_assoc] at cv
  rw [mass, mom] at cv
  apply le_of_mul_le_mul_left (a := (2:ℚ)^l) _ (by positivity)
  simpa [row, mul_assoc] using cv

-- Twice the even part of the extension difference at imbalance u.
def extension (k q h u : ℚ) :=
  k*((q+u)*(q-u)^2-h*(2*(q-u)-1))-(q-u)^4

theorem symmetric_extension (t q u : ℚ) :
    extension (q+t) q (q-t) u + extension (q+t) q (q-t) (-u) =
    2*(t*q^3-((q+t)*q+6*q^2)*u^2-u^4-(q+t)*(q-t)*(2*q-1)) := by
  unfold extension
  ring

theorem group_surplus (t q m₂ m₄ : ℚ) (hq : 20 ≤ q) (ht : 3 ≤ t)
    (htq : t ≤ q) (mpos : 0 ≤ m₂) (variance : m₂ ≤ t/2)
    (fourth : m₄ ≤ q^2*m₂) :
    q^3/4 ≤ t*q^3-((q+t)*q+6*q^2)*m₂-m₄-(q+t)*(q-t)*(2*q-1) := by
  have qpos : 0 ≤ q := by linarith
  have e₁ := mul_nonneg (mul_nonneg (sub_nonneg.mpr htq) qpos) mpos
  have e₂ := mul_nonneg (sq_nonneg q) (sub_nonneg.mpr variance)
  have e₃ := mul_nonneg (sq_nonneg t) (show 0 ≤ 2*q-1 by linarith)
  have e₄ : 0 ≤ (t-3)*(q-9/2) + 3*q/4-27/2 := by
    nlinarith [mul_nonneg (show 0 ≤ t-3 by linarith) (show 0 ≤ q-9/2 by linarith)]
  nlinarith [mul_nonneg (sq_nonneg q) e₄, sq_nonneg q]

end Davies.Palette
