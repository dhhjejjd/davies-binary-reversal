import PaletteMoments
import Mathlib.Algebra.BigOperators.Intervals

namespace Davies.Palette

def multiplicity (x l i : ℕ) : ℚ := (l.choose i : ℚ)*paired x l i

def groupSum (x l : ℕ) (f : ℕ → ℚ) :=
  ∑ i ∈ Finset.range (l+1), multiplicity x l i * f i

private theorem reflect_group (x l : ℕ) (f : ℕ → ℚ) :
    groupSum x l (fun i => f (l-i)) = groupSum x l f := by
  unfold groupSum
  conv_rhs => rw [← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro i hi
  have h : i ≤ l := by simpa using hi
  simp [multiplicity,paired,Nat.choose_symm h, show l-(l-i)=i by omega, mul_comm]

-- A fixed total palette; its binomial choice from the k colors is external.
def groupGain (k x l : ℕ) :=
  groupSum x l fun i => extension k ((k : ℚ)-l/2) ((k : ℚ)-l) ((i : ℚ)-l/2)

theorem large_group_gain (k x l : ℕ) (hk : 40 ≤ k) (hl : 6 ≤ l) (hle : l ≤ k) :
    (k : ℚ)^3/32 * groupSum x l (fun _ => 1) ≤ groupGain k x l := by
  let t : ℚ := (l : ℚ)/2
  let q : ℚ := k-t
  let A := (k : ℚ)*q+7*q^2
  let u := fun (i : ℕ) => (i : ℚ)-t
  let E := fun (i : ℕ) => extension k q ((k : ℚ)-l) (u i)
  have hk' : (40:ℚ) ≤ k := by exact_mod_cast hk
  have hl' : (6:ℚ) ≤ l := by exact_mod_cast hl
  have hle' : (l:ℚ) ≤ k := by exact_mod_cast hle
  have ht : 3 ≤ t := by dsimp [t]; linarith
  have hq : 20 ≤ q := by dsimp [q,t]; linarith
  have htq : t ≤ q := by dsimp [q,t]; linarith
  have base := group_surplus t q (t/2) (q^2*(t/2)) hq ht htq
    (by linarith) (le_refl _) (le_refl _)
  have sym (i : ℕ) (hi : i ≤ l) :
      2*(q^3/4 + A*(t/2-u i^2)) ≤ E i + E (l-i) := by
    have hi' : (i : ℚ) ≤ l := by exact_mod_cast hi
    have bound : 0 ≤ (q-u i)*(q+u i)*(u i)^2 := by
      apply mul_nonneg _ (sq_nonneg _)
      apply mul_nonneg <;> dsimp [u,q,t] <;> linarith [Nat.cast_nonneg (α := ℚ) i]
    have sm := symmetric_extension t q (u i)
    have h₁ : (k:ℚ) = q+t := by dsimp [q]; ring
    have h₂ : (k:ℚ)-l = q-t := by dsimp [q,t]; ring
    have h₃ : u (l-i) = -u i := by dsimp [u,t]; rw [Nat.cast_sub hi]; ring
    change _ ≤ extension _ _ _ _ + extension _ _ _ _
    rw [h₂,h₁,h₃,sm]
    dsimp [A]
    rw [h₁]
    nlinarith only [base,bound]
  have var := palette_variance x l
  have var' : 4*groupSum x l (fun i => u i^2) ≤ (l:ℚ)*groupSum x l (fun _ => 1) := by
    have eq : 4*groupSum x l (fun i => u i^2) =
        row l (fun i => (2*(i:ℚ)-l)^2*(paired x l i:ℚ)) := by
      unfold groupSum row
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intros
      dsimp [multiplicity,u,t]
      ring
    simpa only [eq,groupSum, row,multiplicity,mul_one] using
      (eq.trans_le var)
  have scale := mul_le_mul_of_nonneg_left var' (show 0 ≤ A by
    dsimp [A]; positivity)
  have total := Finset.sum_le_sum (s := Finset.range (l+1)) (fun i hi =>
    mul_le_mul_of_nonneg_left (sym i (by simpa using hi)) (by
      show 0 ≤ multiplicity x l i; unfold multiplicity; positivity))
  have rhs : (∑ i ∈ Finset.range (l+1), multiplicity x l i*(E i+E (l-i))) =
      groupSum x l E + groupSum x l E := by
    simp only [mul_add,Finset.sum_add_distrib]
    exact congrArg (groupSum x l E + ·) (reflect_group x l E)
  rw [rhs] at total
  let mass := groupSum x l fun _ => 1
  have lhs : (∑ i ∈ Finset.range (l+1), multiplicity x l i *
        (2*(q^3/4 + A*(t/2-u i^2)))) =
      (2*(q^3/4+A*t/2))*mass-2*A*groupSum x l (fun i => u i^2) := by
    unfold mass groupSum
    simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intros
    ring
  rw [lhs] at total
  have hm : 0 ≤ mass := Finset.sum_nonneg fun i _ => by dsimp [multiplicity]; positivity
  have kq : (k:ℚ) ≤ 2*q := by dsimp [q,t]; linarith
  have cube := pow_le_pow_left₀ (Nat.cast_nonneg k) kq 3
  have adjust := mul_le_mul_of_nonneg_right cube hm
  change _ * mass ≤ groupSum x l E
  change A * _ ≤ A * ((l:ℚ)*mass) at scale
  dsimp [t] at total
  nlinarith only [total,scale,adjust]

end Davies.Palette
