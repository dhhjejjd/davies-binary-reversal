import Surjections
import PaletteGroups
import Mathlib.Tactic.LinearCombination

namespace Davies.Palette

private def choices (k x : ℕ) (f : ℕ → ℚ) :=
  ∑ i ∈ Finset.range (k+1), (k.choose i : ℚ)*ontoWords x i*f i

private theorem add_point (k x : ℕ) (f : ℕ → ℚ) :
    choices k (x+1) f = choices k x (fun i => i*f i + ((k-i:ℕ):ℚ)*f (i+1)) := by
  let a (i : ℕ) : ℚ := k.choose i * (ontoWords x i : ℚ) * i * f i
  let b (i : ℕ) : ℚ := k.choose i * (ontoWords x i : ℚ) * (k-i : ℕ) * f (i+1)
  have step (i : ℕ) : (k.choose (i+1) : ℚ)*ontoWords (x+1) (i+1)*f (i+1) =
      a (i+1)+b i := by
    have eq := Nat.choose_succ_right_eq k i
    have cast : (k.choose (i+1):ℚ)*(i+1) = (k.choose i:ℚ)*(k-i : ℕ) := by
      exact_mod_cast eq
    simp only [a,b,ontoWords,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    linear_combination (ontoWords x i : ℚ)*f (i+1)*cast
  unfold choices
  conv_lhs => rw [Finset.sum_range_succ']
  simp only [step, Finset.sum_add_distrib, show ontoWords (x+1) 0 = 0 from rfl, Nat.cast_zero, mul_zero,zero_mul,add_zero]
  have rhs : (∑ i ∈ Finset.range (k+1), (k.choose i:ℚ)*ontoWords x i*
      (i*f i + ((k-i:ℕ):ℚ)*f (i+1))) =
      (∑ i ∈ Finset.range (k+1), a i)+(∑ i ∈ Finset.range (k+1), b i) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intros
    dsimp [a,b]; ring
  rw [rhs,Finset.sum_range_succ' a,Finset.sum_range_succ b]
  simp [a,b]

private theorem free (k x : ℕ) : choices k x (fun _ => 1) = (k:ℚ)^x := by
  induction x with
  | zero =>
    simp [choices,ontoWords,mul_ite]
  | succ x ih =>
    rw [add_point,pow_succ,← ih]
    unfold choices
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    dsimp only
    rw [Nat.cast_sub (by simpa using hi : i ≤ k)]
    ring

private theorem one_less (a x : ℕ) :
    (a:ℚ)*choices (a-1) x (fun _ => 1) =
    choices a x (fun j => ((a-j : ℕ):ℚ)) := by
  cases a with
  | zero => simp [choices]
  | succ a =>
    simp only [Nat.add_one_sub_one,choices,Finset.mul_sum, mul_one]
    conv_rhs => rw [Finset.sum_range_succ]
    simp only [Nat.sub_self,Nat.cast_zero,mul_zero,add_zero]
    apply Finset.sum_congr rfl
    intro j _
    have c : (a.choose j:ℚ)*(a+1) = ((a+1).choose j:ℚ)*(a+1-j:ℕ) := by
      exact_mod_cast Nat.choose_mul_succ_eq a j
    push_cast
    linear_combination (ontoWords x j : ℚ)*c

private theorem baseCount (k a b : ℕ) : (bipartiteCount k a b : ℚ) =
    choices k a (fun i => ((k-i:ℕ):ℚ)^b) := by
  rw [bipartite_palette_sum]
  unfold choices
  push_cast
  simp only [mul_assoc]

-- The triangular change of variables (i,j) ↔ (l=i+j,i).
private theorem triangle (k : ℕ) (f : ℕ → ℕ → ℚ) :
    (∑ i ∈ Finset.range (k+1), ∑ j ∈ Finset.range (k-i+1), f i j) =
    ∑ l ∈ Finset.range (k+1), ∑ i ∈ Finset.range (l+1), f i (l-i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ (f := fun l =>
      ∑ i ∈ Finset.range (l+1), f i (l-i))]
    have split : ∀ i ∈ Finset.range (k+1),
        (∑ j ∈ Finset.range (k+1-i+1), f i j) =
        (∑ j ∈ Finset.range (k-i+1), f i j) + f i (k+1-i) := by
      intro i hi
      have : i ≤ k := by simpa using hi
      rw [show k+1-i=k-i+1 by omega,Finset.sum_range_succ]
    rw [Finset.sum_congr rfl split,Finset.sum_add_distrib,ih]
    rw [Finset.sum_range_succ (n := k+1) (f := fun i => f i (k+1-i))]
    simp [add_assoc]

private theorem regroup (k x : ℕ) (f : ℕ → ℕ → ℚ) :
    choices k x (fun i => choices (k-i) x (f i)) =
    ∑ l ∈ Finset.range (k+1), (k.choose l:ℚ)*groupSum x l (fun i => f i (l-i)) := by
  simp only [choices,Finset.mul_sum]
  rw [triangle]
  apply Finset.sum_congr rfl
  intro l hl
  unfold groupSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have h : i ≤ l := by simpa using hi
  have eq : (k.choose l:ℚ)*l.choose i = (k.choose i:ℚ)*(k-i).choose (l-i) := by
    exact_mod_cast Nat.choose_mul h
  simp only [multiplicity,paired,Nat.cast_mul]
  linear_combination -(ontoWords x i:ℚ)*(ontoWords x (l-i):ℚ)*f i (l-i)*eq

private def delta (k i j : ℕ) : ℚ :=
  let a : ℚ := k-i
  (k:ℚ)*(i*a^2+((k:ℚ)-i-j)*(a-1)^2)-a^4

private theorem expand_right (k x i : ℕ) (hi : i ≤ k) :
    choices (k-i) x (delta k i) =
    (k:ℚ)*(i*((k-i:ℕ):ℚ)^(x+2)+((k-i:ℕ):ℚ)*((k-(i+1):ℕ):ℚ)^(x+2))-
      ((k-i:ℕ):ℚ)^(x+4) := by
  let a := k-i
  have ha : (a:ℚ) = (k:ℚ)-i := Nat.cast_sub hi
  have eq : choices a x (delta k i) =
      ((k:ℚ)*i*(a:ℚ)^2-(a:ℚ)^4)*choices a x (fun _ => 1) +
      (k:ℚ)*((a:ℚ)-1)^2*choices a x (fun j => ((a-j:ℕ):ℚ)) := by
    unfold choices
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j ≤ a := by simpa using hj
    dsimp only [delta]
    rw [Nat.cast_sub hj',← ha]
    ring
  change choices a x _ = _
  rw [eq,← one_less,free,free]
  change _ = (k:ℚ)*(i*(a:ℚ)^(x+2)+(a:ℚ)*((a-1:ℕ):ℚ)^(x+2))-(a:ℚ)^(x+4)
  cases a with
  | zero => simp
  | succ a => simp only [Nat.add_one_sub_one,Nat.cast_add_one,pow_add]; ring

theorem gain_decomposition (k x : ℕ) :
    (k:ℚ)*bipartiteCount k (x+1) (x+2)-bipartiteCount k x (x+4) =
    ∑ l ∈ Finset.range (k+1), (k.choose l:ℚ)*groupGain k x l := by
  calc
    _ = choices k x (fun i => choices (k-i) x (delta k i)) := by
      rw [baseCount,baseCount,add_point]
      unfold choices
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      change _ = (k.choose i:ℚ)*ontoWords x i*choices (k-i) x (delta k i)
      rw [expand_right _ _ _ (by simpa using hi)]
      ring
    _ = _ := by
      rw [regroup]
      apply Finset.sum_congr rfl
      intro l hl
      congr 1
      unfold groupSum groupGain
      apply Finset.sum_congr rfl
      intro i hi
      have h : i ≤ l := by simpa using hi
      dsimp only [delta,extension]
      rw [Nat.cast_sub h]
      ring

end Davies.Palette
