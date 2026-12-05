import GroupCounting
import SmallPalette
import Mathlib.Tactic.IntervalCases

namespace Davies.Palette

private def mass (x l : ℕ) := groupSum x l (fun _ => 1)

private theorem mass_nn (x l : ℕ) : 0 ≤ mass x l := by
  unfold mass groupSum
  apply Finset.sum_nonneg
  intros
  dsimp [multiplicity]; positivity

private theorem onto_le (x i : ℕ) : ontoWords x i ≤ i^x := by
  rw [ontoWords_card]
  have h := Nat.card_le_card_of_injective (@Subtype.val _ (Function.Surjective
    (α := Fin x) (β := Fin i))) Subtype.val_injective
  simpa using h

private theorem small_mass (x l : ℕ) (hl : l ≤ 5) :
    mass x l ≤ 32 * (6:ℚ)^x := by
  have bound (i : ℕ) (hi : i ≤ l) : paired x l i ≤ 6^x := by
    have p : i*(l-i) ≤ 6 := by
      interval_cases l <;> interval_cases i <;> decide
    exact (Nat.mul_le_mul (onto_le x i) (onto_le x (l-i))).trans
      ((mul_pow i (l-i) x).ge.trans (Nat.pow_le_pow_left p _))
  calc
    _ ≤ row l (fun _ => 1) * (6:ℚ)^x := by
      unfold mass groupSum row
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i hi
      have h : (paired x l i:ℚ) ≤ (6:ℚ)^x := by exact_mod_cast bound i (by simpa using hi)
      simpa [multiplicity] using mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (l.choose i))
    _ ≤ _ := by
      rw [row_mass]
      exact mul_le_mul_of_nonneg_right
        ((pow_le_pow_right₀ (by decide : (1:ℚ) ≤ 2) hl).trans_eq (by norm_num)) (by positivity)

private theorem six_mass (x : ℕ) (hx : 3 ≤ x) : (9:ℚ)^x/2 ≤ mass x 6 := by
  have lower : 3^x ≤ 5*ontoWords x 3 := by
    induction x, hx using Nat.le_induction with
    | base => decide
    | succ x hx ih =>
      have step : ontoWords (x+1) 3 = 3*(ontoWords x 2+ontoWords x 3) := rfl
      rw [step,pow_succ]
      omega
  have h : (3:ℚ)^x ≤ 5*(ontoWords x 3:ℚ) := by exact_mod_cast lower
  have component := Finset.single_le_sum (f := fun i => multiplicity x 6 i * (1:ℚ))
    (fun _ _ => by dsimp [multiplicity]; positivity)
    (by decide : 3 ∈ Finset.range (6+1))
  have eq : multiplicity x 6 3 = 20*(ontoWords x 3:ℚ)^2 := by
    simp [multiplicity,paired,show Nat.choose 6 3 = 20 by decide,pow_two]
  change _ ≤ mass x 6 at component
  rw [eq] at component
  have square := pow_le_pow_left₀ (by positivity : 0 ≤ (3:ℚ)^x) h 2
  rw [show (9:ℚ)^x=((3:ℚ)^x)^2 by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num]
  nlinarith only [square,component,sq_nonneg (ontoWords x 3:ℚ)]

private theorem worst_loss (k x l : ℕ) (hl : l ≤ k) :
    -((k:ℚ)^4)*mass x l ≤ groupGain k x l := by
  unfold mass groupGain groupSum
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hil : i ≤ l := by simpa using hi
  have h₁ : (i:ℚ) ≤ l := by exact_mod_cast hil
  have h₂ : (l:ℚ) ≤ k := by exact_mod_cast hl
  let a : ℚ := k-i
  have nonneg : 0 ≤ (i:ℚ)*a^2+((k:ℚ)-l)*(a-1)^2 := by
    apply add_nonneg (by positivity) (mul_nonneg (by linarith) (sq_nonneg _))
  have four := pow_le_pow_left₀ (show 0 ≤ a by dsimp [a]; linarith)
    (show a ≤ k by dsimp [a]; linarith [Nat.cast_nonneg (α := ℚ) i]) 4
  have eq : extension k ((k:ℚ)-l/2) ((k:ℚ)-l) ((i:ℚ)-l/2) =
      (k:ℚ)*(i*a^2+((k:ℚ)-l)*(a-1)^2)-a^4 := by dsimp [extension,a]; ring
  dsimp only
  rw [eq,mul_one,mul_comm (-(k:ℚ)^4)]
  apply mul_le_mul_of_nonneg_left _ (by dsimp [multiplicity]; positivity)
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℚ) k) nonneg]

private theorem choose_low (k l : ℕ) (hk : 40 ≤ k) (hl : l ≤ 5) :
    k.choose l ≤ k.choose 5 := by
  induction hl using Nat.decreasingInduction with
  | self => rfl
  | of_succ j hj ih => exact (Nat.choose_le_succ_of_lt_half_left (by omega)).trans ih

private theorem reserve (k x : ℕ) (hk : 40 ≤ k) (hx : 63 ≤ x) :
    192*(k:ℚ)^4*(k.choose 5:ℚ)*6^x ≤ (k.choose 6:ℚ)*k^3*9^x/64 := by
  have id : (k.choose 6:ℚ)*6 = (k.choose 5:ℚ)*((k:ℚ)-5) := by
    have id := Nat.choose_succ_right_eq k 5
    have eq : ((k-5:ℕ):ℚ) = (k:ℚ)-5 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [← eq]
    exact_mod_cast id
  have hk' : (40:ℚ) ≤ k := by exact_mod_cast hk
  have ratio : (k:ℚ)*k.choose 5 ≤ 7*k.choose 6 := by
    nlinarith only [id,mul_nonneg (show 0 ≤ (k:ℚ)-35 by linarith) (Nat.cast_nonneg (α := ℚ) (k.choose 5))]
  have expBound : (192*64*7:ℚ)*6^x ≤ 9^x := by
    induction x, hx using Nat.le_induction with
    | base => norm_num
    | succ x hx ih =>
      rw [pow_succ,pow_succ]
      nlinarith only [ih,show (0:ℚ) ≤ 9^x by positivity]
  have r := mul_le_mul_of_nonneg_right ratio (show 0 ≤ 192*(k:ℚ)^3*6^x by positivity)
  have e := mul_le_mul_of_nonneg_right expBound
    (show 0 ≤ (k.choose 6:ℚ)*(k:ℚ)^3 by positivity)
  nlinarith only [r,e]

theorem isolated_large (k x : ℕ) (hk : 40 ≤ k) (hx : 63 ≤ x) :
    bipartiteCount k x (x+4) ≤ k*bipartiteCount k (x+1) (x+2) := by
  let T := fun l => (k.choose l:ℚ)*groupGain k x l
  let B : ℚ := (k.choose 5:ℚ)*k^4*32*6^x
  have low (l : ℕ) (hl : l < 6) : -B ≤ T l := by
    have h := mul_le_mul_of_nonneg_left (worst_loss k x l (by omega))
      (Nat.cast_nonneg (α := ℚ) (k.choose l))
    have c : (k.choose l:ℚ) ≤ k.choose 5 := by exact_mod_cast choose_low k l hk (by omega)
    have v := mul_le_mul c (small_mass x l (by omega)) (mass_nn _ _) (by positivity)
    have e := mul_le_mul_of_nonneg_left v (show 0 ≤ (k:ℚ)^4 by positivity)
    dsimp [T,B]
    nlinarith only [h,e]
  have high (l : ℕ) (hl : 6 ≤ l) (hle : l ≤ k) :
      (k.choose l:ℚ)*k^3/32*mass x l ≤ T l := by
    have eq := mul_le_mul_of_nonneg_left (large_group_gain k x l hk hl hle)
      (Nat.cast_nonneg (α := ℚ) (k.choose l))
    dsimp [T,mass]
    linarith
  have six := high 6 (by decide) (by omega)
  have money := mul_le_mul_of_nonneg_left (six_mass x (by omega))
    (show 0 ≤ (k.choose 6:ℚ)*k^3/32 by positivity)
  have pay := reserve k x hk hx
  have small := Finset.sum_le_sum (s := Finset.range 6) (fun i hi => low i (by simpa using hi))
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at small
  have rest : T 6 ≤ ∑ i ∈ Finset.range (k-5), T (6+i) := by
    have bound := Finset.single_le_sum (f := fun i => T (6+i)) (fun i hi => by
      have hi' := Finset.mem_range.mp hi
      exact (mul_nonneg (by positivity) (mass_nn x (6+i))).trans
        (high (6+i) (by omega) (by omega))) (show 0 ∈ Finset.range (k-5) by simp; omega)
    simpa using bound
  have hp : (0:ℚ) ≤ ∑ l ∈ Finset.range (k+1), T l := by
    rw [show k+1 = 6+(k-5) by omega, Finset.sum_range_add]
    dsimp [B] at small
    nlinarith only [small,rest,six,money,pay]
  have h := gain_decomposition k x
  change _ = ∑ l ∈ Finset.range (k+1), T l at h
  rw [← h] at hp
  exact_mod_cast sub_nonneg.mp hp

theorem isolated_count (k x : ℕ) (hk : 5 ≤ k) (hx : 63 ≤ x) :
    bipartiteCount k x (x+4) ≤ k*bipartiteCount k (x+1) (x+2) := by
  by_cases h : k < 40
  · exact SmallPalette.isolated_small k x hk h hx
  · exact isolated_large k x (by omega) hx

#print axioms isolated_large
#print axioms isolated_count
end Davies.Palette

namespace Davies

-- Both exceptional graphs, with their pure-permutation addenda included.
theorem exceptional_bounds (s k : ℕ) (hs : 32 ≤ s) (hk : 5 ≤ k) :
    (k^(4*s+2)-k*bipartiteCount k (2*s) (2*s+1)+2*s*(2*s+1) ≤ constructionSize (4*s+2) k) ∧
    (k^(4*s+2)-(bipartiteCount k s (s+1))^2+2*s*(s+1) ≤ constructionSize (4*s+2) k) := by
  have pair := two_block_count k s (by omega)
  simp only [← count_eq_graphCount] at pair
  have iso := Palette.isolated_count k (2*s-1) hk (by omega)
  rw [show 2*s-1+4=2*s+3 by omega,show 2*s-1+1=2*s by omega,
    show 2*s-1+2=2*s+1 by omega] at iso
  have lp : leftPart (4*s+2) = 2*s-1 := by unfold leftPart; split <;> (try split) <;> omega
  simp only [constructionSize,lp,show 4*s+2-(2*s-1)=2*s+3 by omega,if_neg (by omega : k ≠ 3)]
  have prod : (2*s-1)*(2*s+3) = 4*s*s+4*s-3 := by
    rw [Nat.sub_mul]
    simp only [Nat.one_mul]
    rw [show 2*s*(2*s+3) = 4*s*s+4*s+2*s by ring]; omega
  constructor
  · apply Nat.add_le_add (Nat.sub_le_sub_left iso _) _
    rw [prod]; apply Nat.le_sub_of_add_le; nlinarith
  · apply Nat.add_le_add (Nat.sub_le_sub_left pair _) _
    rw [prod]; apply Nat.le_sub_of_add_le; nlinarith

end Davies
