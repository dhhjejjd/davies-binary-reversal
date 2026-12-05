import SmallOutside
import SingularPair
import GeneratedWitness
import CycleArithmetic

namespace Davies
open Machine Function Equiv.Perm

/-- Integer expression used for a cross-cycle collision, including the
three-color correction when at most one state lies outside the two cycles. -/
def crossUpper (n k a b : ℕ) :=
  let g := a.gcd b
  let h := n-(a+b)
  k^n - k^h*bipartiteCount k (a/g) (b/g)^g +
    (if k=3 ∧ g=1 ∧ h≤1 then max a b else a.lcm b * partitionProduct h)

private theorem crossUpper_comm (n k a b : ℕ) : crossUpper n k a b = crossUpper n k b a := by
  simp only [crossUpper]
  simp only [Nat.gcd_comm a b,Nat.add_comm a b,Nat.lcm_comm a b,max_comm a b,
    Palette.exchange_sides k (a/(b.gcd a)) (b/(b.gcd a))]

/-- Four purely numerical obligations at one parameter pair. -/
structure NumericalUpper (n k : ℕ) : Prop where
  permutations : k^n-(k-1)^n ≤ constructionSize n k
  singular : k^n-(k-1)^2*k^(n-2)+1 ≤ constructionSize n k
  same : ∀ a t, 2≤t → t∣a → 2≤a → a≤n →
    k^n-k^(n-a)*cycleColorings k t^(a/t) + a*partitionProduct (n-a) ≤ constructionSize n k
  cross : ∀ a b, 0<a → a≤b → a+b≤n → crossUpper n k a b ≤ constructionSize n k

private theorem mixed_of_numerical {n k : ℕ} (M : Machine (Fin n) (Fin k))
    (N : NumericalUpper n k) (hk : 0<k) (p : Bool)
    (bij : Bijective (M.step p)) (sing : ¬Injective (M.step (!p))) :
    M.reachableColors.card ≤ constructionSize n k := by
  classical
  let π : Equiv.Perm (Fin n) := Equiv.ofBijective _ bij
  have eq : M.step p=π := rfl
  have pair : ∃ u v, M.step (!p) u=M.step (!p) v ∧ u≠v := by
    by_contra! noPair
    exact sing (fun q r same => noPair q r same)
  obtain ⟨u,v,merge,ne⟩ := pair
  let a := minimalPeriod π u
  let b := minimalPeriod π v
  have pos (w : Fin n) : 0<minimalPeriod π w := by
    apply minimalPeriod_pos_of_mem_periodicPts
    exact ⟨orderOf π,orderOf_pos π,by change (π^orderOf π) w=w; rw [pow_orderOf_eq_one]; rfl⟩
  have bound := mixed_collision_bound π eq u v ne merge hk
  have dim := collision_dimension π u v
  by_cases same : π.SameCycle u v
  · rw [if_pos same] at bound dim
    obtain ⟨t,ht,dvd,h⟩ := bound
    have ha := Nat.le_of_dvd (pos u) dvd
    exact h.trans (N.same _ _ ht dvd (ht.trans ha) (by omega))
  · rw [if_neg same] at bound dim
    have fit : a+b≤n := by dsimp [a,b]; omega
    have compare : crossUpper n k a b ≤ constructionSize n k := by
      by_cases ab : a≤b
      · exact N.cross a b (pos u) ab fit
      · rw [crossUpper_comm]
        exact N.cross b a (pos v) (by omega) (by omega)
    apply le_trans _ compare
    simp only [crossUpper]
    split
    next special =>
      obtain ⟨rfl,cop,small⟩ := special
      simp only [cop,Nat.div_one,pow_one]
      exact three_small_outside π eq u v same cop small merge
    next => exact bound

theorem orbit_upper_of_numerical {n k : ℕ} (hn : 7≤n) (hk : 3≤k)
    (bounds : NumericalUpper n k) (M : Machine (Fin n) (Fin k)) (hout : Surjective M.out) :
    M.reachableColors.card ≤ constructionSize n k := by
  classical
  have classify (p : Bool) : Injective (M.step p) ∨ ¬Injective (M.step p) := Classical.em _
  rcases classify false with left | left <;> rcases classify true with right | right
  · cases k with
    | zero => omega
    | succ c =>
      have sur (p : Bool) : Surjective (M.step p) := by
        cases p
        · exact (Finite.injective_iff_bijective.mp left).2
        · exact (Finite.injective_iff_bijective.mp right).2
      exact (permutation_pair_bound M sur hout).trans (by simpa using bounds.permutations)
  · exact mixed_of_numerical M bounds (by omega) false (Finite.injective_iff_bijective.mp left) right
  · exact mixed_of_numerical M bounds (by omega) true (Finite.injective_iff_bijective.mp right) left
  · cases k with
    | zero => omega
    | succ c =>
      have sing (p : Bool) : ¬Injective (M.step p) := by cases p <;> assumption
      exact (both_singular_bound M (by omega) sing).trans (by simpa using bounds.singular)

theorem optimal_of_numerical_upper {n k : ℕ} (hn : 7≤n) (hk : 3≤k) (hkn : k<n)
    (bounds : NumericalUpper n k) : Optimal n k := by
  refine ⟨?_,attained_lower_bound hn hk hkn⟩
  intro M eligible
  exact ⟨M.reachableColors.card,orbit_upper_of_numerical hn hk bounds M eligible.2.1,
    (M.exact_reverse_size eligible.1).1⟩

/-- Reduction to a single numerical premise. -/
theorem optimal_of_cross_upper {n k : ℕ} (hn : 7≤n) (hk : 3≤k) (hkn : k<n)
    (cross : ∀ a b, 0<a → a≤b → a+b≤n → crossUpper n k a b ≤ constructionSize n k) :
    Optimal n k := by
  obtain ⟨same,permutations,singular⟩ := CycleArithmetic.ordinary_bounds n k hn hk hkn
  exact optimal_of_numerical_upper hn hk hkn ⟨permutations,singular,same,cross⟩

#print axioms optimal_of_cross_upper
#print axioms optimal_of_numerical_upper
end Davies
