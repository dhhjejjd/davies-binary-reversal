import GroupCounting
import Mathlib.Tactic.IntervalCases

namespace Davies.Palette

theorem onto_time_minor (a b i j : ℕ) (hab : a ≤ b) (hij : i ≤ j) :
    ontoWords a j * ontoWords b i ≤ ontoWords a i * ontoWords b j := by
  induction a generalizing b i j with
  | zero =>
    by_cases e : j = 0
    · have : i = 0 := by omega
      simp [e,this]
    · simp [ontoWords,e]
  | succ a ih =>
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
    rcases hij.eq_or_lt with rfl | h
    · rfl
    cases i with
    | zero => simp [ontoWords]
    | succ i =>
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      have ab : a ≤ b := by omega
      have H : (ontoWords a j + ontoWords a (j+1))*(ontoWords b i + ontoWords b (i+1)) ≤
          (ontoWords a i + ontoWords a (i+1))*(ontoWords b j + ontoWords b (j+1)) := by
        nlinarith only [ih b i j ab (by omega), ih b i (j+1) ab (by omega),
          ih b (i+1) j ab (by omega), ih b (i+1) (j+1) ab (by omega)]
      simp only [ontoWords]
      nlinarith only [Nat.mul_le_mul_left ((i+1)*(j+1)) H]

theorem exchange_sides (k a b : ℕ) : bipartiteCount k a b = bipartiteCount k b a := by
  let swap {L R C : Type} (p : Bicol L R C) : Bicol R L C :=
    ⟨p.val.swap, fun i j => Ne.symm (p.property j i)⟩
  let e : Bicol (Fin a) (Fin b) (Fin k) ≃ Bicol (Fin b) (Fin a) (Fin k) :=
    ⟨swap,swap,fun _ => rfl,fun _ => rfl⟩
  simpa only [count_eq_graphCount,graphCount] using Nat.card_congr e

private def group (k a b l i : ℕ) : ℚ :=
  (l.choose i:ℚ) * ontoWords a i * ontoWords b (l-i) * ((k:ℚ)-i)

private theorem extend_right (k a b : ℕ) :
    (bipartiteCount k a (b+1):ℚ) =
      ∑ l ∈ Finset.range (k+1), (k.choose l:ℚ)*∑ i ∈ Finset.range (l+1), group k a b l i := by
  rw [baseCount]
  have inner (i : ℕ) (hi : i ≤ k) : ((k-i:ℕ):ℚ)^(b+1) =
      choices (k-i) b (fun _ => (k:ℚ)-i) := by
    rw [pow_succ, ← free, ← Nat.cast_sub hi]
    unfold choices
    simp [Finset.sum_mul]
  unfold choices
  trans ∑ i ∈ Finset.range (k+1), ∑ j ∈ Finset.range (k-i+1),
      (k.choose i:ℚ)*ontoWords a i*((k-i).choose j * (ontoWords b j:ℚ) * ((k:ℚ)-i))
  · apply Finset.sum_congr rfl
    intro i hi
    dsimp only
    rw [inner _ (by simpa using hi),choices,Finset.mul_sum]
  rw [triangle]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have eq : (k.choose l:ℚ)*l.choose i = (k.choose i:ℚ)*(k-i).choose (l-i) := by
    exact_mod_cast Nat.choose_mul (by simpa using hi : i ≤ l)
  unfold group
  linear_combination -(ontoWords a i:ℚ)*(ontoWords b (l-i):ℚ)*((k:ℚ)-i)*eq

private theorem group_order (k a b l : ℕ) (hab : a ≤ b) :
    ∑ i ∈ Finset.range (l+1), group k b a l i ≤
      ∑ i ∈ Finset.range (l+1), group k a b l i := by
  let d := fun i => group k a b l i - group k b a l i
  have pos (i : ℕ) (hi : i ≤ l) : 0 ≤ d i + d (l-i) := by
    let j := l-i
    have flip : l-(l-i)=i := by omega
    have eq : d i+d (l-i) = (l.choose i:ℚ)*
        ((ontoWords a i:ℚ)*ontoWords b j-ontoWords a j*(ontoWords b i:ℚ))*((j:ℚ)-i) := by
      dsimp [d,group,j]
      rw [Nat.choose_symm hi,flip]
      ring
    rw [eq,mul_assoc]
    apply mul_nonneg (by positivity)
    rcases le_total i j with h | h
    · exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast onto_time_minor a b i j hab h))
        (sub_nonneg.mpr (by exact_mod_cast h))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (by exact_mod_cast onto_time_minor a b j i hab h))
        (sub_nonpos.mpr (by exact_mod_cast h))
  have H := Finset.sum_nonneg (s := Finset.range (l+1)) (fun i hi => pos i (by simpa using hi))
  have flip := Finset.sum_range_reflect d (l+1)
  simp only [Nat.add_one_sub_one] at flip
  rw [Finset.sum_add_distrib,flip] at H
  dsimp only [d] at H
  rw [Finset.sum_sub_distrib] at H
  linarith

theorem bipartite_balance_step (k a b : ℕ) (hab : a ≤ b) :
    bipartiteCount k (a+1) b ≤ bipartiteCount k a (b+1) := by
  rw [exchange_sides k (a+1) b]
  have h := Finset.sum_le_sum (s := Finset.range (k+1)) fun l _ =>
    mul_le_mul_of_nonneg_left (group_order k a b l hab) (Nat.cast_nonneg (α := ℚ) (k.choose l))
  rw [← extend_right,← extend_right] at h
  exact_mod_cast h

theorem bipartite_balance (k n a l : ℕ) (ha : a ≤ l) (hl : 2*l ≤ n) :
    bipartiteCount k l (n-l) ≤ bipartiteCount k a (n-a) := by
  induction l, ha using Nat.le_induction with
  | base => rfl
  | succ l _ ih =>
    have h := bipartite_balance_step k l (n-(l+1)) (by omega)
    rw [show n-(l+1)+1=n-l by omega] at h
    exact h.trans (ih (by omega))

#print axioms bipartite_balance

private theorem one_color (x : ℕ) : ontoWords (x+1) 1 = 1 := by
  induction x with
  | zero => rfl
  | succ x ih => change 1*(0+ontoWords (x+1) 1)=1; omega

private theorem two_colors (x : ℕ) : ontoWords (x+1) 2 + 2 = 2^(x+1) := by
  induction x with
  | zero => rfl
  | succ x ih =>
    change 2*(ontoWords (x+1) 1 + ontoWords (x+1) 2)+2 = 2^((x+1)+1)
    rw [one_color,pow_succ]
    omega

theorem three_count (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    bipartiteCount 3 a b + 6 = 3*(2^a+2^b) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  rw [bipartite_palette_sum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  have z : ontoWords (a+1) 0 = 0 := rfl
  norm_num [z,one_color,zero_pow hb.ne']
  linarith [two_colors a]

theorem three_balance (n a l : ℕ) (ha : 0 < a) (hal : a ≤ l) (hl : 2*l ≤ n) :
    bipartiteCount 3 l (n-l)+(n-a) ≤ bipartiteCount 3 a (n-a)+(n-l) := by
  induction l, hal using Nat.le_induction with
  | base => rfl
  | succ l h ih =>
    have e₁ := three_count (l+1) (n-(l+1)) (by omega) (by omega)
    have e₂ := three_count l (n-l) (by omega) (by omega)
    have p : 2^(l+1) ≤ 2^(n-(l+1)) := Nat.pow_le_pow_right (by decide) (by omega)
    have pos : 0 < 2^l := by positivity
    have power : 2^(n-l) = 2^(n-(l+1))*2 := by conv_lhs => rw [show n-l=(n-(l+1))+1 by omega,pow_succ]
    rw [power] at e₂
    rw [pow_succ] at e₁ p
    have smaller := ih (by omega)
    omega

theorem nearest_split (n : ℕ) (hn : 7 ≤ n) :
    2 ≤ leftPart n ∧ leftPart n < n-leftPart n ∧ Nat.Coprime (leftPart n) (n-leftPart n) := by
  let a := leftPart n
  let b := n-a
  have shape : (b = a+1) ∨ (b=a+2 ∧ a%2=1) ∨ (b=a+4 ∧ a%2=1) := by
    dsimp [a,b,leftPart]; split <;> (try split) <;> omega
  have ha : 2 ≤ a := by dsimp [a,leftPart]; split <;> (try split) <;> omega
  refine ⟨ha,by change a < b; omega,?_⟩
  change Nat.gcd a b = 1
  have da := Nat.gcd_dvd_left a b
  have db := Nat.gcd_dvd_right a b
  have dd := Nat.dvd_sub db da
  have bound := Nat.le_of_dvd (by omega : 0 < b-a) dd
  have small : Nat.gcd a b ≤ 4 := by omega
  generalize Nat.gcd a b = g at *
  interval_cases g <;> omega

theorem left_le_nearest {a b : ℕ} (hab : a < b) (hc : Nat.Coprime a b) :
    a ≤ leftPart (a+b) := by
  have notEven : ¬ (2 ∣ a ∧ 2 ∣ b) := by
    rintro ⟨ha,hb⟩
    have both := Nat.dvd_gcd ha hb
    rw [hc] at both
    omega
  unfold leftPart
  split <;> (try split) <;> omega

theorem coprime_split_bound (n k a b : ℕ) (hn : 7 ≤ n) (hk : 3 ≤ k) (ha : 0 < a)
    (hab : a < b) (hsum : a+b=n) (hc : Nat.Coprime a b) :
    k^n-bipartiteCount k a b+(if k=3 then b else a*b) ≤ constructionSize n k := by
  have h := left_le_nearest hab hc
  rw [hsum] at h
  obtain ⟨_,hm,_⟩ := nearest_split n hn
  have half : 2*leftPart n ≤ n := by omega
  have allMaps (u v : ℕ) : bipartiteCount k u v ≤ k^(u+v) := by
    rw [count_eq_graphCount,graphCount]
    have bound := Nat.card_le_card_of_injective (@Subtype.val _ (fun p : (Fin u → Fin k) ×
      (Fin v → Fin k) => ∀ i j, p.1 i ≠ p.2 j)) Subtype.val_injective
    simpa [pow_add] using bound
  have aBound := allMaps a b
  rw [hsum] at aBound
  by_cases eq : k=3
  · subst k
    have cmp := three_balance n a (leftPart n) ha h half
    rw [show n-a=b by omega] at cmp
    simp only [constructionSize,if_true]
    omega
  · have cmp := bipartite_balance k n a (leftPart n) h half
    rw [show n-a=b by omega] at cmp
    simp only [constructionSize,if_neg eq]
    apply Nat.add_le_add (Nat.sub_le_sub_left cmp _)
    have prod := Nat.mul_le_mul_left (leftPart n-a) (show a ≤ n-leftPart n by omega)
    zify [show a ≤ leftPart n by omega,show leftPart n ≤ n by omega] at prod ⊢
    zify at hsum
    nlinarith

#print axioms coprime_split_bound
end Davies.Palette
