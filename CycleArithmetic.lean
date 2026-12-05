import MixedBound
import CycleCertificate
import KernelCounts
import Balance
import GroupCounting

namespace Davies.CycleArithmetic
open Machine Palette

/-- One more vertex on each side, with an old vertex on each side. -/
theorem add_pair (k a b : ℕ) (hk : 3≤k) (ha : 0<a) (hb : 0<b) :
    bipartiteCount k (a+1) (b+1) ≤ ((k-1)*(k-2)+1)*bipartiteCount k a b := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  suffices H : (bipartiteCount k (a+1) (d+1+1) : ℚ) ≤
      (((k-1)*(k-2)+1 : ℕ):ℚ)*bipartiteCount k a (d+1) by exact_mod_cast H
  rw [baseCount,baseCount,add_point]
  unfold choices
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  by_cases iz : i=0
  · subst i
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    simp [ontoWords]
  have ik : i≤k := by simpa using hi
  let j := k-i
  have e : j+i=k := Nat.sub_add_cancel ik
  have nj : k-(i+1)=j-1 := by dsimp [j]; omega
  have term : i*j^(d+2)+j*(j-1)^(d+2) ≤ ((k-1)*(k-2)+1)*j^(d+1) := by
    cases u : j with
    | zero => simp
    | succ r =>
      simp only [Nat.add_one_sub_one]
      have bound : i*(r+1)+r^2 ≤ (k-1)*(k-2)+1 := by
        have s : (k-2)*(r+1) ≤ (k-2)*(k-1) := Nat.mul_le_mul_left _ (by omega)
        zify [show 1≤k by omega,show 2≤k by omega] at s ⊢
        zify at e u
        nlinarith
      have grow := Nat.pow_le_pow_left (Nat.le_succ r) d
      calc
        _ ≤ (i*(r+1)+r^2)*(r+1)^(d+1) := by
          simp only [pow_add,pow_one]
          nlinarith only [Nat.mul_le_mul_left ((r+1)*r^2) grow]
        _ ≤ _ := Nat.mul_le_mul_right _ bound
  dsimp only
  rw [nj]
  change _ * ((i:ℚ)*(j:ℚ)^(d+2)+(j:ℚ)*((j-1:ℕ):ℚ)^(d+2)) ≤ _
  have rat : (i:ℚ)*(j:ℚ)^(d+2)+(j:ℚ)*((j-1:ℕ):ℚ)^(d+2) ≤
      (((k-1)*(k-2)+1:ℕ):ℚ)*(j:ℚ)^(d+1) := by exact_mod_cast term
  exact (mul_le_mul_of_nonneg_left rat (show 0 ≤ (k.choose i:ℚ)*ontoWords a i by positivity)).trans_eq (by dsimp [j]; ring)

private theorem square_part (j : ℕ) : j^2 ≤ 3^j := by
  induction j with
  | zero => decide
  | succ j ih =>
    by_cases h : j<2
    · interval_cases j <;> decide
    rw [pow_succ 3]
    nlinarith [Nat.mul_le_mul_left j (by omega : 2≤j)]

theorem partition_square (h : ℕ) : partitionProduct h ^ 2 ≤ 3^h := by
  induction h using Nat.strong_induction_on with
  | h h ih =>
    cases h with
    | zero => simp [partitionProduct]
    | succ h =>
      rw [partitionProduct]
      obtain ⟨i,hi,eq⟩ := Finset.exists_mem_eq_sup _ (show (Finset.range (h+1)).Nonempty from ⟨0,by simp⟩)
        (fun j => (j+1)*partitionProduct (h-j))
      rw [eq,mul_pow]
      have le := Nat.mul_le_mul (square_part (i+1)) (ih (h-i) (by omega))
      rw [← pow_add,show i+1+(h-i)=h+1 by simp at hi; omega] at le
      exact le

theorem ring_cube (v t : ℕ) (hv : 2≤v) (ht : 2≤t) :
    (v^3-v)^t ≤ cycleColorings (v+1) t ^ 3 := by
  by_cases ev : Even t
  · have eq : cycleColorings (v+1) t = v^t+v := by
      simp only [cycleColorings,Nat.add_one_sub_one,ev.neg_one_pow,one_mul]
      exact congrArg Int.toNat (by push_cast; rfl : (v:ℤ)^t+v = ((v^t+v:ℕ):ℤ))
    rw [eq]
    calc
      _ ≤ (v^3)^t := Nat.pow_le_pow_left (Nat.sub_le _ _) _
      _ = (v^t)^3 := by rw [← pow_mul,← pow_mul,Nat.mul_comm]
      _ ≤ _ := Nat.pow_le_pow_left (by omega) _
  · have odd := Nat.not_even_iff_odd.mp ev
    have ht' : 3≤t := by
      obtain ⟨m,hm⟩ := odd
      omega
    have lower : v^(t-3)*(v^3-v) ≤ cycleColorings (v+1) t := by
      have eq : cycleColorings (v+1) t = v^t-v := by
        simp only [cycleColorings,Nat.add_one_sub_one,odd.neg_one_pow,neg_one_mul,← sub_eq_add_neg]
        rw [← Nat.cast_pow,Int.toNat_sub]
      rw [eq, Nat.mul_sub,← pow_add,Nat.sub_add_cancel ht']
      have h := Nat.mul_le_mul_right v (Nat.one_le_pow (t-3) v (by omega))
      omega
    calc
      _ = (v^3-v)^(t-3)*(v^3-v)^3 := by rw [← pow_add,Nat.sub_add_cancel ht']
      _ ≤ (v^3)^(t-3)*(v^3-v)^3 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
      _ = (v^(t-3)*(v^3-v))^3 := by rw [mul_pow,← pow_mul,← pow_mul,Nat.mul_comm 3]
      _ ≤ _ := Nat.pow_le_pow_left lower _

private theorem star (k b : ℕ) : bipartiteCount k 1 b=k*(k-1)^b := by
  apply Nat.cast_injective (R := ℚ)
  rw [baseCount,show 1=0+1 by rfl,add_point]
  simp [choices,ontoWords,mul_ite,ite_mul]

private def anchor (x n : ℕ) :=
  let l := leftPart n
  (x+3)*(x+2)*((x+2)*(x+1)+1)^(l-1)*(x+2)^(n-2*l)

private theorem paired_bound (x l d : ℕ) :
    bipartiteCount (x+3) (l+1) (l+1+d) ≤
      (x+3)*(x+2)*((x+2)*(x+1)+1)^l*(x+2)^d := by
  induction l with
  | zero => rw [star]; simp; apply le_of_eq; ring
  | succ l ih =>
    have h := add_pair (x+3) (l+1) (l+1+d) (by omega) (by omega) (by omega)
    rw [show l+1+d+1=l+1+1+d by omega] at h
    apply h.trans
    simp only [show x+3-1=x+2 by omega,show x+3-2=x+1 by omega]
    exact (Nat.mul_le_mul_left _ ih).trans_eq (by rw [pow_succ]; ring)

def reserve (n : ℕ) := 3^((n+1)/2)

private theorem anchor_cube (x n : ℕ) (hn : 31≤n) :
    (anchor x n+reserve n)^3 ≤ ((x+1)*(x+2)*(x+3))^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hi : n<35
    · exact CycleCertificate.four_bases x n (leftPart n) (by interval_cases n <;> decide)
    let m := n-4
    have hm : 31≤m := by dsimp [m]; omega
    have eq : n=m+4 := by dsimp [m]; omega
    have ind := ih m (by dsimp [m]; omega) hm
    let q := (x+2)*(x+1)+1
    let B := (x+1)*(x+2)*(x+3)
    have shift : leftPart (m+4)=leftPart m+2 := by
      unfold leftPart
      split_ifs <;> omega
    have lpos := (nearest_split m (by omega)).1
    have hanchor : anchor x (m+4)=anchor x m*q^2 := by
      dsimp only [anchor]
      rw [shift,show leftPart m+2-1=(leftPart m-1)+2 by omega,
        show m+4-2*(leftPart m+2)=m-2*leftPart m by omega,pow_add]
      dsimp [q]; ring
    have hr : reserve (m+4)=reserve m*9 := by
      unfold reserve
      rw [show (m+4+1)/2=(m+1)/2+2 by omega,pow_add]; rfl
    have q3 : q^3 ≤ B^2 := by
      dsimp [q,B]; ring_nf; omega
    have q9 : 9≤q^2 := by dsimp [q]; ring_nf; omega
    have step : anchor x (m+4)+reserve (m+4) ≤ (anchor x m+reserve m)*q^2 := by
      rw [hanchor,hr,add_mul]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ q9) _
    rw [eq,pow_add]
    calc
      _ ≤ ((anchor x m+reserve m)*q^2)^3 := Nat.pow_le_pow_left step _
      _ = (anchor x m+reserve m)^3*(q^3)^2 := by ring
      _ ≤ B^m*(B^2)^2 := Nat.mul_le_mul ind (Nat.pow_le_pow_left q3 _)
      _ = _ := by ring

theorem large_gap (x n : ℕ) (hn : 31≤n) :
    (bipartiteCount (x+3) (leftPart n) (n-leftPart n)+reserve n)^3 ≤
    ((x+1)*(x+2)*(x+3))^n := by
  have ⟨hl,hr,_⟩ := nearest_split n (by omega)
  have h := paired_bound x (leftPart n-1) (n-2*leftPart n)
  rw [show leftPart n-1+1=leftPart n by omega,
      show leftPart n+(n-2*leftPart n)=n-leftPart n by omega] at h
  exact (Nat.pow_le_pow_left (Nat.add_le_add_right h (reserve n)) 3).trans (anchor_cube x n hn)

private theorem le_reserve {c h : ℕ} (H : c^2≤3^h) : c≤reserve h := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
  unfold reserve
  rw [← pow_mul]
  exact H.trans (Nat.pow_le_pow_right (by decide) (by omega))

private theorem order_allowance {a n : ℕ} (han : a≤n) :
    a*partitionProduct (n-a)≤reserve n := by
  apply le_reserve
  rw [mul_pow]
  have h := Nat.mul_le_mul (square_part a) (partition_square (n-a))
  simpa [← pow_add,Nat.add_sub_of_le han] using h

private theorem cube_lower (x n a t : ℕ) (ht : 2≤t) (dvd : t∣a) (han : a≤n) :
    ((x+1)*(x+2)*(x+3))^n ≤ ((x+3)^(n-a)*cycleColorings (x+3) t^(a/t))^3 := by
  let B := (x+1)*(x+2)*(x+3)
  have eq : (x+2)^3-(x+2)=B := by dsimp [B]; ring_nf; omega
  have H := ring_cube (x+2) t (by omega) ht
  rw [eq] at H
  have one : B≤(x+3)^3 := by dsimp [B]; ring_nf; omega
  have free := Nat.pow_le_pow_left one (n-a)
  have active := Nat.pow_le_pow_left H (a/t)
  rw [← pow_mul,Nat.mul_div_cancel' dvd] at active
  calc
    _ = B^(n-a)*B^a := by rw [← pow_add,Nat.sub_add_cancel han]
    _ ≤ ((x+3)^3)^(n-a)*(cycleColorings (x+3) t^3)^(a/t) := Nat.mul_le_mul free active
    _ = _ := by simp only [mul_pow,← pow_mul,Nat.mul_comm 3]

private def fastSize (n k : ℕ) := k^n - KernelCounts.count k (leftPart n) (n-leftPart n) +
  (if k=3 then n-leftPart n else leftPart n*(n-leftPart n))

private theorem fast_eq (n k : ℕ) (hn : n<31) (hk : k<n) : fastSize n k=constructionSize n k := by
  have hl : leftPart n<64 := by unfold leftPart; split_ifs <;> omega
  simp only [constructionSize,fastSize,KernelCounts.count_eq k _ _ (by omega) hl]

private def smallCheck (n k : ℕ) := let target := fastSize n k
  decide (k^n-(k-1)^n ≤ target ∧ k^n-(k-1)^2*k^(n-2)+1 ≤ target) &&
  (List.range (n+1)).all fun a => (List.range (a+1)).all fun t =>
    decide (2≤t ∧ t∣a → k^n-k^(n-a)*cycleColorings k t^(a/t)+a*reserve (n-a) ≤ target)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem smallCertificate : ∀ n k : Fin 31, 7≤n.val → 3≤k.val → k.val<n.val →
    smallCheck n.val k.val=true := by decide +kernel

/-- The first three arithmetic fields of NumericalUpper, on their full parameter domain. -/
theorem ordinary_bounds (n k : ℕ) (hn : 7≤n) (hk : 3≤k) (hkn : k<n) :
    (∀ a t, 2≤t → t∣a → 2≤a → a≤n →
      k^n-k^(n-a)*cycleColorings k t^(a/t)+a*partitionProduct (n-a) ≤ constructionSize n k) ∧
    k^n-(k-1)^n ≤ constructionSize n k ∧
    k^n-(k-1)^2*k^(n-2)+1 ≤ constructionSize n k := by
  by_cases small : n<31
  · have c := smallCertificate ⟨n,small⟩ ⟨k,by omega⟩ hn hk hkn
    change smallCheck n k=true at c
    simp only [smallCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
      List.mem_range,fast_eq n k small hkn] at c
    refine ⟨?_,c.1⟩
    intro a t ht dvd ha han
    have h := c.2 a (by omega) t (by have := Nat.le_of_dvd (by omega : 0<a) dvd; omega) ⟨ht,dvd⟩
    exact (Nat.add_le_add_left (Nat.mul_le_mul_left a (le_reserve (partition_square _))) _).trans h
  obtain ⟨x,rfl⟩ : ∃ x, k=x+3 := ⟨k-3,by omega⟩
  let F := bipartiteCount (x+3) (leftPart n) (n-leftPart n)
  have gap := large_gap x n (by omega)
  have tree : F+reserve n≤(x+2)^n := by
    apply (Nat.pow_le_pow_iff_left (by decide : 3≠0)).mp
    apply gap.trans
    rw [← pow_mul,Nat.mul_comm n 3,pow_mul]
    exact Nat.pow_le_pow_left (by ring_nf; omega) _
  have total : (x+2)^n ≤ (x+3)^n := Nat.pow_le_pow_left (by omega) _
  have res : 1≤reserve n := Nat.one_le_pow _ _ (by decide)
  have common {P c : ℕ} (h : F+reserve n≤P) (hc : c≤reserve n) :
      (x+3)^n-P+c ≤ constructionSize n (x+3) := by
    have fit := tree.trans total
    change _ ≤ (x+3)^n-F+_
    omega
  simp only [show x+3-1=x+2 by omega]
  refine ⟨?_,?_,?_⟩
  · intro a t ht dvd _ han
    exact common ((Nat.pow_le_pow_iff_left (by decide : 3≠0)).mp
      (gap.trans (cube_lower x n a t ht dvd han))) (order_allowance han)
  · simpa using common (c:=0) tree (Nat.zero_le _)
  · apply common _ res
    apply tree.trans
    have split : (x+2)^n=(x+2)^2*(x+2)^(n-2) := by rw [← pow_add]; congr 1; omega
    rw [split]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

#print axioms ordinary_bounds
end Davies.CycleArithmetic
