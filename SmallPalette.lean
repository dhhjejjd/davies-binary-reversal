import Surjections
import PaletteCertificate
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Davies.SmallPalette

open Palette

private def mu (i : ℕ) (h : Fin 40) : ℤ :=
  (-1 : ℤ)^(i-h.val) * (Nat.fast_choose i h.val : ℤ)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem init_mu : ∀ i : Fin 40, (∑ h, mu i h) = (ontoWords 0 i : ℤ) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem step_mu : ∀ i h : Fin 40,
    (h.val : ℤ)*mu i h = (i.val : ℤ)*(mu i h + mu (i.val-1) h) := by
  decide +kernel

private theorem onto_step (x i : ℕ) :
    ontoWords (x+1) i = i*(ontoWords x i + ontoWords x (i-1)) := by
  cases i with
  | zero => simp [ontoWords]
  | succ i => simp [ontoWords,Nat.add_comm]

private theorem onto_eval (x : ℕ) (i : Fin 40) :
    (ontoWords x i : ℤ) = ∑ h : Fin 40, mu i h * (h.val : ℤ)^x := by
  induction x generalizing i with
  | zero => simpa using (init_mu i).symm
  | succ x ih =>
    let j : Fin 40 := ⟨i.val-1, by omega⟩
    rw [onto_step, Nat.cast_mul, Nat.cast_add, ih i, ih j]
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro h _
    rw [pow_succ, ← add_mul, ← mul_assoc]
    change _*(mu i h+mu (i.val-1) h)*_ = _
    rw [← step_mu]
    ring

private abbrev Ind (k : ℕ) := Fin (k+1) × Fin 40

private def base {k : ℕ} (p : Ind k) := p.2.val*(k-p.1.val)

private def coeff (k : ℕ) (p : Ind k) : ℤ :=
  let j := ((k-p.1.val : ℕ) : ℤ)
  (k.choose p.1.val : ℤ) * mu p.1.val p.2 * j^2 * ((k:ℤ)*p.2.val-j^2)

private theorem eval_bip (k x d e : ℕ) (hk : k < 40) :
    (bipartiteCount k (x+d) (x+e) : ℤ) =
    ∑ p : Ind k, (k.choose p.1.val : ℤ) * mu p.1.val p.2 *
      (p.2.val : ℤ)^d * ((k-p.1.val : ℕ) : ℤ)^e * (base p : ℤ)^x := by
  rw [bipartite_palette_sum, ← Fin.sum_univ_eq_sum_range, Fintype.sum_prod_type]
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  let i' : Fin 40 := ⟨i.val,by omega⟩
  rw [show (ontoWords (x+d) i.val : ℤ) = _ from onto_eval (x+d) i']
  rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h _
  simp only [base,i',Nat.cast_mul,pow_add,mul_pow]
  ring

theorem diff_eval (k x : ℕ) (hk : k < 40) :
    (k:ℤ)*bipartiteCount k (x+1) (x+2) - bipartiteCount k x (x+4) =
    ∑ p : Ind k, coeff k p * (base p : ℤ)^x := by
  rw [eval_bip k x 1 2 hk, show (bipartiteCount k x (x+4):ℤ) = _ from eval_bip k x 0 4 hk,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  simp only [coeff, pow_one, pow_zero]
  ring

private def fiber (k b : ℕ) :=
  ∑ p : Ind k, if base p = b then coeff k p else 0

private def weights (k : ℕ) :=
  (List.range' 0 (40*k+1)).map (fun (b : ℕ) => fiber k b * (b:ℤ)^63)

/- For fixed i and positive j=k-i, at most one h contributes to fiber b. -/
private def entry (k b i : ℕ) : ℤ :=
  let j := k-i
  let h := b/j
  if j=0 ∨ b%j≠0 ∨ 40≤h ∨ i<h then 0 else
    (Nat.fast_choose k i : ℤ) * ((-1:ℤ)^(i-h)*Nat.fast_choose i h) * j^2 * ((k:ℤ)*h-j^2)

private theorem inner (k b : ℕ) (i : Fin (k+1)) :
    (∑ h : Fin 40, if base (i,h)=b then coeff k (i,h) else 0)=entry k b i := by
  let j := k-i.val
  by_cases z : j=0
  · simp [coeff,base,entry,show k-i.val=0 from z]
  have pos : 0<j := by omega
  have hit (h : Fin 40) (e : base (i,h)=b) : b/j=h.val ∧ b%j=0 := by
    change h.val*j=b at e
    rw [← e]; simp [pos]
  have val (h : Fin 40) (e : i.val<h.val) : coeff k (i,h)=0 := by
    simp [coeff,mu,← Nat.choose_eq_fast_choose,Nat.choose_eq_zero_of_lt e]
  by_cases valid : (b % j = 0) ∧ (b / j < 40) ∧ (b / j ≤ i.val)
  · let h : Fin 40 := ⟨b/j,valid.2.1⟩
    have eq : base (i,h)=b := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero valid.1)
    rw [Finset.sum_eq_single h]
    · simp only [eq,if_true]
      have allow : ¬(j=0 ∨ b%j≠0 ∨ 40≤b/j ∨ i.val<b/j) := by omega
      dsimp only [entry]
      rw [if_neg allow]
      simp only [coeff,mu,← Nat.choose_eq_fast_choose,h,j]
    · intro h' _ ne
      have miss : base (i,h')≠b := fun e => ne (Fin.ext (hit h' e).1.symm)
      simp [miss]
    · simp
  · have bad : j=0 ∨ b%j≠0 ∨ 40≤b/j ∨ i.val<b/j := by omega
    rw [show entry k b i=0 by dsimp only [entry]; exact if_pos bad]
    apply Finset.sum_eq_zero
    intro h _
    split_ifs with e
    · exact val h (by have := hit h e; have := h.isLt; omega)
    · rfl

private def sumEntries (k b : ℕ) : ℕ → ℤ
  | 0 => 0
  | i+1 => sumEntries k b i+entry k b i

private def fastFiber (k b : ℕ) : ℤ :=
  if k*k/4 < b then 0 else sumEntries k b (k+1)

private theorem fastFiber_eq (k b : ℕ) : fastFiber k b=fiber k b := by
  rw [fiber,Fintype.sum_prod_type]
  simp only [inner,Fin.sum_univ_eq_sum_range]
  unfold fastFiber
  split
  next beyond =>
    symm
    apply Finset.sum_eq_zero
    intro i hi
    have ik : i≤k := by simpa using hi
    have cap : 4*(i*(k-i))≤k*k := by
      zify [ik]; nlinarith [sq_nonneg ((k:ℤ)-2*i)]
    dsimp only [entry]
    split
    · rfl
    · rename_i h
      let j := k-i
      have mod : b%j=0 := by dsimp [j]; omega
      have small : (b / j) ≤ i := by dsimp [j]; omega
      have hit := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero mod)
      have le := Nat.mul_le_mul_right j small
      dsimp [j] at le hit
      omega
  next =>
    suffices H : ∀ m, sumEntries k b m=∑ i ∈ Finset.range m, entry k b i from H _
    intro m; induction m with
    | zero => simp [sumEntries]
    | succ m ih => rw [sumEntries,Finset.sum_range_succ,ih]

/- A proposed suffix is a natural number. Each adjacent difference must equal
the original signed fiber weight. Values past the largest base are zero. -/
open Lean in
elab "paletteTails%" : term => do
  let mut rows : Array Nat := #[]
  for k in [:40] do
    let c := PaletteCertificate.coefficients k
    let mut acc : Int := 0
    let mut packed : Nat := 0
    for d in [:c.size] do
      let b := c.size-1-d
      acc := acc+c[b]!*(b:Int)^63
      packed := packed*2^1024+acc.toNat
    rows := rows.push packed
  return toExpr rows.toList

private def tails : List ℕ := paletteTails%
private def tailAt (k b : ℕ) :=
  if b≤k*k/4 then ((tails[k]?).getD 0 / 2^(1024*b)) % 2^1024 else 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem adjacent : ∀ k : Fin 40, 5≤k.val → ∀ b : Fin (k.val*k.val/4+1),
    (tailAt k b : ℤ) = tailAt k (b.val+1) + fastFiber k b*(b.val:ℤ)^63 := by
  decide +kernel

private theorem weights_ok : ∀ k : Fin 40, 5 ≤ k.val →
    PaletteCertificate.nonnegativeTails (weights k.val) = true := by
  intro k hk
  have link (b : ℕ) : (tailAt k b : ℤ) = tailAt k (b+1) + fiber k b*(b:ℤ)^63 := by
    rw [← fastFiber_eq]
    by_cases fit : b≤k.val*k.val/4
    · exact adjacent k hk ⟨b,by omega⟩
    · simp [tailAt,fastFiber,fit,show ¬ b+1≤k.val*k.val/4 by omega,show k.val*k.val/4<b by omega]
  let top := 40*k.val+1
  have bound : k.val*k.val/4 < top := by
    dsimp [top]; have := Nat.mul_le_mul_right k.val (Nat.le_of_lt k.isLt); omega
  have go (n lo : ℕ) (endAt : lo+n=top) :
      let w := (List.range' lo n).map (fun b => fiber k b*(b:ℤ)^63)
      w.sum=(tailAt k lo : ℤ) ∧ PaletteCertificate.nonnegativeTails w=true := by
    induction n generalizing lo with
    | zero =>
      have : lo=top := by omega
      simp [this,tailAt,show ¬top≤k.val*k.val/4 by omega,PaletteCertificate.nonnegativeTails]
    | succ n ih =>
      have ⟨sum,good⟩ := ih (lo+1) (by omega)
      dsimp only
      rw [List.range'_succ,List.map_cons,List.sum_cons,PaletteCertificate.nonnegativeTails,sum,good]
      rw [Int.add_comm (fiber _ _ * _),← link]
      simp
  exact (go top 0 (by omega)).2

private theorem grouped (k x : ℕ) :
    ∑ p : Ind k, coeff k p*(base p : ℤ)^x =
    ∑ b ∈ Finset.range (40*k+1), fiber k b*(b:ℤ)^x := by
  have bound (p : Ind k) : base p < 40*k+1 := by
    have h := Nat.mul_le_mul (Nat.le_of_lt p.2.isLt) (Nat.sub_le k p.1.val)
    exact Nat.lt_succ_of_le h
  rw [← Finset.sum_fiberwise_of_maps_to (g := @base k) (t := Finset.range (40*k+1))
    (fun p _ => Finset.mem_range.mpr (bound p))]
  apply Finset.sum_congr rfl
  intro b _
  simp only [fiber, Finset.sum_mul, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  split_ifs with h <;> simp_all

private theorem expand_weights (k n lo y : ℕ) :
    PaletteCertificate.weighted lo y
      ((List.range' lo n).map (fun (b : ℕ) => fiber k b * (b:ℤ)^63)) =
    ((List.range' lo n).map (fun (b : ℕ) => fiber k b * (b:ℤ)^(63+y))).sum := by
  induction n generalizing lo with
  | zero => simp [PaletteCertificate.weighted]
  | succ n ih =>
    simp [List.range'_succ, PaletteCertificate.weighted, ih, pow_add, mul_assoc]

private theorem rangeSum (f : ℕ → ℤ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

theorem isolated_small (k x : ℕ) (h₁ : 5 ≤ k) (h₂ : k < 40) (hx : 63 ≤ x) :
    bipartiteCount k x (x+4) ≤ k*bipartiteCount k (x+1) (x+2) := by
  have good := weights_ok ⟨k,h₂⟩ h₁
  have h := PaletteCertificate.abel 0 (x-63) (weights k) good
  have z := mul_nonneg (PaletteCertificate.tail_nonneg good)
    (show (0:ℤ) ≤ (0:ℤ)^(x-63) by positivity)
  have hp := le_trans z h
  unfold weights at hp
  rw [expand_weights, show 63+(x-63)=x by omega, ← List.range_eq_range', rangeSum] at hp
  have fin : 0 ≤ ∑ b ∈ Finset.range (40*k+1), fiber k b*(b:ℤ)^x := by
    exact hp
  rw [← grouped, ← diff_eval k x h₂] at fin
  exact_mod_cast (sub_nonneg.mp fin)

#print axioms isolated_small

end Davies.SmallPalette
