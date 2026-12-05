import Surjections
import PaletteCertificate
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Davies.SmallPalette

open Palette

private def mu (i : ℕ) (h : Fin 40) : ℤ :=
  (-1 : ℤ)^(i-h.val) * (i.choose h.val : ℤ)

private theorem init_mu : ∀ i : Fin 40, (∑ h, mu i h) = (ontoWords 0 i : ℤ) := by
  native_decide

private theorem step_mu : ∀ i h : Fin 40,
    (h.val : ℤ)*mu i h = (i.val : ℤ)*(mu i h + mu (i.val-1) h) := by
  native_decide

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

private theorem weights_ok : ∀ k : Fin 40, 5 ≤ k.val →
    PaletteCertificate.nonnegativeTails (weights k.val) = true := by native_decide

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
