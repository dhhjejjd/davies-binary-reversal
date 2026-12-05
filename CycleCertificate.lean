import Mathlib.Tactic.Ring

namespace Davies.CycleCertificate

/- Coefficients in increasing degree, evaluated by Horner's rule. -/
private abbrev Coeffs := List ℕ
private def val (x : ℕ) : Coeffs → ℕ
  | [] => 0
  | a :: p => a+x*val x p
private def plus : Coeffs → Coeffs → Coeffs
  | [], q => q
  | p, [] => p
  | a::p, b::q => (a+b)::plus p q
private def scale (c : ℕ) (p : Coeffs) := p.map (c*·)
private def times : Coeffs → Coeffs → Coeffs
  | [], _ => []
  | a::p, q => plus (scale a q) (0 :: times p q)
private def power (p : Coeffs) : ℕ → Coeffs
  | 0 => [1]
  | n+1 => times (power p n) p
private def below : Coeffs → Coeffs → Bool
  | [], _ => true
  | _::_, [] => false
  | a::p, b::q => decide (a≤b) && below p q

private theorem val_plus (x : ℕ) (p q : Coeffs) : val x (plus p q)=val x p+val x q := by
  induction p generalizing q with
  | nil => simp [plus,val]
  | cons a p ih => cases q <;> simp [plus,val,ih]; ring
private theorem val_scale (x c : ℕ) (p : Coeffs) : val x (scale c p)=c*val x p := by
  induction p with
  | nil => simp [scale,val]
  | cons a p ih => change c*a+x*val x (scale c p)=c*(a+x*val x p); rw [ih]; ring
private theorem val_times (x : ℕ) (p q : Coeffs) : val x (times p q)=val x p*val x q := by
  induction p with
  | nil => simp [times,val]
  | cons a p ih => simp [times,val_plus,val_scale,val,ih]; ring
private theorem val_power (x : ℕ) (p : Coeffs) (n : ℕ) : val x (power p n)=(val x p)^n := by
  induction n with
  | zero => simp [power,val]
  | succ n ih => simp [power,val_times,ih,pow_succ]
private theorem val_le (x : ℕ) (p q : Coeffs) (h : below p q=true) : val x p≤val x q := by
  induction p generalizing q with
  | nil => simp [val]
  | cons a p ih =>
    cases q with
    | nil => simp [below] at h
    | cons b q =>
      simp only [below,Bool.and_eq_true,decide_eq_true_eq] at h
      exact Nat.add_le_add h.1 (Nat.mul_le_mul_left _ (ih _ h.2))

/- x=k-3. The two sides have the same degree; the common leading coefficient
cancels. All remaining coefficient comparisons use natural numbers. -/
private def check (n l : ℕ) : Bool :=
  let anchors := times [3,1] [2,1]
  let pairs := power [3,3,1] (l-1)
  let leaves := power [2,1] (n-2*l)
  below (power (plus (times (times anchors pairs) leaves) [3^((n+1)/2)]) 3)
    (power [6,11,6,1] n)

theorem base (x n l : ℕ) (h : check n l=true) :
    ((x+3)*(x+2)*((x+2)*(x+1)+1)^(l-1)*(x+2)^(n-2*l)+3^((n+1)/2))^3
      ≤ ((x+1)*(x+2)*(x+3))^n := by
  have b := val_le x _ _ h
  simp only [val_power,val_plus,val_times,val,mul_zero,add_zero,mul_one] at b
  convert b using 1 <;> ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem four_bases (x n l : ℕ)
    (cases : (n=31 ∧ l=15) ∨ (n=32 ∧ l=15) ∨ (n=33 ∧ l=16) ∨ (n=34 ∧ l=15)) :
    ((x+3)*(x+2)*((x+2)*(x+1)+1)^(l-1)*(x+2)^(n-2*l)+3^((n+1)/2))^3
      ≤ ((x+1)*(x+2)*(x+3))^n := by
  rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    norm_num1 <;> ring_nf <;> omega
#print axioms four_bases
end Davies.CycleCertificate
