import Std

namespace PaletteCertificate

-- Product formula, with exact division at each step.
def choose (n r : Nat) : Nat := Id.run do
  let mut v := 1
  for a in [0:r] do
    v := v * (n-a) / (a+1)
  return v

def coefficients (k : Nat) : Array Int := Id.run do
  let mut c := Array.replicate (k*k/4+1) (0 : Int)
  for i in [1:k] do
    let j := k-i
    for h in [1:i+1] do
      let m : Int := ↑(choose k i * choose i h * j^2)
      let term := m * ((↑(k*h) : Int) - ↑(j^2))
      c := c.modify (h*j) (fun old => if (i-h)%2 == 0 then old+term else old-term)
  return c

def check (k : Nat) : Bool := Id.run do
  let c := coefficients k
  let mut acc : Int := 0
  for offset in [1:c.size] do
    let b := c.size-offset
    acc := acc + c[b]! * (b : Int)^63
    if acc < 0 then return false
  return true

theorem allChecks : ((List.range' 5 35).all check) = true := by native_decide

#print axioms allChecks

-- Use a declarative certificate as well, so its suffix invariant is available
-- to subsequent proofs. The entries are the integers c_b times b^63.
def nonnegativeTails : List Int → Bool
  | [] => true
  | a :: t => decide (0 ≤ a + t.sum) && nonnegativeTails t

def weighted (lo y : Nat) : List Int → Int
  | [] => 0
  | a :: t => a * (lo : Int)^y + weighted (lo+1) y t

theorem tail_nonneg {v : List Int} (h : nonnegativeTails v = true) : 0 ≤ v.sum := by
  cases v with
  | nil => decide
  | cons a t => exact of_decide_eq_true (Bool.and_eq_true_iff.mp h).1

theorem abel (lo y : Nat) (v : List Int) (h : nonnegativeTails v = true) :
    v.sum * (lo : Int)^y ≤ weighted lo y v := by
  induction v generalizing lo with
  | nil => simp [weighted]
  | cons a t ih =>
    have ht := (Bool.and_eq_true_iff.mp h).2
    have hp : (lo : Int)^y ≤ ((lo+1 : Nat) : Int)^y := by
      simp only [← Int.natCast_pow, Int.ofNat_le]
      exact Nat.pow_le_pow_left (by omega) _
    have et := Int.mul_le_mul_of_nonneg_left hp (tail_nonneg ht)
    simp only [List.sum_cons, Int.add_mul, weighted]
    exact Int.add_le_add_left (Int.le_trans et (ih _ ht)) _

def bases (k : Nat) := List.range' 1 (k*k/4)

def entries (k : Nat) : List Int :=
  let c := coefficients k
  (bases k).map fun (b : Nat) => c[b]! * (b : Int)^63

theorem reflection : ((List.range' 5 35).all fun k =>
    nonnegativeTails (entries k)) = true := by native_decide

private theorem expand (c : Array Int) (n lo y : Nat) :
    weighted lo y ((List.range' lo n).map (fun (b : Nat) => c[b]! * (b : Int)^63)) =
    ((List.range' lo n).map (fun (b : Nat) => c[b]! * (b : Int)^(63+y))).sum := by
  induction n generalizing lo with
  | zero => simp [weighted]
  | succ n ih =>
    simp [List.range'_succ, weighted, ih, Int.pow_add, Int.mul_assoc]

theorem exponential_nonnegative (k x : Nat) (hk : 5 ≤ k) (hk' : k < 40)
    (hx : 63 ≤ x) :
    0 ≤ ((bases k).map (fun (b : Nat) => (coefficients k)[b]! * (b : Int)^x)).sum := by
  have mem : k ∈ List.range' 5 35 := List.mem_range'.mpr ⟨k-5,by omega,by omega⟩
  have good := List.all_eq_true.mp reflection k mem
  have bound := abel 1 (x-63) (entries k) good
  have nonneg := tail_nonneg good
  simp only [Int.natCast_one, Int.one_pow, Int.mul_one] at bound
  unfold entries bases at bound
  rw [expand] at bound
  have eq : 63+(x-63) = x := by omega
  rw [eq] at bound
  exact Int.le_trans nonneg bound

#print axioms exponential_nonnegative
end PaletteCertificate
