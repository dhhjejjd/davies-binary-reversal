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
end PaletteCertificate
