import KernelCounts

namespace Davies.CrossCertificate
open KernelCounts

set_option maxRecDepth 100000
set_option maxHeartbeats 100000000

private theorem isolated_check : ∀ s : Fin 32, ∀ k : Fin 127, 2≤s.val → 4≤k.val →
    k.val<4*s.val+2 → count k.val (2*s.val-1) (2*s.val+3) ≤
      k.val*count k.val (2*s.val) (2*s.val+1) := by decide +kernel

theorem isolated (s k : ℕ) (hs : 2≤s) (hsmall : s<32) (hk : 4≤k) (hkn : k<4*s+2) :
    bipartiteCount k (2*s-1) (2*s+3) ≤ k*bipartiteCount k (2*s) (2*s+1) := by
  have c := isolated_check ⟨s,hsmall⟩ ⟨k,by omega⟩ hs hk hkn
  change count k (2*s-1) (2*s+3) ≤ k*count k (2*s) (2*s+1) at c
  rw [count_eq k (2*s-1) _ (by omega) (by omega),count_eq k (2*s) _ (by omega) (by omega)] at c
  exact c
end Davies.CrossCertificate
