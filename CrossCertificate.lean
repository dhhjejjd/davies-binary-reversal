import Surjections

namespace Davies.CrossCertificate
open Palette

/- Store the whole row so that a palette of size i shares its two predecessors
with its neighbors. The cutoff k is inclusive. -/
private def row (k : ℕ) : ℕ → List ℕ
  | 0 => List.ofFn (fun i : Fin (k+1) => if i.val=0 then 1 else 0)
  | a+1 =>
    let prev := row k a
    List.ofFn (fun i : Fin (k+1) =>
      i.val*((prev[i.val]?).getD 0+(prev[i.val-1]?).getD 0))

private theorem lookup (k a i : ℕ) (hi : i≤k) :
    ((row k a)[i]?).getD 0=ontoWords a i := by
  induction a generalizing i with
  | zero => simp only [row,List.getElem?_ofFn,dif_pos (show i<k+1 by omega),Option.getD_some,ontoWords]
  | succ a ih =>
    simp only [row,List.getElem?_ofFn,dif_pos (show i<k+1 by omega),Option.getD_some]
    cases i with
    | zero => simp [ontoWords]
    | succ i => simp [ih _ hi,ih i (by omega),ontoWords,Nat.add_comm]

private def count (k a b : ℕ) :=
  let v := row k a
  ∑ i ∈ Finset.range (k+1), k.choose i*((v[i]?).getD 0*(k-i)^b)

private theorem count_eq (k a b : ℕ) : count k a b=bipartiteCount k a b := by
  rw [bipartite_palette_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [lookup _ _ _ (by simpa using hi)]

private theorem isolated_check : ∀ s : Fin 32, ∀ k : Fin 127, 2≤s.val → 4≤k.val →
    k.val<4*s.val+2 → count k.val (2*s.val-1) (2*s.val+3) ≤
      k.val*count k.val (2*s.val) (2*s.val+1) := by native_decide

theorem isolated (s k : ℕ) (hs : 2≤s) (hsmall : s<32) (hk : 4≤k) (hkn : k<4*s+2) :
    bipartiteCount k (2*s-1) (2*s+3) ≤ k*bipartiteCount k (2*s) (2*s+1) := by
  simpa only [count_eq] using isolated_check ⟨s,hsmall⟩ ⟨k,by omega⟩ hs hk hkn
end Davies.CrossCertificate
