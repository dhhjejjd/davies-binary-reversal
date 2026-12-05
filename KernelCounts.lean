import Surjections
import Lean.Elab.Term

namespace Davies.KernelCounts
open Palette

/- The elaborator supplies row literals. Their values have no logical status
until the recurrences below have been checked by the kernel. -/
open Lean in
elab "countRows%" kind:str : term => do
  let onto := kind.getString == "onto"
  let width := if onto then 448 else 128
  let limit := if onto then 63 else 126
  let mut rows : Array Nat := #[]
  let mut row : Array Nat := #[1]
  for a in [:limit+1] do
    let mut packed := 0
    for v in row.reverse do packed := packed * 2^width + v
    rows := rows.push packed
    row := Array.ofFn fun i : Fin (a+2) =>
      let above := row[i.val]?.getD 0
      let prev := if i.val=0 then 0 else row[i.val-1]?.getD 0
      if onto then i.val*(prev+above) else prev+above
  return toExpr rows.toList

private def ontoRows : List ℕ := countRows% "onto"
private def chooseRows : List ℕ := countRows% "choose"

private def digit (rows : List ℕ) (width a i : ℕ) :=
  if i≤a then ((rows[a]?).getD 0 / 2^(width*i)) % 2^width else 0
private abbrev onto := digit ontoRows 448
private abbrev binom := digit chooseRows 128

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

private theorem onto_zero : ∀ i : Fin 127, onto 0 i = (if i.val=0 then 1 else 0) := by decide +kernel
private theorem onto_first : ∀ a : Fin 63, onto (a.val+1) 0=0 := by decide +kernel
private theorem onto_step : ∀ a : Fin 63, ∀ i : Fin 126,
    onto (a.val+1) (i.val+1)=(i.val+1)*(onto a.val i.val+onto a.val (i.val+1)) := by decide +kernel
private theorem choose_zero : ∀ i : Fin 127, binom 0 i = (if i.val=0 then 1 else 0) := by decide +kernel
private theorem choose_first : ∀ a : Fin 126, binom (a.val+1) 0=1 := by decide +kernel
private theorem choose_step : ∀ a i : Fin 126,
    binom (a.val+1) (i.val+1)=binom a.val i.val+binom a.val (i.val+1) := by decide +kernel

theorem onto_eq (a i : ℕ) (ha : a<64) (hi : i<127) : onto a i=ontoWords a i := by
  induction a generalizing i with
  | zero => exact onto_zero ⟨i,hi⟩
  | succ a ih =>
    cases i with
    | zero => exact onto_first ⟨a,by omega⟩
    | succ i =>
      change onto (a+1) (i+1)=(i+1)*(ontoWords a i+ontoWords a (i+1))
      exact (onto_step ⟨a,by omega⟩ ⟨i,by omega⟩).trans (by rw [ih,ih] <;> omega)

theorem choose_eq (a i : ℕ) (ha : a<127) (hi : i<127) : binom a i=a.choose i := by
  induction a generalizing i with
  | zero => cases i <;> simpa using choose_zero ⟨_,hi⟩
  | succ a ih =>
    cases i with
    | zero => exact (choose_first ⟨a,by omega⟩).trans (Nat.choose_zero_right _).symm
    | succ i =>
      exact (choose_step ⟨a,by omega⟩ ⟨i,by omega⟩).trans (by rw [ih,ih,Nat.choose_succ_succ] <;> omega)

private def dot (k a b : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => dot k a b i + binom k i*(onto a i*(k-i)^b)

def count (k a b : ℕ) := dot k a b (k+1)

theorem count_eq (k a b : ℕ) (hk : k<127) (ha : a<64) :
    count k a b=bipartiteCount k a b := by
  rw [bipartite_palette_sum]
  suffices H : ∀ j≤k+1, dot k a b j =
      ∑ i ∈ Finset.range j, k.choose i*(ontoWords a i*(k-i)^b) from H _ le_rfl
  intro j hj
  induction j with
  | zero => simp [dot]
  | succ i ih => rw [dot,Finset.sum_range_succ,ih (by omega),onto_eq _ _ ha (by omega),
      choose_eq _ _ hk (by omega)]
end Davies.KernelCounts
