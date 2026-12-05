import ConcreteWitness
import Mathlib.GroupTheory.Perm.Sign

namespace Davies.GeneratorParity
open Equiv Equiv.Perm

abbrev Q := Fin 7

-- The seven-state machine before correcting the parity convention.
private def alpha : Perm Q :=
  swap 0 1 * swap 1 2 * swap 3 4 * swap 4 5 * swap 5 6
private def liftBeta : Perm Q := swap 0 3 * swap 3 6 * swap 1 2
private def beta (x : Q) : Q := if x = 3 then 3 else liftBeta x
private def old : Machine Q Unit := ⟨0, fun b => if b then beta else alpha, fun _ => ()⟩
private def target : Perm Q := swap 1 2

-- The hole starts at 6. Its signature alternates around the right cycle.
private def weight (h : Q) : ℤˣ := if h = 6 ∨ h = 4 then 1 else -1

private theorem obstruction (w : Word) (P : Perm Q) (hr : 3 ≤ (P 6).val)
    (hs : sign P = weight (P 6)) :
    ¬ ∀ q : Q, q ≠ 6 → old.run (P q) w = target q := by
  induction w generalizing P with
  | nil =>
    intro eq
    have all : P = target := by
      apply Equiv.ext; intro q
      by_cases h : q = 6
      · subst q
        let r := target.symm (P 6)
        have et : target r = P 6 := target.apply_symm_apply _
        by_cases he : r = 6
        · rw [he] at et; exact et.symm
        · exact False.elim (he (P.injective ((eq r he).trans et)))
      · exact eq q h
    subst P
    have neg : sign target = -1 := sign_swap (by decide)
    rw [neg] at hs
    exact (by decide : (-1 : ℤˣ) ≠ weight (target 6)) hs
  | cons b w ih =>
    intro eq
    cases b with
    | false =>
      have move : ∀ h : Q, 3 ≤ h.val →
          3 ≤ (alpha h).val ∧ -weight h = weight (alpha h) := by decide
      have sg : sign alpha = -1 := by
        simp [alpha,sign_swap',map_mul]
      apply ih (alpha*P) (move _ hr).1
      · rw [map_mul,sg,hs]; simpa using (move _ hr).2
      · exact eq
    | true =>
      by_cases h : P 6 = 3
      · have sg : sign liftBeta = -1 := by
          simp [liftBeta,sign_swap',map_mul]
        apply ih (liftBeta*P)
        · change 3 ≤ (liftBeta (P 6)).val
          rw [h]; decide
        · rw [map_mul,sg,hs]; change -1 * weight (P 6) = weight (liftBeta (P 6))
          rw [h]; decide
        · intro q hq
          have ne : P q ≠ 3 := fun he => hq (P.injective (he.trans h.symm))
          simpa [Machine.run,old,beta,ne] using eq q hq
      · have h0 : P 6 ≠ 0 := by intro he; rw [he] at hr; contradiction
        have pre (x : Q) (hx : P 6 ≠ x) : P.symm x ≠ 6 := by
          intro bad; apply hx
          rw [← bad,P.apply_symm_apply]
        have a := eq (P.symm 0) (pre _ h0)
        have b := eq (P.symm 3) (pre _ h)
        simp only [P.apply_symm_apply,Machine.run] at a b
        have collapse : old.step true 0 = old.step true 3 := by decide
        rw [collapse] at a
        exact (by decide : (0:Q) ≠ 3) (P.symm.injective (target.injective (a.symm.trans b)))

/-- The map merges 0 with 6 and omits 6. No word realizes it. -/
theorem old_generator_counterexample :
    let f := fun q : Q => target (if q=6 then 0 else q)
    f 0 = f 6 ∧ (∀ q, f q ≠ 6) ∧ ¬ ∃ w, ∀ q, old.run q w = f q := by
  refine ⟨by decide,by decide,?_⟩
  rintro ⟨w,hw⟩
  apply obstruction w 1 (by decide) (by rw [map_one]; rfl)
  intro q hq
  simpa [hq] using hw q

#print axioms old_generator_counterexample
end Davies.GeneratorParity
