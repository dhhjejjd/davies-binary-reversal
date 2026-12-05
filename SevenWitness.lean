import WitnessNormalization
import Mathlib.GroupTheory.Perm.Sign

namespace Davies.Machine
namespace Seven

private abbrev Q := Fin 7
private abbrev D := {q : Q // q ≠ 6}
private def e : Fin 3 ⊕ Fin 4 ≃ Q := finSumFinEquiv

private def swapText : ℕ → ℕ → String
  | 0,1 => "ababaaaaababaaaaab"
  | 0,2 => "aaaaabaaaaababaaaaabab"
  | 0,3 => "ababaaaaabababaaaa"
  | 0,4 => "ababaaaaabaaaaababaaaa"
  | 0,5 => "abababaaaaababaaaa"
  | 1,2 => "abaaaaababaaaaabab"
  | 1,3 => "abaaaaababaaaaabaaaaab"
  | 1,4 => "abaaaaabababaaaaab"
  | 1,5 => "abaaaaabaaaaababaaaaab"
  | 2,3 => "aaaaababaaaaababab"
  | 2,4 => "aaaaababaaaaabaaaaabab"
  | 2,5 => "aaaaabababaaaaabab"
  | 3,4 => "aaaaababaaaaabaaaaaaaaabab"
  | 3,5 => "abaaaaaaaaabababaaaaabaaaaabab"
  | 4,5 => "aaaaababaaaaaaaaabaaaaabab"
  | _,_ => ""

private def swapWord (x y : Q) : Word :=
  ((swapText (min x.val y.val) (max x.val y.val)).toList).map (· == 'b')

private def model : Machine Q Unit := ⟨0,fun b => if b then ![3,1,2,3,4,5,0]
    else ![1,2,0,4,5,6,3],fun _ => ()⟩

-- Check explicit words on the six surviving states. Their arbitrary products
-- are handled by permutation induction, with no search over target maps.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem words : ∀ x y q : Q, x ≠ 6 → y ≠ 6 → q ≠ 6 →
    model.run q (swapWord x y) = Equiv.swap x y q := by decide

theorem generation (k : ℕ) (hk : 3 ≤ k) (hkn : k < 7) :
    WitnessGeneration 7 k (by decide) hk hkn := by
  let A := daviesWitness e (by decide) (by decide) hk hkn
  have step : ∀ b q, A.step b q = model.step b q := by
    change ∀ b q, (daviesWitness (k := 3) e (by decide) (by decide) (by decide) (by decide)).step b q = model.step b q
    decide
  have runEq (w : Word) (q : Q) : A.run q w = model.run q w := by
    induction w generalizing q with
    | nil => rfl
    | cons b w ih => rw [run,run,ih,step]
  change GeneratesCrossMaps A e
  apply davies_generation_of_permutations e (by decide) (by decide) hk hkn (by decide)
  change ∀ P : Equiv.Perm D, ∃ w, ∀ q : D, A.run q.val w = (P q).val
  intro P
  induction P using Equiv.Perm.swap_induction_on with
  | one => exact ⟨[],fun _ => rfl⟩
  | swap_mul P x y _ ih =>
    obtain ⟨w,hw⟩ := ih
    refine ⟨w ++ swapWord x.val y.val,fun q => ?_⟩
    rw [run_append,hw,runEq,words _ _ _ x.property y.property (P q).property]
    change Equiv.swap x.val y.val (P q).val = (Equiv.swap x y (P q)).val
    simp only [Equiv.swap_apply_def,Subtype.ext_iff]; split_ifs <;> rfl

theorem attained (k : ℕ) (hk : 3 ≤ k) (hkn : k < 7) :
    ∃ M : Machine (Fin 7) (Fin k), Eligible M ∧
      Complexity (fun w => M.value w.reverse) (constructionSize 7 k) :=
  lower_of_generation (by decide) hk hkn (generation k hk hkn)

#print axioms attained
end Seven
end Davies.Machine
