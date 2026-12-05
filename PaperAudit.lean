import CrossArithmetic

namespace Davies

/-- The numbers in the maximum in Corollary 3, in the range of Question 2. -/
def corollaryValues (n k : ℕ) : Set ℕ :=
  {d | ∃ l m : ℕ, 1<l ∧ l<m ∧ l+m=n ∧ Nat.Coprime l m ∧
    d = k^n-bipartiteCount k l m + (if k=2 then 1 else if k=3 then m else l.lcm m)}

theorem corollary_maximum {n k : ℕ} (hn : 7≤n) (hk : 3≤k) :
    IsGreatest (corollaryValues n k) (constructionSize n k) := by
  obtain ⟨hl,hm,hc⟩ := Palette.nearest_split n hn
  constructor
  · refine ⟨leftPart n,n-leftPart n,hl,hm,by omega,hc,?_⟩
    simp only [constructionSize,if_neg (by omega : k≠2),hc.lcm_eq_mul]
  · rintro d ⟨l,m,hl,hm,sum,cop,rfl⟩
    simp only [if_neg (by omega : k≠2),cop.lcm_eq_mul]
    exact Palette.coprime_split_bound n k l m hn hk (by omega) hm sum cop

/-- Literal split maximum, upper bound for trim machines, and an attained
minimum reversal size, with no minimality hypothesis on the input to the upper bound. -/
theorem question_two {n k : ℕ} (hn : 7≤n) (hk : 3≤k) (hkn : k<n) :
    ∃ d, IsGreatest (corollaryValues n k) d ∧
      (∀ M : Machine (Fin n) (Fin k), M.accessible → Function.Surjective M.out →
        ∃ m ≤ d, Complexity (fun w => M.value w.reverse) m) ∧
      (∃ M : Machine (Fin n) (Fin k), M.accessible ∧ Function.Surjective M.out ∧
        Complexity M.value n ∧ Complexity (fun w => M.value w.reverse) d) := by
  obtain ⟨M,⟨acc,sur,minimal⟩,rev⟩ := (optimal hn hk hkn).2
  exact ⟨constructionSize n k,corollary_maximum hn hk,upper_bound hn hk hkn,
    M,acc,sur,minimal,rev⟩

-- Enforce the proof boundary on later builds, including both halves separately.
run_cmd
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``corollary_maximum, ``upper_bound, ``Machine.attained_lower_bound, ``optimal, ``question_two] do
    let extra := (← Lean.collectAxioms decl).filter (fun ax => !allowed.contains ax)
    unless extra.isEmpty do throwError "Unexpected axioms in {decl}: {extra}"

#print axioms Davies.optimal
#print axioms Davies.question_two
end Davies
