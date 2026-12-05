import Std

namespace Davies

abbrev Word := List Bool

structure Machine (Q C : Type) where
  initial : Q
  step : Bool → Q → Q
  out : Q → C

namespace Machine
variable {Q C S : Type}

def run (M : Machine Q C) (q : Q) : Word → Q
  | [] => q
  | b :: w => M.run (M.step b q) w

theorem run_append (M : Machine Q C) (v w : Word) (q : Q) :
    M.run q (v ++ w) = M.run (M.run q v) w := by
  induction v generalizing q with
  | nil => rfl
  | cons b v ih => exact ih _

def value (M : Machine Q C) (w : Word) := M.out (M.run M.initial w)

def accessible (M : Machine Q C) := ∀ q, ∃ w, M.run M.initial w = q

def color (M : Machine Q C) (w : Word) (q : Q) := M.out (M.run q w.reverse)

def Orbit (M : Machine Q C) := {f : Q → C // ∃ w, M.color w = f}

theorem color_snoc (M : Machine Q C) (w : Word) (b : Bool) (q : Q) :
    M.color (w ++ [b]) q = M.color w (M.step b q) := by
  simp [color, List.reverse_append, run]

def after (M : Machine Q C) (w : Word) : M.Orbit := ⟨_, w, rfl⟩

def reversed (M : Machine Q C) : Machine M.Orbit C where
  initial := M.after []
  step b f := ⟨fun q => f.val (M.step b q), by
    obtain ⟨w, hw⟩ := f.property
    exact ⟨w ++ [b], funext fun q => (M.color_snoc w b q).trans (congrFun hw _)⟩⟩
  out f := f.val M.initial

theorem reversed_run (M : Machine Q C) (v w : Word) :
    M.reversed.run (M.after v) w = M.after (v ++ w) := by
  induction w generalizing v with
  | nil => simp [run]
  | cons b w ih =>
    have step : M.reversed.step b (M.after v) = M.after (v ++ [b]) :=
      Subtype.ext (funext fun q => (M.color_snoc v b q).symm)
    rw [run, step, ih]
    simp

theorem reversed_correct (M : Machine Q C) (w : Word) :
    M.reversed.value w = M.value w.reverse := by
  change (M.reversed.run (M.after []) w).val M.initial = _
  rw [reversed_run]
  rfl

-- Equal states in any implementation of reversal imply equal orbit functions.
theorem equal_states (M : Machine Q C) (acc : M.accessible) (N : Machine S C)
    (correct : ∀ w, N.value w = M.value w.reverse) (u v : Word)
    (same : N.run N.initial u = N.run N.initial v) : M.color u = M.color v := by
  funext q
  obtain ⟨t, ht⟩ := acc q
  have e : N.value (u ++ t.reverse) = N.value (v ++ t.reverse) := by
    simp only [value, run_append, same]
  rw [correct, correct] at e
  simpa only [List.reverse_append, List.reverse_reverse, value, run_append, ht, color] using e

noncomputable def representative (M : Machine Q C) (f : M.Orbit) : Word :=
  Classical.choose f.property

theorem orbit_minimal (M : Machine Q C) (acc : M.accessible) (N : Machine S C)
    (correct : ∀ w, N.value w = M.value w.reverse) :
    ∃ e : M.Orbit → S, ∀ f g, e f = e g → f = g := by
  refine ⟨fun f => N.run N.initial (M.representative f), ?_⟩
  intro f g he
  apply Subtype.ext
  exact (Classical.choose_spec f.property).symm.trans
    ((M.equal_states acc N correct _ _ he).trans (Classical.choose_spec g.property))

-- A word is either pure, or has a first singular letter after a pure prefix.
theorem first_other (p : Bool) (w : Word) :
    (∃ j, w = List.replicate j p) ∨
    ∃ j t, w = List.replicate j p ++ [!p] ++ t := by
  induction w with
  | nil => exact Or.inl ⟨0,rfl⟩
  | cons b w ih =>
    by_cases e : b = p
    · subst b
      rcases ih with ⟨j,rfl⟩ | ⟨j,t,rfl⟩
      · exact Or.inl ⟨j+1, by simp [List.replicate_succ]⟩
      · exact Or.inr ⟨j+1,t, by simp [List.replicate_succ]⟩
    · exact Or.inr ⟨0,w,by cases b <;> cases p <;> simp_all⟩

-- Edges are inverse images of the chosen pair under the pure prefix.
def Proper (M : Machine Q C) (p : Bool) (u v : Q) (f : Q → C) :=
  ∀ (j : Nat) (a b : Q), M.run a (List.replicate j p) = u →
    M.run b (List.replicate j p) = v → f a ≠ f b

theorem proper_orbit_pure (M : Machine Q C) (p : Bool) (u v : Q)
    (onto : ∀ (j : Nat) (z : Q), ∃ a, M.run a (List.replicate j p) = z)
    (merge : M.step (!p) u = M.step (!p) v) (f : M.Orbit)
    (proper : M.Proper p u v f.val) :
    ∃ j, f.val = fun q => M.out (M.run q (List.replicate j p)) := by
  obtain ⟨w, hw⟩ := f.property
  rcases first_other p w.reverse with ⟨j,e⟩ | ⟨j,t,e⟩
  · exact ⟨j,funext fun q => (congrFun hw q).symm.trans
      (congrArg (fun t => M.out (M.run q t)) e)⟩
  · obtain ⟨a,ha⟩ := onto j u
    obtain ⟨b,hb⟩ := onto j v
    exfalso
    apply proper j a b ha hb
    rw [← hw]
    simp [color,e,run_append,run,ha,hb,merge]

end Machine

def Computes {C : Type} (f : Word → C) (n : Nat) :=
  ∃ N : Machine (Fin n) C, ∀ w, N.value w = f w

def Complexity {C : Type} (f : Word → C) (n : Nat) :=
  Computes f n ∧ ∀ m, Computes f m → n ≤ m

structure Numbering (Q : Type) (n : Nat) where
  encode : Q → Fin n
  decode : Fin n → Q
  leftInv : ∀ q, decode (encode q) = q
  rightInv : ∀ i, encode (decode i) = i

def numbered {Q C : Type} {n : Nat} (M : Machine Q C) (e : Numbering Q n) :
    Machine (Fin n) C where
  initial := e.encode M.initial
  step b i := e.encode (M.step b (e.decode i))
  out i := M.out (e.decode i)

theorem numbered_run {Q C : Type} {n : Nat} (M : Machine Q C) (e : Numbering Q n)
    (q : Q) (w : Word) :
    (numbered M e).run (e.encode q) w = e.encode (M.run q w) := by
  induction w generalizing q with
  | nil => rfl
  | cons b w ih => simpa only [Machine.run, numbered, e.leftInv] using ih (M.step b q)

theorem fin_injection_bound {m n : Nat} (f : Fin m → Fin n)
    (hf : ∀ i j, f i = f j → i = j) : m ≤ n := by
  have unique : ((List.finRange m).map f).Nodup :=
    List.pairwise_map.mpr (List.Pairwise.imp (fun h e => h (hf _ _ e)) (List.nodup_finRange m))
  have sub : ((List.finRange m).map f) ⊆ List.finRange n :=
    fun _ _ => List.mem_finRange _
  simpa using unique.length_le_of_subset sub

theorem reversal_complexity {Q C : Type} {n : Nat} (M : Machine Q C)
    (acc : M.accessible) (e : Numbering M.Orbit n) :
    Complexity (fun w => M.value w.reverse) n := by
  constructor
  · refine ⟨numbered M.reversed e, fun w => ?_⟩
    change M.reversed.out (e.decode ((numbered M.reversed e).run (e.encode M.reversed.initial) w)) = _
    rw [numbered_run, e.leftInv]
    exact M.reversed_correct w
  · rintro m ⟨N, correct⟩
    obtain ⟨f,hf⟩ := M.orbit_minimal acc N correct
    apply fin_injection_bound (fun i => f (e.decode i))
    intro i j h
    simpa only [e.rightInv] using congrArg e.encode (hf _ _ h)

-- An explicit, executable specification of labeled proper-coloring counts.
def wordsOfLength (k : Nat) : Nat → List (List (Fin k))
  | 0 => [[]]
  | a+1 => (List.finRange k).flatMap fun i => (wordsOfLength k a).map (i :: ·)

def bipartiteCount (k a b : Nat) : Nat :=
  ((wordsOfLength k a).map fun left =>
    (((List.finRange k).filter fun i => !(left.contains i)).length)^b).sum

def leftPart (n : Nat) :=
  if n%2 = 1 then n/2 else if n%4 = 0 then n/2-1 else n/2-2

def constructionSize (n k : Nat) :=
  let l := leftPart n
  let m := n-l
  k^n - bipartiteCount k l m + (if k = 3 then m else l*m)

def Eligible {n k : Nat} (M : Machine (Fin n) (Fin k)) :=
  M.accessible ∧ (∀ c, ∃ q, M.out q = c) ∧ Complexity M.value n

-- R(n,k) = D means both a universal bound and an attained maximum.
def Optimal (n k : Nat) : Prop :=
  (∀ M : Machine (Fin n) (Fin k), Eligible M →
    ∃ m, m ≤ constructionSize n k ∧ Computes (fun w => M.value w.reverse) m) ∧
  (∃ M : Machine (Fin n) (Fin k), Eligible M ∧
    Complexity (fun w => M.value w.reverse) (constructionSize n k))

theorem optimal_of_orbits {n k : Nat}
    (upper : ∀ M : Machine (Fin n) (Fin k), Eligible M →
      ∃ m, m ≤ constructionSize n k ∧ Nonempty (Numbering M.Orbit m))
    (lower : ∃ M : Machine (Fin n) (Fin k), Eligible M ∧
      Nonempty (Numbering M.Orbit (constructionSize n k))) : Optimal n k := by
  constructor
  · intro M h
    obtain ⟨m, hm, ⟨e⟩⟩ := upper M h
    exact ⟨m, hm, (reversal_complexity M h.1 e).1⟩
  · obtain ⟨M, h, ⟨e⟩⟩ := lower
    exact ⟨M, h, reversal_complexity M h.1 e⟩

#print axioms reversal_complexity
#print axioms Machine.proper_orbit_pure
#print axioms optimal_of_orbits
end Davies
