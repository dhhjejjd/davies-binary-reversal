import Std

namespace TwoBlocks

variable {C A B D E : Type} [DecidableEq C]

def swapColor (a b x : C) := if x = a then b else if x = b then a else x

private theorem undo (a b x : C) :
    swapColor b a (swapColor a b x) = x := by
  unfold swapColor
  split <;> split <;> simp_all <;> split <;> simp_all

private theorem preserves (a b : C) {x y : C} (h : x ≠ y) :
    swapColor a b x ≠ swapColor a b y := by
  intro eq
  exact h (by simpa only [undo] using congrArg (swapColor b a) eq)

structure Painting (C A B D E : Type) where
  root : C
  extra : C
  left₁ : A → C
  right₁ : B → C
  left₂ : D → C
  right₂ : E → C

abbrev P := Painting C A B D E

def transform (p : P (C := C) (A := A) (B := B) (D := D) (E := E)) :=
  { p with root := p.extra, extra := p.root,
           left₁ := fun i => swapColor p.root p.extra (p.left₁ i),
           right₁ := fun i => swapColor p.root p.extra (p.right₁ i) }

theorem involution (p : Painting C A B D E) : transform (transform p) = p := by
  cases p
  simp [transform, undo]

-- Left side of the complete graph: root, left₁, left₂.
-- Right side: extra, right₁, right₂.
def Source (p : Painting C A B D E) : Prop :=
  ∀ x, (x = p.root ∨ (∃ i, x = p.left₁ i) ∨ (∃ i, x = p.left₂ i)) →
    x ≠ p.extra ∧ (∀ j, x ≠ p.right₁ j) ∧ (∀ j, x ≠ p.right₂ j)

def Target (p : Painting C A B D E) : Prop :=
  (∀ j, p.root ≠ p.right₁ j) ∧ (∀ i j, p.left₁ i ≠ p.right₁ j) ∧
  (∀ j, p.extra ≠ p.right₂ j) ∧ (∀ i j, p.left₂ i ≠ p.right₂ j)

theorem valid (p : Painting C A B D E) (h : Source p) : Target (transform p) := by
  have hr := h p.root (Or.inl rfl)
  refine ⟨?_, ?_, hr.2.2, ?_⟩
  · intro j
    simpa [transform, swapColor] using
      (preserves p.root p.extra (hr.2.1 j))
  · intro i j
    exact preserves _ _ ((h _ (Or.inr (Or.inl ⟨i, rfl⟩))).2.1 j)
  · intro i j
    exact (h _ (Or.inr (Or.inr ⟨i, rfl⟩))).2.2 j

def embed (p : {p : Painting C A B D E // Source p}) :
    {p : Painting C A B D E // Target p} := ⟨transform p.val, valid _ p.property⟩

theorem embed_injective {p q : {p : Painting C A B D E // Source p}}
    (h : embed p = embed q) : p = q := by
  apply Subtype.ext
  have e : transform p.val = transform q.val := congrArg Subtype.val h
  simpa only [involution] using congrArg transform e

#print axioms embed_injective
end TwoBlocks
