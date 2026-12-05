import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Tuple.Basic
import Reversal
import TwoBlocks

namespace Davies

abbrev Bicol (L R C : Type) := {p : (L → C) × (R → C) // ∀ i j, p.1 i ≠ p.2 j}

def changeSides {L R A B C : Type} (e : L ≃ A) (f : R ≃ B) :
    Bicol L R C ≃ Bicol A B C where
  toFun p := ⟨⟨p.val.1 ∘ e.symm, p.val.2 ∘ f.symm⟩, fun i j => p.property _ _⟩
  invFun p := ⟨⟨p.val.1 ∘ e, p.val.2 ∘ f⟩, fun i j => p.property _ _⟩
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

private abbrev Split (A B : Type) (C : Type) :=
  Bicol (Option A ⊕ A) (Option B ⊕ B) C

private def unpack {A B C : Type} (p : Split A B C) : TwoBlocks.Painting C A B A B :=
  ⟨p.val.1 (.inl none), p.val.2 (.inl none), fun i => p.val.1 (.inl (some i)),
   fun j => p.val.2 (.inl (some j)), fun i => p.val.1 (.inr i), fun j => p.val.2 (.inr j)⟩

private theorem unpack_valid {A B C : Type} (p : Split A B C) :
    TwoBlocks.Source (unpack p) := by
  intro x hx
  rcases hx with rfl | ⟨i,rfl⟩ | ⟨i,rfl⟩ <;>
    exact ⟨p.property _ _, fun _ => p.property _ _, fun _ => p.property _ _⟩

private theorem unpack_inj {A B C : Type} : Function.Injective (@unpack A B C) := by
  intro p q h
  apply Subtype.ext
  apply Prod.ext <;> funext i <;> cases i with
  | inl i =>
    cases i with
    | none => first | exact congrArg TwoBlocks.Painting.root h | exact congrArg TwoBlocks.Painting.extra h
    | some a => first
                | exact congrFun (congrArg TwoBlocks.Painting.left₁ h) a
                | exact congrFun (congrArg TwoBlocks.Painting.right₁ h) a
  | inr i => first
             | exact congrFun (congrArg TwoBlocks.Painting.left₂ h) i
             | exact congrFun (congrArg TwoBlocks.Painting.right₂ h) i

private def pack {A B C : Type} (q : {p : TwoBlocks.Painting C A B A B // TwoBlocks.Target p}) :
    Bicol (Option A) B C × Bicol (Option A) B C :=
  (⟨⟨fun i => i.elim q.val.root q.val.left₁, q.val.right₁⟩,
    fun i => by cases i <;> first | exact q.property.1 | exact q.property.2.1 _⟩,
   ⟨⟨fun i => i.elim q.val.extra q.val.left₂, q.val.right₂⟩,
    fun i => by cases i <;> first | exact q.property.2.2.1 | exact q.property.2.2.2 _⟩)

private theorem pack_inj {A B C : Type} : Function.Injective (@pack A B C) := by
  rintro ⟨⟨a,b,c,d,e,f⟩,hp⟩ ⟨⟨a',b',c',d',e',f'⟩,hq⟩ h
  have ll := congrArg (fun p : Bicol (Option A) B C × Bicol (Option A) B C => p.1.val.1) h
  have rl := congrArg (fun p : Bicol (Option A) B C × Bicol (Option A) B C => p.2.val.1) h
  have ha : a = a' := congrFun ll none
  have hb : b = b' := congrFun rl none
  have hc : c = c' := funext fun i => congrFun ll (some i)
  have he : e = e' := funext fun i => congrFun rl (some i)
  have hd : d = d' := congrArg (fun p : Bicol (Option A) B C × Bicol (Option A) B C => p.1.val.2) h
  have hf : f = f' := congrArg (fun p : Bicol (Option A) B C × Bicol (Option A) B C => p.2.val.2) h
  cases ha; cases hb; cases hc; cases hd; cases he; cases hf
  rfl

noncomputable def blockInjection (A B C : Type) :
    Split A B C ↪ Bicol (Option A) B C × Bicol (Option A) B C := by
  classical
  exact ⟨fun p => pack (TwoBlocks.embed ⟨unpack p, unpack_valid p⟩),
    fun _ _ h => unpack_inj (congrArg Subtype.val
      (TwoBlocks.embed_injective (pack_inj h)))⟩

noncomputable def graphCount (k a b : ℕ) := Nat.card (Bicol (Fin a) (Fin b) (Fin k))

private def unused {k a : ℕ} (f : Fin a → Fin k) :=
  ((List.finRange k).filter fun i => !(List.ofFn f).contains i)

private def byLeft {k a b : ℕ} :
    Bicol (Fin a) (Fin b) (Fin k) ≃
      (Σ f : Fin a → Fin k, Fin b → {c : Fin k // c ∈ unused f}) where
  toFun p := ⟨p.val.1, fun j => ⟨p.val.2 j, by
    simp only [unused, List.mem_filter, List.mem_finRange, true_and,
      Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not, List.mem_ofFn]
    exact fun ⟨i,h⟩ => p.property i j h⟩⟩
  invFun p := ⟨(p.1, fun j => (p.2 j).val), fun i j h => by
    have m := (p.2 j).property
    simp only [unused, List.mem_filter, List.mem_finRange, true_and,
      Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not, List.mem_ofFn] at m
    exact m ⟨i,h⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem sumFlat {α : Type} (xs : List α) (f : α → List ℕ) :
    (xs.flatMap f).sum = (xs.map (fun a => (f a).sum)).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [ih]

private theorem totalWords (k a : ℕ) (g : List (Fin k) → ℕ) :
    ((wordsOfLength k a).map g).sum = ∑ f : Fin a → Fin k, g (List.ofFn f) := by
  induction a generalizing g with
  | zero => simp [wordsOfLength]
  | succ a ih =>
    let e := Fin.consEquiv (n := a) (fun _ => Fin k)
    rw [← Equiv.sum_comp e (fun f => g (List.ofFn f)), Fintype.sum_prod_type]
    simp only [wordsOfLength, List.map_flatMap, sumFlat, List.map_map]
    rw [Fin.sum_univ_def]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    rw [ih]
    apply Finset.sum_congr rfl
    intro f _
    simp [e,Fin.consEquiv,List.ofFn_succ]

theorem count_eq_graphCount (k a b : ℕ) : bipartiteCount k a b = graphCount k a b := by
  classical
  rw [graphCount, Nat.card_congr (@byLeft k a b), Nat.card_eq_fintype_card,
    Fintype.card_sigma, bipartiteCount, totalWords]
  apply Finset.sum_congr rfl
  intro f _
  rw [Fintype.card_fun,Fintype.card_fin]
  change (unused f).length^b = _
  congr 1
  let s := (unused f).toFinset
  have he := Fintype.card_of_subtype s (p := fun c => c ∈ unused f)
    (by intro c; simp [s])
  rw [he]
  exact (List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)).symm

theorem two_block_count (k s : ℕ) (hs : 1 ≤ s) :
    graphCount k (2*s-1) (2*s+3) ≤ (graphCount k s (s+1))^2 := by
  classical
  let A := Fin (s-1)
  let B := Fin (s+1)
  let C := Fin k
  have ea : Option A ⊕ A ≃ Fin (2*s-1) :=
    Fintype.equivFinOfCardEq (by simp [A]; omega)
  have eb : Option B ⊕ B ≃ Fin (2*s+3) :=
    Fintype.equivFinOfCardEq (by simp [B]; omega)
  have ec : Option A ≃ Fin s := Fintype.equivFinOfCardEq (by simp [A]; omega)
  have bound := Nat.card_le_card_of_injective _ (blockInjection A B C).injective
  rw [Nat.card_prod, Nat.card_congr (changeSides (C := C) ea eb),
      Nat.card_congr (changeSides (C := C) ec (Equiv.refl B))] at bound
  simpa [graphCount,pow_two,B,C] using bound

end Davies
