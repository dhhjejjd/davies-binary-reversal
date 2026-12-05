import Bipartite
import PaletteMoments
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

namespace Davies.Palette

abbrev Onto (A B : Type) := {f : A → B // Function.Surjective f}

private abbrev Apart (A B : Type) (b : B) :=
  {f : A → B // ∀ y, y ≠ b → ∃ a, f a = y}

private def splitHead (x : ℕ) (B : Type) :
    Onto (Fin (x+1)) B ≃ Σ b : B, Apart (Fin x) B b where
  toFun f := ⟨f.val 0, fun i => f.val i.succ, fun y hy => by
    obtain ⟨j, hj⟩ := f.property y
    refine Fin.cases (motive := fun j => f.val j = y → ∃ i : Fin x, f.val i.succ = y)
      (fun e => (hy e.symm).elim) (fun i h => ⟨i,h⟩) j hj⟩
  invFun p := ⟨Fin.cons p.1 p.2.val, fun y => by
    by_cases e : y = p.1
    · exact ⟨0,by simp [e]⟩
    · obtain ⟨j,hj⟩ := p.2.property y e
      exact ⟨j.succ,by simpa using hj⟩⟩
  left_inv f := Subtype.ext (funext (Fin.cases rfl (fun _ => rfl)))
  right_inv p := by cases p; rfl

private noncomputable def splitTail (A B : Type) (b : B) :
    Apart A B b ≃ Onto A B ⊕ Onto A {y : B // y ≠ b} := by
  classical
  let go : Apart A B b → Onto A B ⊕ Onto A {y : B // y ≠ b} := fun f =>
    if hit : ∃ a, f.val a = b then
      Sum.inl ⟨f.val, fun y => by
        by_cases e : y = b
        · exact e ▸ hit
        · exact f.property y e⟩
    else Sum.inr ⟨(fun a => ⟨f.val a, fun h => hit ⟨a,h⟩⟩), fun y => by
      obtain ⟨a,ha⟩ := f.property y.val y.property
      exact ⟨a,Subtype.ext ha⟩⟩
  let back : Onto A B ⊕ Onto A {y : B // y ≠ b} → Apart A B b
    | .inl f => ⟨f.val, fun y _ => f.property y⟩
    | .inr f => ⟨fun a => (f.val a).val, fun y h => by
        obtain ⟨a,ha⟩ := f.property ⟨y,h⟩
        exact ⟨a, congrArg Subtype.val ha⟩⟩
  refine ⟨go,back,?_,?_⟩
  · intro f
    dsimp [go]
    split <;> rfl
  · rintro (f|f)
    · simp [back,go,f.property b]
    · have miss : ¬ ∃ a, (f.val a).val = b := fun ⟨a,h⟩ => (f.val a).property h
      simp [go,back,miss]

private def relabel {A B C : Type} (e : B ≃ C) : Onto A B ≃ Onto A C where
  toFun f := ⟨e ∘ f.val, e.surjective.comp f.property⟩
  invFun f := ⟨e.symm ∘ f.val, e.symm.surjective.comp f.property⟩
  left_inv _ := Subtype.ext (funext fun _ => e.symm_apply_apply _)
  right_inv _ := Subtype.ext (funext fun _ => e.apply_symm_apply _)

theorem ontoWords_card (x i : ℕ) :
    ontoWords x i = Nat.card (Onto (Fin x) (Fin i)) := by
  classical
  induction x generalizing i with
  | zero =>
    cases i with
    | zero =>
      let e : Onto (Fin 0) (Fin 0) ≃ Unit :=
        { toFun := fun _ => ()
          invFun := fun _ => ⟨id, Function.surjective_id⟩
          left_inv := fun _ => Subtype.ext (funext fun j => j.elim0)
          right_inv := fun _ => rfl }
      rw [Nat.card_congr e]
      simp [ontoWords]
    | succ i =>
      let _ : IsEmpty (Onto (Fin 0) (Fin (i+1))) :=
        ⟨fun f => by obtain ⟨a,_⟩ := f.property 0; exact a.elim0⟩
      simp [ontoWords]
  | succ x ih =>
    cases i with
    | zero =>
      let _ : IsEmpty (Onto (Fin (x+1)) (Fin 0)) := ⟨fun f => (f.val 0).elim0⟩
      simp [ontoWords]
    | succ i =>
      rw [Nat.card_congr (splitHead x (Fin (i+1))), Nat.card_eq_fintype_card,
        Fintype.card_sigma]
      have tail (b : Fin (i+1)) : Fintype.card (Apart (Fin x) (Fin (i+1)) b) =
          ontoWords x i + ontoWords x (i+1) := by
        let e : {y : Fin (i+1) // y ≠ b} ≃ Fin i :=
          Fintype.equivFinOfCardEq (by simp)
        rw [← Nat.card_eq_fintype_card, Nat.card_congr (splitTail (Fin x) _ b),
          Nat.card_sum, Nat.card_congr (relabel (A := Fin x) e), ← ih, ← ih, Nat.add_comm]
      simp [ontoWords, tail]

private abbrev Partition (k a b : ℕ) :=
  Σ s : Finset (Fin k), Onto (Fin a) ↥s × (Fin b → ↥sᶜ)

private def forget {k a b : ℕ} (p : Partition k a b) : Bicol (Fin a) (Fin b) (Fin k) :=
  ⟨(fun i => (p.2.1.val i).val, fun j => (p.2.2 j).val), fun i j eq =>
    (Finset.mem_compl.mp (p.2.2 j).property) (by change (p.2.1.val i).val = (p.2.2 j).val at eq; rw [← eq]; exact (p.2.1.val i).property)⟩

private theorem support {k a : ℕ} (s : Finset (Fin k)) (f : Onto (Fin a) ↥s) :
    Finset.univ.image (fun i => (f.val i).val) = s := by
  ext c
  constructor
  · rintro h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact (f.val i).property
  · intro hc
    obtain ⟨i,hi⟩ := f.property ⟨c,hc⟩
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,congrArg Subtype.val hi⟩

private theorem forget_bijective (k a b : ℕ) : Function.Bijective (@forget k a b) := by
  constructor
  · rintro ⟨s,f,g⟩ ⟨t,h,j⟩ eq
    have l := congrArg (fun p : Bicol (Fin a) (Fin b) (Fin k) => p.val.1) eq
    have r := congrArg (fun p : Bicol (Fin a) (Fin b) (Fin k) => p.val.2) eq
    change (fun i => (f.val i).val) = (fun i => (h.val i).val) at l
    have st := congrArg (fun v : Fin a → Fin k => Finset.univ.image v) l
    rw [support, support] at st
    subst t
    have fh : f = h := Subtype.ext (funext fun i => Subtype.ext (congrFun l i))
    have gj : g = j := funext fun i => Subtype.ext (congrFun r i)
    cases fh; cases gj; rfl
  · intro p
    let s := Finset.univ.image p.val.1
    let f : Fin a → ↥s := fun i => ⟨_,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
    have hf : Function.Surjective f := by
      intro c
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp c.property
      exact ⟨i,Subtype.ext hi⟩
    let g : Fin b → ↥sᶜ := fun j => ⟨p.val.2 j,Finset.mem_compl.mpr (by
      intro hc
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hc
      exact p.property i j hi)⟩
    exact ⟨⟨s,⟨f,hf⟩,g⟩,rfl⟩

theorem bipartite_palette_sum (k a b : ℕ) :
    bipartiteCount k a b =
      ∑ i ∈ Finset.range (k+1), k.choose i * (ontoWords a i * (k-i)^b) := by
  classical
  rw [count_eq_graphCount, graphCount,
    ← Nat.card_congr (Equiv.ofBijective _ (forget_bijective k a b)),
    Nat.card_eq_fintype_card, Fintype.card_sigma]
  have term (s : Finset (Fin k)) :
      Fintype.card (Onto (Fin a) ↥s × (Fin b → ↥sᶜ)) =
        ontoWords a s.card * (k-s.card)^b := by
    let e : ↥s ≃ Fin s.card := Fintype.equivFinOfCardEq (by simp)
    rw [Fintype.card_prod, Fintype.card_fun, ← Nat.card_eq_fintype_card (α := Onto (Fin a) ↥s),
      Nat.card_congr (relabel (A := Fin a) e), ← ontoWords_card]
    simp
  simp_rw [term]
  let g := fun i => ontoWords a i * (k-i)^b
  have h := Finset.sum_powerset (Finset.univ : Finset (Fin k)) (fun s => g s.card)
  simp only [Finset.powerset_univ, Finset.card_univ, Fintype.card_fin, Finset.sum_powersetCard,
    nsmul_eq_mul] at h
  exact h

end Davies.Palette
