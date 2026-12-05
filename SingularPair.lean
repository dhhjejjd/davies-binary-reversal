import OrbitCard
import Mathlib.Tactic.Linarith
import Mathlib.Logic.Equiv.Fin.Basic

namespace Davies.Machine
open Function

private abbrev Drop {Q : Type} (x : Q) := {q : Q // q≠x}

private def leafEquiv {Q : Type} [DecidableEq Q] {k : ℕ} (x : Q) (root : Drop x)
    (P : (Drop x → Fin (k+1)) → Prop) :
    {f : Q → Fin (k+1) // P (fun q => f q.val) ∧ f x ≠ f root.val} ≃
      {g : Drop x → Fin (k+1) // P g} × Fin k := by
  let extend (g : Drop x → Fin (k+1)) (i : Fin k) (q : Q) : Fin (k+1) :=
    if h : q=x then ((finSuccAboveEquiv (g root)) i).val else g ⟨q,h⟩
  have atRoot (g : Drop x → Fin (k+1)) (i) (q : Drop x) : extend g i q.val = g q := by
    simp [extend,q.property]
  refine {
    toFun := fun f => (⟨_,f.property.1⟩,(finSuccAboveEquiv (f.val root.val)).symm ⟨_,f.property.2⟩)
    invFun := fun z => ⟨extend z.1.val z.2,by
      constructor
      · simpa only [atRoot] using z.1.property
      · rw [atRoot]; simpa [extend] using ((finSuccAboveEquiv (z.1.val root)) z.2).property⟩
    left_inv := ?_, right_inv := ?_ }
  · intro f; apply Subtype.ext; funext q
    by_cases h : q=x
    · simp [h,extend]
    · simp [extend,h]
  · rintro ⟨g,i⟩; apply Prod.ext
    · apply Subtype.ext; funext q; exact atRoot _ _ _
    · apply (finSuccAboveEquiv _).injective; rw [Equiv.apply_symm_apply]
      apply Subtype.ext; simp [extend,root.property]
      apply congrArg (fun z : Fin (k+1) => ((finSuccAboveEquiv z) i).val)
      split
      · exact False.elim (root.property (by assumption))
      · rfl

private theorem edge_card {Q : Type} [Fintype Q] [DecidableEq Q] (k : ℕ) (x a : Q) (ne : a≠x) :
    Nat.card {f : Q → Fin (k+1) // f x ≠ f a} = (k+1)^(Fintype.card Q-1)*k := by
  classical
  let eq := leafEquiv (k:=k) x ⟨a,ne⟩ (fun _ => True)
  have dim : Fintype.card (Drop x) = Fintype.card Q-1 := by
    simpa using Fintype.card_subtype_compl (· = x)
  have c := Nat.card_congr eq
  simpa [Nat.card_prod,Nat.card_fun,dim,Nat.card_eq_fintype_card] using c

private theorem two_edge_card {n k : ℕ} (u v : Bool → Fin n)
    (ne : ∀ b, u b ≠ v b) (hn : 2≤n) :
    k^2*(k+1)^(n-2) ≤ (properTwo (k:=k+1) u v).card := by
  classical
  let x := u false
  let a := v false
  let y := u true
  let b := v true
  let E := fun f : Fin n → Fin (k+1) => f x≠f a ∧ f y≠f b
  have iff (f) : f ∈ properTwo u v ↔ E f := by
    simp [properTwo,E,x,a,y,b,Bool.forall_bool]
  have card := Nat.card_congr (Equiv.subtypeEquivRight iff)
  change Nat.card ↥(properTwo (k:=k+1) u v) = _ at card
  have c : (properTwo (k:=k+1) u v).card = Nat.card {f // E f} := (by simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using card)
  rw [c]
  have peel (z r : Fin n) (hzx : z≠x) (hza : z≠a) (hr : r≠z) :
      Nat.card {f : Fin n → Fin (k+1) // f x≠f a ∧ f z≠f r} = k^2*(k+1)^(n-2) := by
    let x' : Drop z := ⟨x,hzx.symm⟩
    let a' : Drop z := ⟨a,hza.symm⟩
    let P := fun g : Drop z → Fin (k+1) => g x' ≠ g a'
    have h := Nat.card_congr (leafEquiv z ⟨r,hr⟩ P)
    have dim : Fintype.card (Drop z) = n-1 := by simpa using Fintype.card_subtype_compl (· = z)
    have e := edge_card k x' a' (fun eq => ne false (congrArg Subtype.val eq).symm)
    rw [Nat.card_prod] at h
    change _ = Nat.card {g : Drop z → Fin (k+1) // g x' ≠ g a'} * Nat.card (Fin k) at h
    rw [e,dim] at h
    simpa [Nat.sub_sub,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,pow_two] using h
  by_cases h : y≠x ∧ y≠a
  · exact (peel y b h.1 h.2 (ne true).symm).symm.le
  by_cases h' : b≠x ∧ b≠a
  · have flip (f : Fin n → Fin (k+1)) : E f ↔ f x≠f a ∧ f b≠f y := by simp only [E,ne_comm (a:=f y)]
    rw [Nat.card_congr (Equiv.subtypeEquivRight flip),peel b y h'.1 h'.2 (ne true)]
  · have redundant (f : Fin n → Fin (k+1)) : E f ↔ f x≠f a := by
      have nyb : y≠b := ne true
      dsimp [E]; grind
    rw [Nat.card_congr (Equiv.subtypeEquivRight redundant),edge_card k x a (ne false).symm,Fintype.card_fin]
    rw [show n-1=(n-2)+1 by omega,pow_succ (k+1) (n-2),pow_two]
    calc
      _ = (k+1)^(n-2)*k*k := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ k))

theorem both_singular_bound {n k : ℕ} (M : Machine (Fin n) (Fin (k+1)))
    (hn : 2≤n) (h : ∀ b, ¬Injective (M.step b)) :
    M.reachableColors.card ≤ (k+1)^n - k^2*(k+1)^(n-2) + 1 := by
  classical
  have pair (b) : ∃ q r, M.step b q=M.step b r ∧ q≠r := by
    by_contra! noPair
    exact h b (fun q r eq => noPair q r eq)
  choose u v prop using pair
  exact (M.singular_pair_bound u v (fun b => (prop b).1)).trans
    (Nat.add_le_add_right (Nat.sub_le_sub_left (two_edge_card u v (fun b => (prop b).2) hn) _) _)

end Davies.Machine
