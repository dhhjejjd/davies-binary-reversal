import RingComponents
import Mathlib.Data.Fin.Tuple.Basic

namespace Davies.Machine
namespace RingCounting

private abbrev Path (k t : ℕ) :=
  {f : Fin (t+1) → Fin k // ∀ i : Fin t, f i.castSucc ≠ f i.succ}

private def cut {k t : ℕ} (p : Path k (t+1)) : Path k t :=
  ⟨fun i => p.val i.castSucc,fun i => p.property i.castSucc⟩

private def append {k t : ℕ} (p : Path k t) (c : Fin k) (hc : p.val (Fin.last t) ≠ c) :
    Path k (t+1) :=
  ⟨Fin.snoc p.val c,fun i => by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.snoc_castSucc,Fin.succ_last,Fin.snoc_last] using hc
    · simpa only [← Fin.castSucc_succ,Fin.snoc_castSucc] using p.property j⟩

private theorem cut_append {k t} (p : Path k t) (c : Fin k) (hc) :
    cut (append p c hc) = p := by apply Subtype.ext; funext i; simp [cut,append]

private theorem rebuild {k t} (p : Path k (t+1)) :
    ∀ h, append (cut p) (p.val (Fin.last (t+1))) h = p := by
  intro h; apply Subtype.ext; exact Fin.snoc_init_self p.val

private theorem last_edge {k t} (p : Path k (t+1)) :
    (cut p).val (Fin.last t) ≠ p.val (Fin.last (t+1)) := p.property (Fin.last t)

private theorem path_count (k t : ℕ) : Nat.card (Path (k+1) t) = (k+1)*k^t := by
  induction t with
  | zero =>
    let e : Path (k+1) 0 ≃ Fin (k+1) := {
      toFun p := p.val 0
      invFun c := ⟨fun _ => c,fun i => Fin.elim0 i⟩
      left_inv p := by apply Subtype.ext; funext i; exact congrArg p.val (Fin.ext (by omega))
      right_inv _ := rfl }
    simpa using Nat.card_congr e
  | succ t ih =>
    let e : Path (k+1) (t+1) ≃ Path (k+1) t × Fin k := {
      toFun p := (cut p,(finSuccAboveEquiv ((cut p).val (Fin.last t))).symm
        ⟨_,(last_edge p).symm⟩)
      invFun z := append z.1 ((finSuccAboveEquiv (z.1.val (Fin.last t))) z.2).val
        ((finSuccAboveEquiv (z.1.val (Fin.last t))) z.2).property.symm
      left_inv p := by simp only [Equiv.apply_symm_apply]; apply rebuild
      right_inv z := by
        rcases z with ⟨p,i⟩
        apply Prod.ext
        · apply cut_append
        · apply (finSuccAboveEquiv _).injective
          rw [Equiv.apply_symm_apply]
          apply Subtype.ext
          simp only [append,cut,Fin.snoc_last]
          exact congrArg (fun z : Fin (k+1) => ((finSuccAboveEquiv z) i).val)
            (Fin.snoc_castSucc (α := fun _ => Fin (k+1)) _ p.val (Fin.last t)).symm }
    have h := Nat.card_congr e
    rw [Nat.card_prod,ih] at h
    simpa [pow_succ,Nat.mul_assoc] using h

private theorem ring_iff {k t} (f : Fin (t+1) → Fin k) :
    (∀ i, f i ≠ f (shift i 1)) ↔
      (∀ i : Fin t, f i.castSucc ≠ f i.succ) ∧ f (Fin.last t) ≠ f 0 := by
  have st (i : Fin t) : shift i.castSucc 1 = i.succ :=
    Fin.ext (Nat.mod_eq_of_lt (by omega : i.val+1 < t+1))
  have en : shift (Fin.last t) 1 = 0 := Fin.ext (by simp [shift])
  constructor
  · intro h; exact ⟨fun i => st i ▸ h i.castSucc,en ▸ h (Fin.last t)⟩
  · rintro ⟨h,last⟩ i; refine Fin.lastCases (by simpa [en] using last) (fun j => ?_) i
    simpa [st] using h j

private theorem path_split (k t : ℕ) :
    Nat.card (Path k (t+1)) = Nat.card (RingColor k (t+2)) + Nat.card (RingColor k (t+1)) := by
  classical
  let P := Path k (t+1)
  let openEnds (p : P) := p.val (Fin.last (t+1)) ≠ p.val 0
  let ring : {p : P // openEnds p} ≃ RingColor k (t+2) := {
    toFun p := ⟨p.val.val,(ring_iff _).mpr ⟨p.val.property,p.property⟩⟩
    invFun f := ⟨⟨f.val,((ring_iff _).mp f.property).1⟩,((ring_iff _).mp f.property).2⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  let shorter : {p : P // ¬openEnds p} ≃ RingColor k (t+1) := {
    toFun p := ⟨(cut p.val).val,(ring_iff _).mpr ⟨(cut p.val).property,by
      have eq : p.val.val (Fin.last (t+1))=p.val.val 0 := not_ne_iff.mp p.property
      change (cut p.val).val (Fin.last t) ≠ p.val.val 0
      simpa only [eq] using last_edge p.val⟩⟩
    invFun f := ⟨append ⟨f.val,((ring_iff _).mp f.property).1⟩ (f.val 0) ((ring_iff _).mp f.property).2,
      by simp [openEnds,append]⟩
    left_inv p := by
      apply Subtype.ext
      have eq : p.val.val (Fin.last (t+1))=p.val.val 0 := not_ne_iff.mp p.property
      apply Subtype.ext; funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa [append,cut] using eq.symm
      · simp [append,cut]
    right_inv f := by apply Subtype.ext; funext i; simp [append,cut] }
  have eq := Nat.card_congr ((Equiv.sumCompl openEnds).symm.trans (ring.sumCongr shorter))
  simpa only [Nat.card_eq_fintype_card,Fintype.card_sum] using eq

/-- The cycle polynomial in signed arithmetic, including the single-edge t=2 case. -/
theorem ring_count (k t : ℕ) (ht : 0<t) :
    (Nat.card (RingColor (k+1) t) : ℤ) = (k:ℤ)^t + (-1:ℤ)^t * k := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  clear ht
  induction s with
  | zero =>
    have none : IsEmpty (RingColor (k+1) 1) := ⟨fun f => f.property 0 (congrArg f.val (Subsingleton.elim _ _))⟩
    simp [Nat.card_of_isEmpty]
  | succ s ih =>
    have sum := path_split (k+1) s
    rw [path_count] at sum
    have cast := congrArg (fun x : ℕ => (x : ℤ)) sum
    push_cast at cast
    rw [ih] at cast
    rw [pow_succ (k:ℤ) (s+1),pow_succ (-1:ℤ) (s+1)]
    simp only [Nat.succ_eq_add_one] at cast ⊢
    linear_combination -cast

end RingCounting
end Davies.Machine
