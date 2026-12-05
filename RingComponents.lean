import CollisionClassification

namespace Davies.Machine
open Function

/-- Colorings of a cyclically ordered list. At length two the two
inequalities describe the same undirected edge. -/
abbrev RingColor (k t : ℕ) := {f : Fin t → Fin k // ∀ i, f i ≠ f (shift i 1)}

theorem offset_components (k a d : ℕ) (ha : 0<a) :
    offsetCount k a d = (Nat.card (RingColor k (a/a.gcd d)))^(a.gcd d) := by
  classical
  let g := a.gcd d
  let t := a/g
  let s := d/g
  have hg : 0<g := Nat.gcd_pos_of_pos_left d ha
  have ag : t*g=a := Nat.div_mul_cancel (Nat.gcd_dvd_left a d)
  have dg : s*g=d := Nat.div_mul_cancel (Nat.gcd_dvd_right a d)
  have ht : 0<t := Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left a d)) hg
  have cop : Nat.Coprime t s := Nat.coprime_div_gcd_div_gcd hg
  let mulIdx (i : Fin t) : Fin t := ⟨(s*i.val)%t,Nat.mod_lt _ ht⟩
  have inj : Injective mulIdx := by
    intro i j h
    have eq : Nat.ModEq t (s*i.val) (s*j.val) := congrArg Fin.val h
    exact Fin.ext ((Nat.ModEq.cancel_left_of_coprime cop eq).eq_of_lt_of_lt i.isLt j.isLt)
  let m := Equiv.ofBijective mulIdx (Finite.injective_iff_bijective.mp inj)
  let e : Fin t × Fin g ≃ Fin a := ((m.prodCongr (Equiv.refl _)).trans finProdFinEquiv).trans (finCongr ag)
  have raw (i : Fin t) (r : Fin g) : Nat.ModEq a (e (i,r)).val (r.val+g*(s*i.val)) := by
    change Nat.ModEq a (r.val+g*((s*i.val)%t)) _
    rw [← ag,Nat.mul_comm t g]
    exact ((Nat.mod_modEq _ t).mul_left' g).add_left r.val
  have step (i : Fin t) (r : Fin g) : e (shift i 1,r) = shift (e (i,r)) d := by
    have h : Nat.ModEq t (shift i 1).val (i.val+1) := Nat.mod_modEq _ t
    have eq := ((h.mul_left s).mul_left' g).add_left r.val
    rw [Nat.mul_comm g t,ag] at eq
    have h' := (raw (shift i 1) r).trans eq
    have ar : r.val+g*(s*(i.val+1))=r.val+g*(s*i.val)+d := by rw [← dg]; ring
    rw [ar] at h'
    have matchIdx := h'.trans ((raw i r).symm.add_right d)
    apply Fin.ext; change _ = ((e (i,r)).val+d)%a; simpa only [Nat.ModEq,Nat.mod_eq_of_lt (e (shift i 1,r)).isLt] using matchIdx
  let split : {f : Fin a → Fin k // ∀ i, f i ≠ f (shift i d)} ≃ (Fin g → RingColor k t) := {
    toFun f r := ⟨fun i => f.val (e (i,r)),fun i => by change f.val (e (i,r)) ≠ f.val (e (shift i 1,r)); rw [step]; exact f.property _⟩
    invFun z := ⟨fun q => (z (e.symm q).2).val (e.symm q).1,by
      intro q
      obtain ⟨⟨i,r⟩,rfl⟩ := e.surjective q
      simpa only [← step,Equiv.symm_apply_apply] using (z r).property i⟩
    left_inv f := by apply Subtype.ext; funext q; simp
    right_inv z := by funext r; apply Subtype.ext; funext i; simp }
  simpa [offsetCount,Nat.card_fun] using Nat.card_congr split

end Davies.Machine
