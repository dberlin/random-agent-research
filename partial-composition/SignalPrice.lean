module
public import SignalShift
import all PadTree

@[expose] public section
namespace PartialComposition.Secret.Linear.Signal
open LocalRead Finset
open scoped Classical
noncomputable section
variable {N : ℕ}

def origin (N : ℕ) (l : List ℕ) : Place N l :=
  position N l ⟨0, by unfold groups; positivity⟩

def price (v : Valid N) (l : List ℕ) : ℕ :=
  sInf {d | ∃ J : Finset (Group N), J.card = d ∧ Stops v l (origin N l) J}

def cost (v : Valid N) (extra : ℕ) : List ℕ → ℕ
  | [] => 1
  | _ :: l => cost v extra l * (price v l + extra)

theorem node_lt (l : List ℕ) (p : Place N l) (b : Bool) (s a : ℕ) :
    node N l p b s a < inputs N l := by
  cases l with
  | nil => exact Bool.toNat_lt _
  | cons t l =>
    change finish t l p.2 s a b < weight (bits N) l * (groups N * alphabet t)
    unfold finish
    exact Fin.isLt _

theorem decode_all (v : Valid N) {x y : ℕ} (hx : x < 2^labels N) (hy : y < 2^labels N)
    {r u : ℕ} (h : ∀ j, halfBit v j x r = halfBit v j y u) : x = y := by
  exact (RecoveryBound.syndrome v x r hx).symm.trans
    ((congrArg (fun f => (reader N f).val) (funext h)).trans (RecoveryBound.syndrome v y u hy))

theorem minimum (v : Valid N) (l : List ℕ) (p : Place N l) (J : Finset (Group N))
    (h : Stops v l p J) : price v l ≤ J.card :=
  Nat.sInf_le (s := {d | ∃ I : Finset (Group N), I.card = d ∧ Stops v l (origin N l) I})
    ⟨J,rfl,(stops_iff v l p _ J).mp h⟩

theorem optimum (v : Valid N) (l : List ℕ) (room : inputs N l < 2^labels N) :
    ∃ J : Finset (Group N), J.card = price v l ∧ ∀ p, Stops v l p J := by
  let p := origin N l
  have all : Stops v l p univ := by
    rintro b c g h ⟨a,r,hg⟩ ⟨a',r',hh⟩ agree
    have eq := decode_all v ((node_lt l p b 0 a).trans room) ((node_lt l p c 0 a').trans room)
      (r:=r) (u:=r') (fun j => (hg j).symm.trans ((agree j (mem_univ _)).trans (hh j)))
    exact (node_bit l p b 0 a).symm.trans ((congrArg (fun x : ℕ => x.testBit (RecoveryBound.target l))
      eq).trans (node_bit l p c 0 a'))
  obtain ⟨J, size, stop⟩ := Nat.sInf_mem
    (s := {d | ∃ I : Finset (Group N), I.card = d ∧ Stops v l p I}) ⟨_,univ,rfl,all⟩
  exact ⟨J,size,fun q => (stops_iff v l p q J).mp stop⟩

theorem quarter (large : 16 ≤ depth N) (v : Valid N) (l : List ℕ)
    (p : Place N l) (J : Finset (Group N)) (h : Stops v l p J) : groups N ≤ 4*J.card := by
  by_contra! bad
  have dv : 4 ∣ groups N := dvd_trans (by decide : 4 ∣ 8) (group_bound large).2.2
  have small : J.card < groups N / 4 := by omega
  let x := node N l p false 0 0
  let y := node N l p true 0 0
  let s := Fin.ofNat (2^labels N) x
  let u := Fin.ofNat (2^labels N) y
  let f := selectPattern (reader N) s (v.count _) v.le
  let g := selectPattern (reader N) u (v.count _) v.le
  let z := f 0
  have pos : 0 < Nat.card {b // reader N b = u ∧ ∀ j ∈ J, b j = z.val j} := by
    rw [← reader_marginals large J small s u z.val]
    exact Nat.card_pos_iff.mpr ⟨⟨⟨z.val,z.property,fun _ _ => rfl⟩⟩,inferInstance⟩
  obtain ⟨w,hw,agree⟩ := (Nat.card_pos_iff.mp pos).1
  obtain ⟨r,hr⟩ := g.surjective ⟨w,hw⟩
  apply Bool.false_ne_true
  exact h false true z.val w ⟨0,0,fun _ => rfl⟩
    ⟨0,r.val,fun j => by
      simp only [halfBit, Fin.ofNat_val_eq_self]
      exact congrArg (fun a => a.val j) hr.symm⟩ (fun j hj => (agree j hj).symm)

#check optimum
#print axioms optimum
#check quarter
#print axioms quarter
end
end PartialComposition.Secret.Linear.Signal
