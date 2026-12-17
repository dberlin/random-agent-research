module
public import QCompiler
@[expose] public section
namespace MissingWord.Quantum.Block
open MissingWord.Xor Finset Function Matrix
open scoped Classical
noncomputable section
variable {X I J Z T : Type} [Fintype I] [Fintype J] [Fintype T] {c d n a m L R : ℕ}

def Synth (c : ℕ) (v : Z → Stream X I) := ∀ (T : Type) [Fintype T] (d : ℕ) (w : Stream X T) (z : T → Z),
  Shared d w → Shared (d+c) (fun x y (i : T × I) => w x y i.1*v (z i.1) x y i.2)

def parallel (v : Z → Stream X I) (L : ℕ) : Z → Stream X (Fin L → I) :=
  fun z x y i => ∏ l,v z x y (i l)

theorem Synth.parallelize {v : Z → Stream X I} (p : Synth c v) (L : ℕ) :
    Synth (L*c) (parallel v L) := by
  induction L with
  | zero =>
    intro T _ d w z h
    let e : T × (Fin 0 → I) ≃ T := ⟨Prod.fst,fun i => (i,Fin.elim0),
      fun _ => Prod.ext rfl (Subsingleton.elim ..),fun _ => rfl⟩
    simp only [zero_mul,add_zero,parallel,Finset.univ_eq_empty,prod_empty,mul_one]
    exact h.reindex e
  | succ l ih =>
    intro T _ d w z h
    let e : T × (Fin (l+1) → I) ≃ (T × I) × (Fin l → I) :=
      ((Equiv.refl T).prodCongr (Fin.consEquiv (fun _ => I)).symm).trans (Equiv.prodAssoc ..).symm
    have q := (ih _ _ _ (fun i => z i.1) (p T d w z h)).reindex e
    rw [show d+(l+1)*c = d+c+l*c by ring]
    convert q using 1; funext x y i
    rw [parallel,Fin.prod_univ_succ,mul_assoc]; rfl

theorem Synth.run {v : Unit → Stream X I} (p : Synth c v) : Shared c (v ()) := by
  let e : I ≃ Unit × I := ⟨fun i => ((),i),Prod.snd,fun _ => rfl,fun _ => rfl⟩
  have t := (p Unit _ _ id (Shared.initial X)).reindex e
  simp only [zero_add,one_mul] at t; exact t

abbrev Instance (n : ℕ) := Rows (2^n) (n+1)

def index (n : ℕ) : Wire n ≃ Fin (2^n) := Fintype.equivOfCardEq (by simp [Wire])

def leftInput (x : Instance n) : Input n := fun i => x (index n i)
def rightInput (y : Instance n) (z : Label n) : Input n := fun i k => y (index n i) k ^^ z k

theorem match_iff (x y : Instance n) (z : Label n) (i : Wire n) :
    leftInput x i=rightInput y z i ↔ z=plus x y (index n i) := by
  simp only [leftInput,rightInput,plus,funext_iff]; apply forall_congr'; intro k
  cases x (index n i) k <;> cases y (index n i) k <;> cases z k <;> decide

def rows (x y : Instance n) (z : Label n) := hits (leftInput x) (rightInput y z)

theorem correct_iff (x y : Instance n) (z : Label n) : z ∈ valid x y ↔ rows x y z = ∅ := by
  simp only [valid,mem_filter,mem_univ,true_and,rows,hits,filter_eq_empty_iff,match_iff]
  constructor
  · exact fun p i _ => p _
  · intro p i; obtain ⟨k,rfl⟩ := (index n).surjective i; exact p (x:=k) trivial

abbrev Trial (n j : ℕ) := Seed n j × Wire n
abbrev Attempt (n j R : ℕ) := Label n × (Fin R → Trial n j)

def seedBits (n j : ℕ) := (n+1)*(j+10)*j

def seedWire (n j : ℕ) : Seed n j ↪ Wire (seedBits n j) := by
  apply Classical.choice; apply Embedding.nonempty_of_card_le
  rw [Fintype.card_pi]; simp only [Hash,Label,Wire,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  apply le_trans (prod_le_prod (g:=fun _ : Fin j => (2^(n+1))^(j+10)) ?_)
  · simp [seedBits,pow_mul]
  · intro k _; exact Nat.pow_le_pow_right (by positivity) (by omega)

def amplitude (a j : ℕ) (z : Label n) (x y : Instance n) (i : Trial n j) :=
    scale (Seed n j)*scale (Wire n)*state a (marks (leftInput x) (rightInput y z) i.1) j i.2

def trialCost (n a j : ℕ) := seedBits n j+n+work n a j

theorem trial (n a j : ℕ) : Synth (trialCost n a j) (amplitude (n:=n) a j) := by
  intro T _ d w z h
  have q := (runSearch (h.adjoin (seedWire n j)) (fun x _ => leftInput (n:=n) x)
    (fun y i => rightInput y (z i.1)) Prod.snd a).reindex (Equiv.prodAssoc ..).symm
  rw [trialCost,← Nat.add_assoc,← Nat.add_assoc]
  convert q using 1; funext x y i; simp only [amplitude,Equiv.prodAssoc_symm_apply,mul_assoc]

def weight (n a j R : ℕ) (_ : Unit) (x y : Instance n) (i : Attempt n j R) :=
  scale (Label n)*parallel (amplitude a j) R i.1 x y i.2

def proposalCost (n a j R : ℕ) := n+1+R*trialCost n a j

theorem proposal (n a j R : ℕ) : Synth (proposalCost n a j R) (weight n a j R) := by
  intro T _ d w _ h
  have q := ((trial n a j).parallelize R _ _ _ Prod.snd (h.adjoin (Embedding.refl (Label n)))).reindex
    (Equiv.prodAssoc ..).symm
  rw [proposalCost,← Nat.add_assoc]
  convert q using 1; funext x y i; simp only [weight,Equiv.prodAssoc_symm_apply,mul_assoc]

theorem batch (n a j R L : ℕ) : Shared (L*proposalCost n a j R) (parallel (weight n a j R) L ()) :=
  ((proposal n a j R).parallelize L).run

#print axioms trial
#print axioms batch
end
end MissingWord.Quantum.Block
