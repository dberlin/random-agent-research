module
public import QTrial
@[expose] public section
namespace MissingWord.Quantum.Block
open MissingWord.Xor Finset Function Matrix
open scoped Classical
noncomputable section
variable {X I Y Z : Type} [Fintype I] [Fintype Y] {c m n j L R : ℕ}

def mass (v : I → ℝ) (p : I → Prop) := ∑ i,if p i then (v i)^2 else 0

theorem output_terms (b : I → Y) (v : I → ℝ) (f : Y × I → Option Z) (z : Z) :
    readout f (terms (fun i => (b i,i)) id v) z = mass v (fun i => f (b i,i)=some z) := by
  rw [readout,sum_comm]; apply sum_congr rfl; intro i _; rw [sum_eq_single (b i,i)]
  · simp [term_index,Complex.normSq_apply,sq]
  · intro k _ q; rw [term_index,ite_eq_right (Ne.symm q)]; simp
  · simp

theorem Shared.observe {v : Stream X I} (h : Shared c v) (e : Y ↪ Wire m)
    (payload : X → I → Y) (output : X → I → Y → Option Z) :
    ∃ Q : Prob X Z (reg Unit) (reg Unit), Runs X Z _ _ (c+m) Q ∧
    ∀ x y z,Q x y vacuum z = mass (v x y) (fun i => output x i (payload y i)=some z) := by
  let b := fun y i => e (payload y i)
  have t := Paths.map h (fun _ => Embedding.refl _) (fun y => keep (b y))
  have r : Paths (c+m) (fun _ y i => (b y i,i)) (fun _ _ => id) v :=
    Paths.returnWord (a:=fun _ _ => id) (b:=fun _ _ => id) (f:=fun _ y => b y) t
  let out := fun x (w : Wire m × I) => Sum.elim (output x w.2) (fun _ => none) (splitEmb e w.1)
  obtain ⟨Q,q,a⟩ := Reach.measure r out
  refine ⟨Q,q,fun x y z => ?_⟩
  rw [a,output_terms]; simp only [out,b,split_in,Sum.elim_inl]

theorem measure_set {v : I → ℝ} {f : I → Option Z} (S : Finset Z) :
    ∑ z ∈ S,mass v (fun i => f i=some z) = mass v (fun i => ∃ z ∈ S,f i=some z) := by
  unfold mass; rw [sum_comm]; apply sum_congr rfl; intro i _
  cases q : f i <;> simp [q]

abbrev Transcript (n j R L : ℕ) := Fin L → Attempt n j R
abbrev Payload (n R L : ℕ) := Fin L → Fin R → Label n

def transmit (y : Instance n) (t : Transcript n j R L) : Payload n R L :=
  fun l r => y (index n ((t l).2 r).2)

def pass (x : Instance n) (t : Transcript n j R L) (p : Payload n R L) (l : Fin L) :=
  ∀ r, (t l).1 ≠ (fun k => leftInput x ((t l).2 r).2 k ^^ p l r k)

def pick (x : Instance n) (t : Transcript n j R L) (p : Payload n R L) : Option (Label n) :=
  if h : ∃ l,pass x t p l then some (t h.choose).1 else none

def missed (x y : Instance n) (i : Attempt n j R) :=
  ∀ r,leftInput x (i.2 r).2 ≠ rightInput y i.1 (i.2 r).2

def wrong (x y : Instance n) (i : Attempt n j R) := i.1 ∉ valid x y ∧ missed x y i

theorem test (x y : Instance n) (t : Transcript n j R L) (l : Fin L) :
    pass x t (transmit y t) l ↔ missed x y (t l) := by
  simp only [pass,transmit,missed,ne_eq,match_iff]; rfl

theorem accepted (x y : Instance n) (t : Transcript n j R L)
    (h : ∀ l,¬wrong x y (t l)) (q : ¬∀ l,(t l).1 ∉ valid x y) :
    ∃ z ∈ valid x y, pick x t (transmit y t)=some z := by
  have good : ∃ l,pass x t (transmit y t) l := by
    push Not at q; obtain ⟨l,v⟩ := q
    refine ⟨l,(test x y t l).mpr ?_⟩
    exact fun r g => (mem_filter.mp v).2 _ ((match_iff ..).mp g)
  rw [pick,dite_eq_left good]; exact ⟨_,by
    by_contra b; exact h good.choose ⟨b,(test ..).mp good.choose_spec⟩,rfl⟩

def reportBits (n R L : ℕ) := (n+1)*R*L

def report (n R L : ℕ) : Payload n R L ↪ Wire (reportBits n R L) := by
  apply Classical.choice; apply Embedding.nonempty_of_card_le
  have h (k : ℕ) : Fintype.card (Wire k) = 2^k := by simp [Wire]
  rw [h]; simp [Payload,Label,h,reportBits,pow_mul]

def qubits (n a j R L : ℕ) := L*proposalCost n a j R+reportBits n R L

theorem protocol (n a j R L : ℕ) :
    ∃ Q : Prob (Instance n) (Label n) (reg Unit) (reg Unit),Runs _ _ _ _ (qubits n a j R L) Q ∧
    ∀ x y,∑ z ∈ valid x y,Q x y vacuum z =
      mass (parallel (weight n a j R) L () x y) (fun t => ∃ z ∈ valid x y,pick x t (transmit y t)=some z) := by
  obtain ⟨Q,q,h⟩ := (batch n a j R L).observe (report n R L) transmit pick
  refine ⟨Q,q,fun x y => ?_⟩; simp only [h]; exact measure_set _

#print axioms accepted
#print axioms protocol
end
end MissingWord.Quantum.Block
