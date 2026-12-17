module
public import Portfolio

@[expose] public section
namespace Adjacent.External
open Finset Filter Layout Protocol Product Adjacent.Uniform Hash Machine Portfolio
open scoped Classical
noncomputable section
variable {s k b N c : ℕ} {Ω : Type} [Fintype Ω]

def code (s p n : ℕ) : Code s := (label s p,label s (n-1))

theorem encode_eq {p n : ℕ} (hp : p+1 ≤ s) (hn : 1 ≤ n) (hl : n ≤ s) :
    command universal (code s p n) = universal s (p+1) n := by
  have hp' : p < s := hp
  have hn' : n-1 < s := by omega
  simp only [command,code,label_exact hp',label_exact hn',Nat.sub_add_cancel hn]

def prefixEquiv (h : k ≤ s) : Word s ≃ Word k × Word (s-k) :=
  (castWord (Nat.add_sub_of_le h).symm).trans (Hash.split _ _)

theorem prefix_eq (h : k ≤ s) (x : Word s) :
    (prefixEquiv h x).1 = front k (tapeOf x) := by
  funext i
  have hi : i.val < s := i.isLt.trans_le h
  rw [front,tapeOf,dite_eq_left hi]
  rfl

def expand (h : k ≤ s) : Word s × Ω ≃ (Word k × Ω) × Word (s-k) :=
  ((prefixEquiv h).prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _ |>.trans
    (((Equiv.refl _).prodCongr (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm))

theorem pad_transfer (h : k ≤ s) (P : Word k × Ω → Prop) (Q : Word s × Ω → Prop) {L : ℕ}
    (le : ∀ z : Word s × Ω, P (front k (tapeOf z.1),z.2) → Q z)
    (bound : s * count Q ≤ L * Fintype.card (Word s × Ω)) :
    s * count P ≤ L * Fintype.card (Word k × Ω) := by
  let e : Word s × Ω ≃ (Word k × Ω) × Word (s-k) := expand h
  have subset : count (fun z => P (e z).1) ≤ count Q := by
    apply count_le
    intro z hz
    apply le
    rw [← prefix_eq h]
    exact hz
  rw [sampled_first] at subset
  rw [Fintype.card_congr e,Fintype.card_prod] at bound
  apply Nat.le_of_mul_le_mul_right _ (show 0 < Fintype.card (Word (s-k)) from Fintype.card_pos)
  rw [Nat.mul_assoc,Nat.mul_assoc]
  exact (Nat.mul_le_mul_left _ subset).trans bound

def decision (p : Code s) (A : Query s → Ω → Witness s) (y : Word s) (t : Random s Ω) :=
  let w := solve universal Compute.accept p 0 A y t
  Compute.satCheck s y (witnessParts s w).2

def YES (y : Word s) := ∃ w, Compute.accept s y w

omit [Fintype Ω] in
theorem one_sided (p : Code s) (A : Query s → Ω → Witness s) (y : Word s) (t : Random s Ω)
    (ok : decision p A y t = true) : YES y := ⟨_,ok⟩

omit [Fintype Ω] in
theorem wrong (p : Code s) (A : Query s → Ω → Witness s) (x y : Word s) (t : Random s Ω)
    (eq : command universal p x = y) (bad : ¬(decision p A y t = true ↔ YES y)) :
    externalError universal Compute.accept p 0 A (x,t) := by
  subst y
  have yes : YES (command universal p x) := by
    by_contra no
    exact bad ⟨one_sided p A _ t,fun h => (no h).elim⟩
  obtain ⟨u,hu⟩ := yes
  constructor
  · refine ⟨(witnessParts s).symm (x,u),?_⟩
    simp only [validExternal,Equiv.apply_symm_apply]
    exact ⟨trivial,fun _ => hu⟩
  intro h
  exact bad ⟨one_sided p A _ t,fun _ => h.2 (by decide)⟩

variable {coins : ℕ → ℕ} (A : Selector coins)

abbrev TrialTape (coins : ℕ → ℕ) (b c N : ℕ) :=
  Random (index b N) (Randomness coins b N c)

def decideAt (b c N p n : ℕ) (y : List Bool) (t : TrialTape coins b c N) :=
  let s := index b N
  decision (code s p n) (finder Compute.policy 0 A b c N) (tag s y) t

def errorAt (b c N p : ℕ) (f : Machine.Map) (n : ℕ)
    (z : Word (f.seed n) × TrialTape coins b c N) :=
  let y := List.ofFn (f.eval n z.1)
  ¬(decideAt A b c N p n y z.2 = true ↔ YES (tag (index b N) y))

set_option synthInstance.maxSize 512
theorem reduction (f : Machine.Map) (n p : ℕ) (hs : 2 ≤ index b N)
    (seed : f.seed n ≤ index b N)
    (eq : ∀ x : Word (index b N), command universal (code (index b N) p n) x =
      tag (index b N) (List.ofFn (f.eval n (front (f.seed n) (tapeOf x)))))
    (hw : (index b N)^5 * count (miss Compute.policy 0 A b c N) ≤
      2 * Fintype.card (Query (index b N) × Randomness coins b N c)) :
    index b N * count (errorAt A b c N p f n) ≤
      9600001 * Fintype.card (Word (f.seed n) × TrialTape coins b c N) := by
  let p' := code (index b N) p n
  let F := finder Compute.policy 0 A b c N
  exact pad_transfer seed (errorAt A b c N p f n) (externalError universal Compute.accept p' 0 F)
    (fun z hz => wrong p' F z.1 _ z.2 (eq z.1) hz)
    (external_search universal Compute.accept p' 0 F hs hw)

/-- One b,c,p,d and start threshold for all lengths and tolerances. The
external algorithm takes the sampled list, never its generating seed. -/
def stage (b d start n precision : ℕ) := base b (start + 2 + n^d + 9600001*precision)

theorem from_E0 (hb : 0 < b)
    (hw : Noticeable .eventual (CertWin Compute.search Compute.inversion b 0 A))
    (f : Machine.Map) :
    ∃ c p d start, ∀ n ≥ 2, ∀ precision : ℕ,
      let N := stage b d start n precision
      f.length n < index b N ∧
      precision * count (errorAt A b c N p f n) ≤
        Fintype.card (Word (f.seed n) × TrialTape coins b c N) := by
  obtain ⟨c,hc⟩ := selector_to_question Compute.policy .eventual hb 0 A hw
  obtain ⟨start,hs⟩ := eventually_atTop.mp hc
  obtain ⟨p,d,hr⟩ := universal_representation f
  refine ⟨c,p,d,start,fun n hn precision => ?_⟩
  let N := stage b d start n precision
  have e : index b N = start + 2 + n^d + 9600001*precision := index_base hb _
  have high : start ≤ N := by
    have h : index b N ≤ N := Nat.findGreatest_le _
    omega
  obtain ⟨hp,hl,hk,hy,repr⟩ := hr n hn (index b N) (by omega)
  have eq := encode_eq hp (by omega : 1 ≤ n) hl
  have h := reduction A (b := b) (N := N) f n p (by omega) hk.le (by rw [eq]; exact repr) (hs N high)
  refine ⟨hy,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 9600001)
  rw [← Nat.mul_assoc]
  exact (Nat.mul_le_mul_right _ (show 9600001*precision ≤ index b N by omega)).trans h

#print axioms from_E0
#print axioms reduction
end
end Adjacent.External
