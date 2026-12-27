module

public import CompiledWidth

@[expose] public section

namespace ThresholdCounting.ProductPanel

variable {I K U V : Type} {A : I → Type} [DecidableEq I] {d n r : ℕ}
    {ρ δ : ℚ} {vs : Roster V} {roots : V → Test A} {us : Roster U} {tests : U → Test A}

/-- All cache calls of `compress`, allowing arbitrary pin sets and words.
The index counts the remaining scope, not the number of calls made so far. -/
inductive Invocation (n d : ℕ) (ρ : ℚ) (vs : Roster V) (roots : V → Test A) :
    {U : Type} → ℕ → ℚ → Roster U → (U → Test A) → Prop where
  | root : Invocation n d ρ vs roots d ρ vs roots
  | next {U : Type} {r : ℕ} {δ : ℚ} {us : Roster U} {tests : U → Test A}
      (prev : Invocation n d ρ vs roots (r+1) δ us tests) (u : U) (S : Finset I) (x y : Word A) :
      Invocation n d ρ vs roots r (budget n us.items.length δ) single
        (fun _ => child (tests u) S x y)

lemma Invocation.paths (call : Invocation n d ρ vs roots r δ us tests) :
    ∃ j, d = r+j ∧ BudgetPath n vs.items.length ρ j us.items.length δ ∧
      ∃ src : U → V, ∀ u, Descends (roots (src u)) j (tests u) := by
  induction call with
  | root => exact ⟨0,rfl,.root,id,fun _ => .root⟩
  | next _ u S x y ih =>
    obtain ⟨j,eq,path,src,h⟩ := ih
    exact ⟨j+1,by omega,path.child,fun _ => src u,fun _ => (h u).step S x y⟩

def listLimit (n H d : ℕ) (ρ : ℚ) :=
  2^(2^(d+1)*(phasePrecision ρ + BudgetPath.overhead n H))

theorem Invocation.bounds (call : Invocation n d ρ vs roots r δ us tests) (hp : 0 < ρ) :
    0 < δ ∧ us.items.length ≤ vs.items.length ∧
    scalarBits δ ≤ 2*(2^d*(scalarBits ρ + BudgetPath.overhead n vs.items.length)+1) ∧
    count n us.items.length δ ≤ listLimit n vs.items.length d ρ := by
  obtain ⟨j,eq,path,_⟩ := call.paths
  obtain ⟨_,le,pos,_⟩ := path.bounds (roster_pos vs) hp (Fits.of_bits ρ)
  have jd : j ≤ d := by omega
  refine ⟨pos,le,(path.tolerance_bits (roster_pos vs) hp).trans ?_,
    (path.list_length (roster_pos vs) hp).trans ?_⟩
  · gcongr
  · unfold listLimit; gcongr

variable {J : K → Type} [Fintype K] [DecidableEq K] {b : K → ℕ} {ε : ℚ}

lemma prepared_payload (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i))
    (ko : Order K) (terms : Order (Σ i, J i)) (f : ∀ i, J i → LocalScore A d)
    (u : Tests b ε) {a B L : ℕ} (pos : 0 < a) (ha : ∀ i, (letters i).items.length ≤ a)
    (hb : ∀ i, b i ≤ B) (hl : ∀ i j x, ((f i j).value x).natAbs ≤ 2^L) :
    payload (localRows letters) (prepared w letters (compile ko terms ε f u)) ≤
      rootWidth B L a d (Fintype.card (Box b)) terms.items.length ε := by
  have hv := prepared_valid w letters (compile_valid ko terms ε f u)
  refine (local_payload letters pos ha hv (c := entryWidth B L
    (phasePrecision (localAccuracy ε (Fintype.card (Box b)) terms.items.length))) ?_).trans_eq ?_
  · intro t ht x
    obtain ⟨v,hv',rfl⟩ := List.mem_map.mp ht
    exact compile_entry ko terms f u hb hl v hv' (repair w letters x)
  · simp only [prepared,compile,List.length_map,rootWidth]

def selectorLimit (d H M a R W : ℕ) :=
  let g := 2*(R*2^d + (Nat.log 2 M + 1) + 1)
  Selection.scoreWidth M (M*a) (gramWidth H g) (W + (Nat.log 2 M + 1))

private lemma score_le {j m t h k H M a R W : ℕ} (hj : j ≤ d) (hm : m ≤ M)
    (ht : t ≤ M*a) (hh : h ≤ H) (hk : k ≤ M) :
    Selection.scoreWidth m t (gramWidth h (2*(R*2^j + (Nat.log 2 k + 1) + 1)))
      (W + (Nat.log 2 m + 1)) ≤ selectorLimit d H M a R W := by
  have lm := Nat.log_mono_right (b := 2) hm
  have lk := Nat.log_mono_right (b := 2) hk
  have lh := Nat.log_mono_right (b := 2) hh
  unfold selectorLimit Selection.scoreWidth Selection.termWidth gramWidth
  dsimp only
  gcongr

/-- Every comparison in the supported execution, including all recursive
singletons. The limit depends only on root data; neither test ancestry nor
child tolerances are supplied separately. -/
theorem execute_comparisons [∀ i, DecidableEq (A i)] [∀ i, Fintype (A i)]
    (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (io : Order I)
    (ko : Order K) (terms : Order (Σ i, J i)) (he : 0 < ε) (f : ∀ i, J i → LocalScore A d)
    {a B L W : ℕ} (pos : 0 < a) (ha : ∀ i, (letters i).items.length ≤ a)
    (hb : ∀ i, b i ≤ B) (hl : ∀ i j x, ((f i j).value x).natAbs ≤ 2^L)
    (hw : ∀ i z, Fits (w i z) W)
    (call : Invocation io.items.length d (precision b ε) (panelRoster ko b he)
      (fun u => prepared w letters (compile ko terms ε f u)) (r+1) δ us tests)
    (S : Finset I) (i : I)
    (D : Fin (count io.items.length us.items.length δ) → Word A)
    {j : ℕ} (hj : j < count io.items.length us.items.length δ)
    (p q : Fin (count io.items.length us.items.length δ) × A i) :
    let hp := (call.bounds (precision_pos b he)).1
    let hm := count_pos (n := io.items.length) (roster_pos us) hp
    let roster := (Roster.indices hm).pairs (letters i)
    let x := extend D i
    let estimate := fun l : Test A =>
      let sub := compress w letters io r (budget io.items.length us.items.length δ)
        (budget_pos (roster_pos us) hp) single (fun _ => l)
      (realMean l sub.1, sub.2)
    let matrix := (roster.cache fun v => roster.cache fun z =>
      measure us tests (insert i S) estimate (x v) (x z)).1
    let score := drawScore roster matrix (weight w i)
      (rationalDraws roster matrix (weight w i) j).1 (j+1)
    let H := (panelRoster ko b he).items.length
    let M := listLimit io.items.length H d (precision b ε)
    let R := rootWidth B L a d (Fintype.card (Box b)) terms.items.length ε
    let s := selectorLimit d H M a R W
    scalarBits (score p) ≤ 2*(s+1) ∧ (score p).num.natAbs * (score q).den ≤ 2^(s+s) := by
  intro hp hm roster x estimate matrix score H M R s
  obtain ⟨k,eq,path,src,origin⟩ := call.paths
  have hv (u) := prepared_valid w letters (compile_valid ko terms ε f (src u))
  have cmp := recursive_comparison (d := r) w letters io us tests
    (fun u => prepared w letters (compile ko terms ε f (src u))) (localRows letters) origin
    (fun u t ht => localRows_cover letters (hv u t ht))
    (fun u => prepared_payload w letters ko terms f (src u) pos ha hb hl)
    (fun u => by rw [show r+(k+1) = d by omega]; exact hv u) S i (hw i) hm D
    (budget_pos (n := io.items.length) (roster_pos us) hp) hj p q
  have pr := precision_pos b he
  obtain ⟨_,hh,_,len⟩ := call.bounds pr
  have small := path.child.list_length (roster_pos (panelRoster ko b he)) pr
  have next : count io.items.length single.items.length (budget io.items.length us.items.length δ) ≤ M := by
    refine small.trans ?_
    unfold M listLimit
    have cap : k+1 ≤ d := by omega
    gcongr
  have size : roster.items.length ≤ M*a := by
    rw [Roster.length,Fintype.card_prod,Fintype.card_fin,← (letters i).length]
    exact Nat.mul_le_mul len (ha i)
  have bound := score_le (R := R) (W := W) (d := d) (j := k+1) (by omega) len size hh next
  exact ⟨cmp.1.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right bound _)),
    cmp.2.trans (Nat.pow_le_pow_right (by decide) (Nat.add_le_add bound bound))⟩

end ThresholdCounting.ProductPanel
