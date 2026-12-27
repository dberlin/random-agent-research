module

public import BudgetWidth
public import RationalExecute

@[expose] public section

namespace ThresholdCounting

lemma frequency_fits {b B j : ℕ} (p : Block b) (hb : b ≤ B) (hj : j < width p) :
    Fits (rationalFreq p j) (0 + (1 + B + 0 + 1 + (1 + (B+1)))) := by
  cases p with
  | none => exact Fits.zero
  | some p =>
    have endpt : start p.2.val + j ≤ 2^B := by
      change j < len p.2.val at hj
      refine (Nat.add_le_add_left hj.le _).trans ?_
      rw [endpoint]
      exact Nat.pow_le_pow_right (by decide) ((Nat.le_of_lt_succ p.2.isLt).trans hb)
    have hh : half b ≤ 2^(B+1) := by
      rw [half,pow_succ,mul_comm]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hb)
    have hs : Fits (if p.1 then (1:ℚ) else -1) 0 := by split <;> [exact Fits.one; exact Fits.one.neg]
    rw [rationalFreq,← Nat.cast_add]
    exact hs.mul (((Fits.two.mul (Fits.nat endpt)).add Fits.one).div (Fits.two.mul (Fits.nat hh)))

namespace ProductPanel
variable {I K : Type} {A : I → Type} {J : K → Type} {b : K → ℕ} {d : ℕ}

/-- Enumerate settings of the listed sites, completing all other letters
by their supplied roster heads. No enumeration of the ambient cube. -/
def settings [DecidableEq I] (letters : ∀ i, Roster (A i)) : List I → List (Word A)
  | [] => [fun i => (letters i).head]
  | i :: is => (settings letters is).flatMap fun x =>
      (letters i).items.map fun z => Function.update x i z

variable [DecidableEq I]

lemma settings_cover (letters : ∀ i, Roster (A i)) (is : List I) (x : Word A) :
    ∃ y ∈ settings letters is, ∀ i ∈ is, x i = y i := by
  induction is with
  | nil => exact ⟨_,List.mem_singleton_self _,by simp⟩
  | cons i is ih =>
    obtain ⟨y,hy,e⟩ := ih
    refine ⟨Function.update y i (x i),List.mem_flatMap.mpr ⟨y,hy,
      List.mem_map.mpr ⟨x i,(letters i).all _,rfl⟩⟩,fun j hj => ?_⟩
    by_cases h : j = i
    · subst j; simp
    · rw [Function.update_of_ne h,e j ((List.mem_cons.mp hj).resolve_left h)]

omit [DecidableEq I] in
private lemma total_le {P : Type} (l : List P) (f : P → ℕ) {c : ℕ}
    (h : ∀ x ∈ l, f x ≤ c) : (l.map f).sum ≤ l.length*c := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add (ih fun y hy => h y (List.mem_cons_of_mem _ hy)) (h x (by simp))

lemma settings_length (letters : ∀ i, Roster (A i)) {a : ℕ}
    (ha : ∀ i, (letters i).items.length ≤ a) (is : List I) :
    (settings letters is).length ≤ a^is.length := by
  induction is with
  | nil => simp [settings]
  | cons i is ih =>
    rw [settings,List.length_flatMap,List.length_cons,pow_succ]
    refine le_trans ?_ (Nat.mul_le_mul_right a ih)
    apply total_le
    intro x _
    simpa using ha i

noncomputable def localRows (letters : ∀ i, Roster (A i)) (t : RationalFactor A) :=
  (settings letters t.scope.toList).map t.eval

lemma localRows_cover (letters : ∀ i, Roster (A i)) {t : RationalFactor A}
    (ht : t.Valid d) (x : Word A) : t.eval x ∈ localRows letters t := by
  obtain ⟨y,hy,e⟩ := settings_cover letters t.scope.toList x
  exact List.mem_map.mpr ⟨y,hy,(ht.2.2 x y (fun i hi => e i (by simpa))).symm⟩

lemma local_payload (letters : ∀ i, Roster (A i)) {a c : ℕ} (pos : 0 < a)
    (ha : ∀ i, (letters i).items.length ≤ a) {l : Test A} (hv : Valid l d)
    (hc : ∀ t ∈ l, ∀ x, scalarBits (t.eval x).1 + scalarBits (t.eval x).2 ≤ c) :
    payload (localRows letters) l ≤ l.length*(a^d*c) := by
  apply total_le
  intro t ht
  have length := settings_length letters ha t.scope.toList
  rw [Finset.length_toList] at length
  rw [tableCost,localRows,List.map_map]
  refine le_trans ?_ (Nat.mul_le_mul_right c (length.trans (Nat.pow_le_pow_right pos (hv t ht).1)))
  exact total_le _ _ (fun x _ => hc t ht x)

variable [Fintype K] [DecidableEq K]

def entryWidth (B L p : ℕ) := 4*(PhaseWidth.width p (0 + (1 + B + 0 + 1 + (1 + (B+1))) + L)+1)

def rootWidth (B L a d h m : ℕ) (ε : ℚ) :=
  m*(a^d*entryWidth B L (phasePrecision (localAccuracy ε h m)))

omit [DecidableEq I] in
lemma compile_entry (ko : Order K) (terms : Order (Σ i, J i)) {ε : ℚ}
    (f : ∀ i, J i → LocalScore A d) (u : Tests b ε) {B L : ℕ} (hb : ∀ i, b i ≤ B)
    (hl : ∀ i j x, ((f i j).value x).natAbs ≤ 2^L) (t : RationalFactor A)
    (ht : t ∈ compile ko terms ε f u) (x : Word A) :
    scalarBits (t.eval x).1 + scalarBits (t.eval x).2 ≤ entryWidth B L
      (phasePrecision (localAccuracy ε (Fintype.card (Box b)) terms.items.length)) := by
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp ht
  have hf := frequency_fits _ (hb r.1) (slot_bound u.1 ko.items u.2.val.val r.1)
  have hi : Fits ((f r.1 r.2).value x : ℚ) L :=
    ⟨(f r.1 r.2).value x,1,one_ne_zero,by simp,hl _ _ _,by simpa using (show 1 ≤ 2^L from Nat.one_le_two_pow)⟩
  exact PhaseWidth.turn_bits (hf.mul hi) _

/-- Uniform over every box, including zero blocks, and every sampler index.
The input width here is for the integer local values, not their sum. -/
theorem compile_payload (letters : ∀ i, Roster (A i)) (ko : Order K) (terms : Order (Σ i, J i))
    {ε : ℚ} (f : ∀ i, J i → LocalScore A d) (u : Tests b ε) {a B L : ℕ} (pos : 0 < a)
    (ha : ∀ i, (letters i).items.length ≤ a) (hb : ∀ i, b i ≤ B)
    (hl : ∀ i j x, ((f i j).value x).natAbs ≤ 2^L) :
    payload (localRows letters) (compile ko terms ε f u) ≤
      rootWidth B L a d (Fintype.card (Box b)) terms.items.length ε := by
  unfold rootWidth
  have len : (compile ko terms ε f u).length = terms.items.length := by
    simp only [compile,List.length_map]
  exact (local_payload letters pos ha (compile_valid ko terms ε f u)
    (compile_entry ko terms f u hb hl)).trans_eq (by rw [len])

/-- No table or validity certificate is supplied by the caller. -/
theorem compiled_mean (letters : ∀ i, Roster (A i)) (ko : Order K) (terms : Order (Σ i, J i))
    {ε : ℚ} (f : ∀ i, J i → LocalScore A d) (u : Tests b ε) {a B L : ℕ} (pos : 0 < a)
    (ha : ∀ i, (letters i).items.length ≤ a) (hb : ∀ i, b i ≤ B)
    (hl : ∀ i j x, ((f i j).value x).natAbs ≤ 2^L)
    {m j : ℕ} {l : Test A} (path : Descends (compile ko terms ε f u) j l) (depth : j ≤ d)
    (hm : 0 < m) (words : Fin m → Word A) :
    scalarBits (realMean l words) ≤ 2*(rootWidth B L a d (Fintype.card (Box b))
      terms.items.length ε * 2^j + (Nat.log 2 m + 1) + 1) := by
  have hv := compile_valid ko terms ε f u
  have size := compile_payload letters ko terms f u pos ha hb hl
  have h := path.mean_payload (d := d-j) (localRows letters)
    (fun t ht => localRows_cover letters (hv t ht)) (by rwa [Nat.sub_add_cancel depth]) hm words
  exact h.trans (by gcongr)

/-- A node's tests can originate at different sampled boxes. At every
comparison use the actual compiled factors, not a supplied width bound. -/
theorem compiled_comparison [∀ i, DecidableEq (A i)] {U : Type}
    (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (order : Order I)
    (ko : Order K) (terms : Order (Σ i, J i)) {ε : ℚ} (f : ∀ i, J i → LocalScore A d)
    (us : Roster U) (tests : U → Test A) (src : U → Tests b ε)
    {a B L W depth r : ℕ} (pos : 0 < a)
    (ha : ∀ i, (letters i).items.length ≤ a) (hb : ∀ i, b i ≤ B)
    (hl : ∀ i j x, ((f i j).value x).natAbs ≤ 2^L)
    (path : ∀ u, Descends (compile ko terms ε f (src u)) depth (tests u))
    (depth_eq : d = r+(depth+1)) (S : Finset I) (i : I) (hw : ∀ z, Fits (w i z) W)
    {m : ℕ} (hm : 0 < m) (D : Fin m → Word A) {ρ : ℚ} (hp : 0 < ρ)
    {j : ℕ} (hj : j < m) (p q : Fin m × A i) :
    let roster := (Roster.indices hm).pairs (letters i)
    let x := extend D i
    let estimate := fun l : Test A =>
      let sub := compress w letters order r ρ hp single (fun _ => l)
      (realMean l sub.1, sub.2)
    let matrix := (roster.cache fun v => roster.cache fun z =>
      measure us tests (insert i S) estimate (x v) (x z)).1
    let score := drawScore roster matrix (weight w i)
      (rationalDraws roster matrix (weight w i) j).1 (j+1)
    let n := count order.items.length single.items.length ρ
    let R := rootWidth B L a d (Fintype.card (Box b)) terms.items.length ε
    let g := 2*(R * 2^(depth+1) + (Nat.log 2 n + 1) + 1)
    let s := Selection.scoreWidth m roster.items.length (gramWidth us.items.length g)
      (W + (Nat.log 2 m + 1))
    scalarBits (score p) ≤ 2*(s+1) ∧ (score p).num.natAbs * (score q).den ≤ 2^(s+s) := by
  have hv (u) := compile_valid ko terms ε f (src u)
  exact recursive_comparison (d := r) w letters order us tests
    (fun u => compile ko terms ε f (src u)) (localRows letters) path
    (fun u t ht => localRows_cover letters (hv u t ht))
    (fun u => compile_payload letters ko terms f (src u) pos ha hb hl)
    (fun u => by rw [← depth_eq]; exact hv u) S i hw hm D hp hj p q

end ProductPanel
end ThresholdCounting
