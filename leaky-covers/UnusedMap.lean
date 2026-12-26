module

public import RowComparisons

@[expose] public section
namespace LeakyCovers.UnusedMap
open Finset IteratedErosion RawHistories HistoryFilter

/-! Corollary 7.1. Keep the used-site mask and the output list in parallel.
A row gets one frozen array of sites, indexed by **field rank**, not by node
number. Its writes to the mask affect only the next row. Costs count mask
probes, pool entries pushed, successful rank lookups / mask writes / list
cells (one each per site emitted), and Horner addition/multiplication pairs.
The ordered site and node lists can be shared across all rows. -/

variable {N M q h L : ℕ} {J : Type*}

structure Pool (N : ℕ) where
  sites : Array (Fin N)
  probes : ℕ

/-- Stop as soon as the quota is filled, including for quota zero. -/
def scan (used : Vector Bool N) : List (Fin N) → ℕ → Pool N → Pool N
  | [], _, a => a
  | _ :: _, 0, a => a
  | i :: is, m+1, a =>
    if used[i.val] then scan used is (m+1) ⟨a.sites, a.probes+1⟩
    else scan used is m ⟨a.sites.push i, a.probes+1⟩

private theorem scan_spec (used : Vector Bool N) (is : List (Fin N)) (m : ℕ) (a : Pool N) :
    let free := is.filter (fun i => !used[i.val])
    let t := scan used is m a
    t.sites.toList = a.sites.toList ++ free.take m ∧
    t.probes + free.length ≤ a.probes + is.length + m := by
  induction is generalizing m a with
  | nil => simp [scan]
  | cons i is ih =>
    cases m with
    | zero =>
      have := List.length_filter_le (fun j : Fin N => !used[j.val]) (i :: is)
      simpa [scan] using this
    | succ m =>
      cases e : used[i.val] with
      | false =>
        obtain ⟨hs, hp⟩ := ih m ⟨a.sites.push i, a.probes+1⟩
        simp only [Array.toList_push, List.append_assoc, List.singleton_append] at hs
        dsimp only at hp
        simp [scan, e, hs]; omega
      | true =>
        obtain ⟨hs, hp⟩ := ih (m+1) ⟨a.sites, a.probes+1⟩
        dsimp only at hp
        simp [scan, e, hs]; omega

def choose (used : Vector Bool N) (M : ℕ) : Pool N :=
  scan used (List.finRange N) M ⟨#[], 0⟩

def Matches (used : Vector Bool N) (E : Finset (Fin N)) : Prop :=
  ∀ i : Fin N, used[i.val] = true ↔ i ∈ E

theorem choose_spec {used : Vector Bool N} {E : Finset (Fin N)} (ok : Matches used E)
    (room : E.card + M ≤ N) :
    let pool := choose used M
    pool.sites.toList = (Eᶜ.sort (· ≤ ·)).take M ∧
    pool.sites.size = M ∧ pool.probes ≤ E.card + M := by
  let free := (List.finRange N).filter (fun i => !used[i.val])
  have sorted : free.SortedLT := ((List.pairwise_lt_finRange N).filter _).sortedLT
  have eq : free = Eᶜ.sort (· ≤ ·) := by
    apply sorted.eq_of_mem_iff (sortedLT_sort _)
    intro i
    simp [free, List.mem_finRange, ← ok i]
  have len : (Eᶜ.sort (· ≤ ·)).length = N - E.card := by
    rw [length_sort, card_compl, Fintype.card_fin]
  obtain ⟨hs, hp⟩ := scan_spec used (List.finRange N) M ⟨#[], 0⟩
  unfold free at eq
  simp only [eq, len, List.length_finRange, Nat.zero_add, List.nil_append] at hs hp
  refine ⟨hs, ?_, by unfold choose; omega⟩
  rw [choose, ← Array.length_toList, hs, List.length_take, len, min_eq_left (by omega)]

variable [Fintype J] (rank : J ≃ Fin (Fintype.card J))
  (fit : Fintype.card J ≤ Fintype.card (Fin N))

/-- The actual array lookup agrees pointwise with the policy used in `run`.
In particular, the fallback to the whole universe in `first` is unreachable. -/
theorem lookup_first {used : Vector Bool N} {E : Finset (Fin N)} (ok : Matches used E)
    (room : E.card + Fintype.card J ≤ N) {Ω : Type*} (p : List Ω) (x : J) :
    (choose used (Fintype.card J)).sites[(rank x).val]? = some (first rank fit p E x) := by
  have enough : Fintype.card J ≤ Eᶜ.card := by rw [card_compl, Fintype.card_fin]; omega
  have idx : (rank x).val < (Eᶜ.sort (· ≤ ·)).length := by
    rw [length_sort]; exact lt_of_lt_of_le (rank x).isLt enough
  rw [← Array.getElem?_toList, (choose_spec ok room).1, List.getElem?_take,
    ite_eq_left (rank x).isLt, List.getElem?_eq_getElem idx]
  unfold first
  simp only [enough, ite_true, Function.Embedding.trans_apply]
  rfl

structure State (N : ℕ) where
  used : Vector Bool N
  erased : List (Fin N)
  probes : ℕ
  pushes : ℕ
  arithmetic : ℕ

def Represents (s : State N) (E : Finset (Fin N)) : Prop :=
  Matches s.used E ∧ s.erased.toFinset = E

def mark (s : State N) (i : Fin N) (cost : ℕ) : State N :=
  { s with
    used := s.used.set i.val true i.isLt
    erased := i :: s.erased
    arithmetic := s.arithmetic + cost }

private theorem mark_spec {s : State N} {E : Finset (Fin N)} (hs : Represents s E)
    (i : Fin N) (cost : ℕ) : Represents (mark s i cost) (insert i E) := by
  refine ⟨fun j => ?_, by simp [mark, hs.2]⟩
  simp only [mark, Vector.getElem_set, mem_insert]
  by_cases e : i = j
  · subst i; simp
  · simp [Fin.val_ne_of_ne e, Ne.symm e, hs.1 j]

variable [Field J] (nodes : Fin q ↪ J)

/-- Read each polynomial output once by Horner evaluation, then write its
site. No search in the list of previously erased sites is needed. -/
def install (pool : Array (Fin N)) (c : FieldMenu.Coeff J h) :
    List (Fin q) → State N → State N
  | [], s => s
  | i :: is, s =>
    let v := RowComparisons.horner (nodes i) h c
    match pool[(rank v.1).val]? with
    | some j => install pool c is (mark s j v.2)
    | none => s

variable [DecidableEq J]

private theorem install_spec (pool : Array (Fin N)) (c : FieldMenu.Coeff J h)
    (f : J ↪ Fin N) (hf : ∀ x, pool[(rank x).val]? = some (f x))
    (is : List (Fin q)) {s : State N} {E : Finset (Fin N)} (hs : Represents s E) :
    let t := install rank nodes pool c is s
    Represents t (E ∪ (is.toFinset.image (FieldMenu.output nodes c)).map f) ∧
    t.erased.length = s.erased.length + is.length ∧
    t.probes = s.probes ∧ t.pushes = s.pushes ∧
    t.arithmetic = s.arithmetic + is.length * h := by
  induction is generalizing s E with
  | nil => simp [install, hs]
  | cons i is ih =>
    let j := f (FieldMenu.output nodes c i)
    have step := ih (mark_spec hs j h)
    simp only [install, RowComparisons.horner_spec, hf, List.toFinset_cons, image_insert,
      map_insert, union_insert, List.length_cons, Nat.succ_mul]
    rw [← insert_union]
    simpa only [j, FieldMenu.output, mark, List.length_cons, Nat.add_assoc,
      Nat.add_comm 1, Nat.add_comm h] using step

def advance (c : FieldMenu.Coeff J h) (s : State N) : State N :=
  let pool := choose s.used (Fintype.card J)
  install rank nodes pool.sites c (List.finRange q)
    { s with probes := s.probes + pool.probes, pushes := s.pushes + pool.sites.size }

/-- One successful row adds exactly `q` distinct sites. The length counter
is also the number of successful lookups and mask writes. -/
theorem advance_spec (p : List (FieldMenu.Coeff J h)) (c : FieldMenu.Coeff J h)
    (inj : Function.Injective (FieldMenu.output nodes c)) {s : State N} {E : Finset (Fin N)}
    (hs : Represents s E) (room : E.card + Fintype.card J ≤ N) :
    let D := E ∪ (univ.image (FieldMenu.output nodes c)).map (first rank fit p E)
    let t := advance rank nodes c s
    Represents t D ∧ D.card = E.card + q ∧ t.erased.length = s.erased.length + q ∧
    t.probes ≤ s.probes + (E.card + Fintype.card J) ∧
    t.pushes = s.pushes + Fintype.card J ∧ t.arithmetic = s.arithmetic + q*h := by
  let pool := choose s.used (Fintype.card J)
  let a := { s with probes := s.probes + pool.probes, pushes := s.pushes + pool.sites.size }
  have ha : Represents a E := hs
  have dis : Disjoint E ((univ.image (FieldMenu.output nodes c)).map (first rank fit p E)) := by
    apply disjoint_left.mpr
    intro i hi hm
    obtain ⟨x, _, rfl⟩ := mem_map.mp hm
    exact first_fresh rank fit p E (by rwa [Fintype.card_fin]) x hi
  obtain ⟨_, size, cost⟩ := choose_spec hs.1 room
  have step := install_spec rank nodes pool.sites c (first rank fit p E)
    (lookup_first rank fit hs.1 room p) (List.finRange q) ha
  simp only [List.toFinset_finRange, List.length_finRange] at step
  refine ⟨step.1, ?_, step.2.1, step.2.2.1.trans_le (Nat.add_le_add_left cost _),
    step.2.2.2.1.trans (congrArg (s.pushes + ·) size), step.2.2.2.2⟩
  rw [card_union_of_disjoint dis, card_map, card_image_of_injective _ inj, card_univ,
    Fintype.card_fin]

/-- State after the given rows, in history order. -/
def replay : (l : ℕ) → Raw J h l → State N → State N
  | 0, _, s => s
  | l+1, w, s => replay l (Fin.tail w) (advance rank nodes (w 0) s)

private theorem replay_spec (w : Raw J h L) (hw : valid nodes w)
    (p : List (FieldMenu.Coeff J h)) {s : State N} {E : Finset (Fin N)}
    (hs : Represents s E) (room : E.card + q*L + Fintype.card J ≤ N) :
    let D := run (fun c => univ.image (FieldMenu.output nodes c)) (first rank fit) L p E w
    let t := replay rank nodes L w s
    Represents t D ∧ D.card = E.card + q*L ∧ t.erased.length = s.erased.length + q*L ∧
    t.probes ≤ s.probes + N*L ∧ t.pushes = s.pushes + Fintype.card J*L ∧
    t.arithmetic = s.arithmetic + q*h*L := by
  induction L generalizing p s E with
  | zero => simp [run, replay, hs]
  | succ l ih =>
    rw [Nat.mul_succ] at room
    obtain ⟨rep, size, writes, probes, pushes, arith⟩ :=
      advance_spec rank fit nodes p (w 0) (hw 0) hs (by omega)
    obtain ⟨rep', size', writes', probes', pushes', arith'⟩ :=
      ih (Fin.tail w) (fun i => hw i.succ) (w 0 :: p) rep (by omega)
    simp only [run, replay, Nat.mul_succ]
    refine ⟨rep', size'.trans ?_, writes'.trans ?_, probes'.trans ?_,
      pushes'.trans ?_, arith'.trans ?_⟩ <;> omega

def initial (N : ℕ) : State N := ⟨Vector.replicate N false, [], 0, 0, 0⟩

def build (N : ℕ) (w : Raw J h L) := replay rank nodes L w (initial N)

/-- Correct cut and work for every emitted occurrence, with no room or
menu-density conditions beyond the actual available sites. -/
theorem build_spec (w : Raw J h L) (hw : w ∈ (generate nodes rank h L).kept)
    (space : q*L + Fintype.card J ≤ N) :
    let t := build rank nodes N w
    let E := rawCut nodes rank fit w
    Represents t E ∧ E.card = q*L ∧ t.erased.Nodup ∧ t.erased.length = q*L ∧
    t.probes ≤ N*L ∧ t.pushes = Fintype.card J*L ∧ t.arithmetic = q*h*L := by
  have start : Represents (initial N) ∅ := by simp [Represents, Matches, initial]
  have spec := replay_spec rank fit nodes w ((mem_kept nodes rank w).mp hw) [] start
    (by simpa using space)
  simp only [card_empty, Nat.zero_add, initial, List.length_nil] at spec
  obtain ⟨rep, size, writes, probes, pushes, arith⟩ := spec
  refine ⟨rep, size, ?_, writes, probes, pushes, arith⟩
  rw [← Multiset.coe_nodup, ← Multiset.toFinset_card_eq_card_iff_nodup, List.toFinset_coe,
    Multiset.coe_card]
  exact (congrArg Finset.card rep.2).trans (size.trans writes.symm)

/-- Stop after any `t` rows of a longer candidate, not after `t` successful
site lookups. -/
def front (w : Raw J h L) {t : ℕ} (ht : t ≤ L) : Raw J h t := fun i => w (Fin.castLE ht i)

omit [DecidableEq J] in
/-- Replaying a prefix gives exactly the intermediate state from which the
original execution continues, including the work counters. -/
theorem replay_split (w : Raw J h L) {t : ℕ} (ht : t ≤ L) (s : State N) :
    replay rank nodes L w s = replay rank nodes (L-t)
      (fun i => w ⟨t + i.val, by omega⟩) (replay rank nodes t (front w ht) s) := by
  suffices ∀ r (hr : t+r = L), replay rank nodes L w s = replay rank nodes r
      (fun i => w ⟨t + i.val, hr ▸ Nat.add_lt_add_left i.isLt t⟩)
      (replay rank nodes t (front w ht) s) from
    this (L-t) (by omega)
  intro r hr
  induction t generalizing L s with
  | zero =>
    have eq : L = r := hr.symm.trans (Nat.zero_add r)
    subst eq
    simp [replay]
  | succ t ih =>
    cases L with
    | zero => omega
    | succ l =>
      simp only [replay, Nat.succ_add]
      exact ih (Fin.tail w) (Nat.le_of_succ_le_succ ht) (advance rank nodes (w 0) s) (by omega)

/-- The *next* pool on any surviving prefix is the canonical one for the
corresponding trimmed history. No survivor assumption on earlier inputs or
independent hypothesis about the prefix cut is used. -/
theorem prefix_spec (w : Raw J h L) (hw : w ∈ (generate nodes rank h L).kept)
    (space : q*L + Fintype.card J ≤ N) {t : ℕ} (ht : t ≤ L) :
    let v := front w ht
    let s := build rank nodes N v
    let E := rawCut nodes rank fit v
    let pool := choose s.used (Fintype.card J)
    ∃ u : Trials nodes h t, (∀ i, (u i).val = v i) ∧ E = trimmed nodes rank fit u ∧
      Represents s E ∧ E.card = q*t ∧ s.erased.Nodup ∧ s.erased.length = q*t ∧
      s.probes ≤ N*t ∧ s.pushes = Fintype.card J*t ∧ s.arithmetic = q*h*t ∧
      pool.sites.size = Fintype.card J ∧ pool.probes ≤ q*t + Fintype.card J ∧
      ∀ (p : List (FieldMenu.Kept nodes h)) (x : J),
        pool.sites[(rank x).val]? = some (first rank fit p E x) := by
  let v := front w ht
  have hv : valid nodes v := fun i => (mem_kept nodes rank w).mp hw (Fin.castLE ht i)
  have room := (Nat.add_le_add_right (Nat.mul_le_mul_left q ht) (Fintype.card J)).trans space
  obtain ⟨rep, size, nodup, writes, probes, pushes, arith⟩ :=
    build_spec rank fit nodes v ((mem_kept nodes rank v).mpr hv) room
  have enough : (rawCut nodes rank fit v).card + Fintype.card J ≤ N := by rwa [size]
  obtain ⟨_, count, cost⟩ := choose_spec rep.1 enough
  rw [size] at cost
  exact ⟨trialsEquiv nodes h t ⟨v, hv⟩, fun _ => rfl, cut_eq_trimmed nodes rank fit ⟨v, hv⟩,
    rep, size, nodup, writes, probes, pushes, arith, count, cost, lookup_first rank fit rep.1 enough⟩

/-- Count also the initial mask and both `finRange` lists even when rebuilt
for each row. A successful update pays one rank lookup, one pool read, one
mask write and one output cell. Field operations and indexed accesses are
unit charges, not a claim about the bit cost of the supplied field or rank. -/
def work (q L : ℕ) (s : State N) : ℕ :=
  N + (N+q)*L + s.probes + s.pushes + 4*s.erased.length + 2*s.arithmetic

/-- List equality preserves order and repetitions. Charge construction once
per survivor and bound even by the unfiltered coefficient-array count. -/
theorem emitted_spec (h : ℕ) (space : q*L + Fintype.card J ≤ N) :
    let ws := (generate nodes rank h L).kept
    let out := ws.map (build rank nodes N)
    let budget := N + (N+q)*L + N*L + Fintype.card J*L + 4*(q*L) + 2*(q*h*L)
    out.map (fun s => s.erased.toFinset) = ws.map (rawCut nodes rank fit) ∧
    (out.map (work q L)).sum ≤ ws.length * budget ∧
    ws.length * budget ≤ Fintype.card J ^ ((h+1)*L) * budget := by
  dsimp only
  rw [List.map_map, List.map_map]
  refine ⟨List.map_congr_left (fun w hw => (build_spec rank fit nodes w hw space).1.2),
    ?_, Nat.mul_le_mul_right _ ?_⟩
  · let budget := N + (N+q)*L + N*L + Fintype.card J*L + 4*(q*L) + 2*(q*h*L)
    have bound (w : Raw J h L) (hw : w ∈ (generate nodes rank h L).kept) :
        (work q L ∘ build rank nodes N) w ≤ budget := by
      obtain ⟨_, _, _, writes, probes, pushes, arith⟩ := build_spec rank fit nodes w hw space
      simp only [Function.comp_apply, work, budget, writes, pushes, arith]
      omega
    simpa only [List.map_const', List.sum_replicate, smul_eq_mul] using List.sum_le_sum bound
  · rw [(generate_spec nodes rank h L).1, ← (candidates_spec rank h L).2.2]
    exact List.length_filter_le ..

#check choose_spec
#print axioms choose_spec
#check lookup_first
#print axioms lookup_first
#check advance_spec
#print axioms advance_spec
#check build_spec
#print axioms build_spec
#check replay_split
#print axioms replay_split
#check prefix_spec
#print axioms prefix_spec
#check emitted_spec
#print axioms emitted_spec

end LeakyCovers.UnusedMap
