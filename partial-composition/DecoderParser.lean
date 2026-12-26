module
public import DecoderPacking

@[expose] public section
namespace PartialComposition.Secret.Linear.Sweep.BitTime.Addresses.StageSynthesis.IndexConversion
namespace Parser

/- The stage cursor supplies links, not lengths or powers. Push one row count
   per link, then pop in newest-first order. Input and output are sequential
   ports. Field tags are finite control; the output is a typed serialization,
   not an array of pointers built by an uncharged operation. -/
inductive Field where
  | seed | u | w | rank | slot | low

inductive PC where
  | init (links : List ℕ)
  | scan (links : List ℕ) (p : ℕ) (stack : List ℕ)
  | push (links : List ℕ) (p : ℕ) (stack : List ℕ)
  | mul (links : List ℕ) (p : ℕ) (stack : List ℕ)
  | advance (links : List ℕ) (p : ℕ) (stack : List ℕ)
  | layers (stack : List ℕ)
  | pop (stack : List ℕ)
  | u (r : ℕ) (stack : List ℕ)
  | w (r : ℕ) (stack : List ℕ)
  | rows (r : ℕ) (stack : List ℕ)
  | decRow (r : ℕ) (stack : List ℕ)
  | rank (r : ℕ) (stack : List ℕ)
  | slot (r : ℕ) (stack : List ℕ)
  | reset (r : ℕ) (stack : List ℕ)
  | lows (j r : ℕ) (stack : List ℕ)
  | decLow (j r : ℕ) (stack : List ℕ)
  | low (j r : ℕ) (stack : List ℕ)
  | seed | done

inductive Command where
  | go (s : PC)
  | get (f : Field) (s : PC)
  | stop

def control (k : ℕ) : PC → Command
  | .init ls => .go (.scan ls 1 [])
  | .scan [] _ a => .go (.layers a)
  | .scan (x::ls) p a => .go (.push (x::ls) p a)
  | .push ls p a => .go (.mul ls p (p::a))
  | .mul ls p a => .go (.advance ls (p*k) a)
  | .advance ls p a => .go (.scan ls.tail p a)
  | .layers [] => .go .seed
  | .layers (r::a) => .go (.pop (r::a))
  | .pop a => .go (.u (a.headD 0) a.tail)
  | .u r a => .get .u (.w r a)
  | .w r a => .get .w (.rows r a)
  | .rows 0 a => .go (.layers a)
  | .rows (r+1) a => .go (.decRow (r+1) a)
  | .decRow r a => .go (.rank (r-1) a)
  | .rank r a => .get .rank (.slot r a)
  | .slot r a => .get .slot (.reset r a)
  | .reset r a => .go (.lows k r a)
  | .lows 0 r a => .go (.rows r a)
  | .lows (j+1) r a => .go (.decLow (j+1) r a)
  | .decLow j r a => .go (.low (j-1) r a)
  | .low j r a => .get .low (.lows j r a)
  | .seed => .get .seed .done
  | .done => .stop

inductive State where
  | atPC (s : PC) (xs : List ℕ)
  | load (f : Field) (s : PC) (xs : List ℕ)
  | emit (f : Field) (s : PC) (x : ℕ) (xs : List ℕ)
  | move (s : PC) (xs : List ℕ)

abbrev Event := Field × ℕ
inductive Action where
  | halt (rest : Option (List ℕ))
  | more (s : State)
  | write (e : Event) (s : State)

/-- Each get costs an EOF test, fixed-width load, field write and head move.
    The external tape may have arbitrary high bits; only the load sees it. -/
def step (w k : ℕ) : State → Action
  | .atPC s xs => match control k s with
    | .stop => .halt (some xs)
    | .go s' => .more (.atPC s' xs)
    | .get f s' => match xs with
      | [] => .halt none
      | y::ys => .more (.load f s' (y::ys))
  | .load f s xs => .more (.emit f s (xs.headD 0 % 2^w) xs)
  | .emit f s x xs => .write (f,x) (.move s xs)
  | .move s xs => .more (.atPC s xs.tail)

abbrev Output := Option (List Event × List ℕ)
def prepend (e : Event) (o : Output) : Output := o.map fun p => (e::p.1,p.2)

inductive Trace (w k : ℕ) : State → ℕ → Output → Prop where
  | halt {s rest} (h : step w k s = .halt rest) : Trace w k s 1 (rest.map ([], ·))
  | more {s s' t o} (h : step w k s = .more s') (next : Trace w k s' t o) : Trace w k s (t+1) o
  | write {s s' t e o} (h : step w k s = .write e s') (next : Trace w k s' t o) :
      Trace w k s (t+1) (prepend e o)

theorem Trace.unique {w k s t u a b} (h : Trace w k s t a) (g : Trace w k s u b) :
    t = u ∧ a = b := by
  induction h generalizing u b with
  | halt he => cases g with
    | halt he' => rw [he] at he'; cases he'; exact ⟨rfl,rfl⟩
    | more he' _ | write he' _ => rw [he] at he'; contradiction
  | more he _ ih => cases g with
    | more he' next => rw [he] at he'; cases he'; obtain ⟨rfl,rfl⟩ := ih next; exact ⟨rfl,rfl⟩
    | halt he' | write he' _ => rw [he] at he'; contradiction
  | write he _ ih => cases g with
    | write he' next => rw [he] at he'; cases he'; obtain ⟨rfl,rfl⟩ := ih next; exact ⟨rfl,rfl⟩
    | halt he' | more he' _ => rw [he] at he'; contradiction

/- Proof-only schedule. Neither its list nor the number of available words
   is passed to the machine. A silent tick is none; a get is some field. -/
abbrev Schedule := List (Option Field)
def ticks : Schedule → ℕ → ℕ
  | [], _ => 1
  | none::q, n => ticks q n + 1
  | some _::_, 0 => 1
  | some _::q, n+1 => ticks q n + 4

def full : Schedule → ℕ
  | [] => 1
  | none::q => full q + 1
  | some _::q => full q + 4

def fields (q : Schedule) := q.filterMap id

inductive Route (k : ℕ) : PC → Schedule → Prop where
  | stop {s} (h : control k s = .stop) : Route k s []
  | go {s s' q} (h : control k s = .go s') (tail : Route k s' q) : Route k s (none::q)
  | get {s s' f q} (h : control k s = .get f s') (tail : Route k s' q) : Route k s (some f::q)

variable {w k N : ℕ} {l : List ℕ} {s : PC} {q : Schedule}

private theorem Trace.get {f s' x xs t o} (he : control k s = .get f s')
    (run : Trace w k (.atPC s' xs) t o) :
    Trace w k (.atPC s (x::xs)) (t+4) (prepend (f,x % 2^w) o) :=
  .more (s' := .load f s' (x::xs)) (by simp [step,he])
    (.more rfl (.write rfl (.more rfl run)))

theorem Route.short (h : Route k s q) (w : ℕ) (xs : List ℕ) (lt : xs.length < (fields q).length) :
    ticks q xs.length < full q ∧ Trace w k (.atPC s xs) (ticks q xs.length) none := by
  induction h generalizing xs with
  | stop => simp [fields] at lt
  | go he _ ih =>
    obtain ⟨le,run⟩ := ih xs lt
    exact ⟨Nat.succ_lt_succ le,.more (by simp [step,he]) run⟩
  | get he _ ih =>
    cases xs with
    | nil => exact ⟨by simp [ticks,full],.halt (rest := none) (by simp [step,he])⟩
    | cons x xs =>
      obtain ⟨le,run⟩ := ih xs (Nat.lt_of_succ_lt_succ lt)
      exact ⟨Nat.add_lt_add_right le 4,Trace.get (x := x) he run⟩

theorem Route.complete (h : Route k s q) (es : List Event) (rest : List ℕ)
    (tags : es.map Prod.fst = fields q) (fit : ∀ e ∈ es, e.2 < 2^w) :
    ticks q (es.length + rest.length) = full q ∧
      Trace w k (.atPC s (es.map Prod.snd ++ rest)) (full q) (some (es,rest)) := by
  induction h generalizing es with
  | stop he =>
    simp [fields] at tags
    subst es
    exact ⟨rfl,.halt (rest := some rest) (by simp [step,he])⟩
  | go he _ ih =>
    obtain ⟨eq,run⟩ := ih es tags fit
    exact ⟨congrArg Nat.succ eq,.more (by simp [step,he]) run⟩
  | @get s s' f q he _ ih =>
    cases es with
    | nil => simp [fields] at tags
    | cons e es =>
      obtain ⟨g,x⟩ := e
      change g :: es.map Prod.fst = f :: fields q at tags
      obtain ⟨rfl,ht⟩ := List.cons.inj tags
      obtain ⟨eq,run⟩ := ih es ht (fun e h => fit e (by simp [h]))
      have hx : x % 2^w = x := Nat.mod_eq_of_lt (fit (g,x) (by simp))
      refine ⟨by rw [List.length_cons,Nat.succ_add,ticks,eq,full],?_⟩
      have hr := Trace.get (x := x) he run
      rw [hx] at hr
      exact hr

def powers (k : ℕ) : ℕ → List ℕ
  | 0 => []
  | i+1 => k^i :: powers k i

def lows : ℕ → Schedule → Schedule
  | 0, q => none::q
  | i+1, q => none::none::some .low::lows i q

def rows (k : ℕ) : ℕ → Schedule → Schedule
  | 0, q => none::q
  | r+1, q => none::none::some .rank::some .slot::none::lows k (rows k r q)

def layers (k : ℕ) : ℕ → Schedule
  | 0 => [none,some .seed]
  | i+1 => none::none::some .u::some .w::rows k (k^i) (layers k i)

def scan : ℕ → Schedule → Schedule
  | 0, q => none::q
  | i+1, q => none::none::none::none::scan i q

def schedule (k d : ℕ) := none::scan d (layers k d)

private theorem lows_route {r a} (h : Route k (.rows r a) q) (j : ℕ) :
    Route k (.lows j r a) (lows j q) := by
  induction j with
  | zero => exact .go rfl h
  | succ j ih => exact .go rfl (.go rfl (.get rfl ih))

private theorem rows_route {a} (h : Route k (.layers a) q) (r : ℕ) :
    Route k (.rows r a) (rows k r q) := by
  induction r with
  | zero => exact .go rfl h
  | succ r ih => exact .go rfl (.go rfl (.get rfl (.get rfl (.go rfl (lows_route ih k)))))

private theorem layers_route (k d : ℕ) : Route k (.layers (powers k d)) (layers k d) := by
  induction d with
  | zero => exact .go rfl (.get rfl (.stop rfl))
  | succ d ih => exact .go rfl (.go rfl (.get rfl (.get rfl (rows_route ih (k^d)))))

theorem route (k : ℕ) (ls : List ℕ) : Route k (.init ls) (schedule k ls.length) := by
  have loop (a : List ℕ) (i : ℕ) : Route k (.scan a (k^i) (powers k i))
      (scan a.length (layers k (i+a.length))) := by
    induction a generalizing i with
    | nil => exact .go rfl (layers_route k i)
    | cons x a ih =>
      have h := ih (i+1)
      rw [pow_succ,powers,show i+1+a.length = i+(x::a).length by simp; omega] at h
      exact .go rfl (.go rfl (.go rfl (.go rfl h)))
  have h := loop ls 0
  rw [pow_zero,Nat.zero_add,powers] at h
  exact .go rfl h

def rowEvents (p : Parent N) : List Event :=
  (.rank,p.rank)::(.slot,p.slot)::p.low.toList.map (.low,·)

def events : {l : List ℕ} → Bank N l → List Event
  | [], .seed x => [(.seed,x)]
  | _::_, .layer u v ps old => (.u,u)::(.w,v)::(ps.toList.flatMap rowEvents ++ events old)

private theorem lows_fields (xs : List ℕ) (q : Schedule) :
    fields (lows xs.length q) = (xs.map (Field.low,·)).map Prod.fst ++ fields q := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons Field.low) ih

private theorem rows_fields (ps : List (Parent N)) (q : Schedule) :
    fields (rows (groups N) ps.length q) =
      (ps.flatMap rowEvents).map Prod.fst ++ fields q := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have h := lows_fields p.low.toList (rows (groups N) ps.length q)
    rw [Vector.length_toList,ih] at h
    simp only [List.flatMap_cons,rowEvents,List.cons_append,List.map_cons,List.map_append,
      List.append_assoc]
    exact congrArg (List.cons Field.rank) (congrArg (List.cons Field.slot) h)

private theorem scan_fields (d : ℕ) (q : Schedule) : fields (scan d q) = fields q := by
  induction d with
  | zero => rfl
  | succ _ ih => exact ih

theorem events_tags (bank : Bank N l) :
    (events bank).map Prod.fst = fields (schedule (groups N) l.length) := by
  have tags : (events bank).map Prod.fst = fields (layers (groups N) l.length) := by
    induction bank with
    | seed => rfl
    | @layer t l u v ps old ih =>
      have h := rows_fields ps.toList (layers (groups N) l.length)
      rw [Vector.length_toList,← ih] at h
      simp only [events,List.map_cons,List.map_append]
      exact congrArg (List.cons Field.u) (congrArg (List.cons Field.w) h.symm)
  exact tags.trans (scan_fields _ _).symm

theorem events_words (bank : Bank N l) : (events bank).map Prod.snd = flatWords bank := by
  have er (ps : List (Parent N)) :
      (ps.flatMap rowEvents).map Prod.snd = ps.flatMap record := by
    induction ps with
    | nil => rfl
    | cons p ps ih => simp [rowEvents,record,ih,Function.comp_def]
  induction bank with
  | seed => rfl
  | layer u v ps old ih => simp only [events,List.map_cons,List.map_append,er,ih,flatWords]

/-- The event stream denotes a unique bank, without running a second parser. -/
theorem events_injective {a b : Bank N l} (h : events a = events b) : a = b := by
  have he := readBank_spec a [] 0
  rw [← events_words,h,events_words,readBank_spec] at he
  exact (Prod.mk.inj (Option.some.inj he)).1.symm

def cost (k d : ℕ) := full (schedule k d)

theorem success (bank : Bank N l) (rest : List ℕ) (fit : ∀ x ∈ flatWords bank, x < 2^w) :
    ticks (schedule (groups N) l.length) (flatWords bank ++ rest).length =
      cost (groups N) l.length ∧
    Trace w (groups N) (.atPC (.init l) (flatWords bank ++ rest)) (cost (groups N) l.length)
      (some (events bank,rest)) := by
  have safe (e : Event) (he : e ∈ events bank) : e.2 < 2^w := by
    apply fit
    rw [← events_words]
    exact List.mem_map_of_mem he
  obtain ⟨eq,run⟩ := (route (groups N) l).complete _ rest (events_tags bank) safe
  rw [events_words] at run
  refine ⟨?_,run⟩
  rw [List.length_append,← events_words,List.length_map]
  exact eq

private theorem fields_count (N : ℕ) (l : List ℕ) :
    (fields (schedule (groups N) l.length)).length = flatCount N l := by
  let b := (compile N l).bank
  rw [← events_tags b,List.length_map,← (flatCount_spec b).1,← events_words,List.length_map]

theorem short (w N : ℕ) (l xs : List ℕ) (lt : xs.length < flatCount N l) :
    ticks (schedule (groups N) l.length) xs.length < cost (groups N) l.length ∧
    Trace w (groups N) (.atPC (.init l) xs) (ticks (schedule (groups N) l.length) xs.length) none :=
  (route (groups N) l).short w xs (by rw [fields_count]; exact lt)

/- Surjectivity of the fixed-shape serialization, used only in proofs. -/
private theorem splitVector {α : Type} (emit : α → List ℕ) (d : ℕ)
    (one : ∀ xs : List ℕ, d ≤ xs.length → ∃ a ys, xs = emit a ++ ys ∧ ys.length+d = xs.length)
    (n : ℕ) (xs : List ℕ) (le : n*d ≤ xs.length) :
    ∃ (v : Vector α n) (ys : List ℕ), xs = v.toList.flatMap emit ++ ys ∧ ys.length+n*d = xs.length := by
  induction n generalizing xs with
  | zero => exact ⟨⟨#[],rfl⟩,xs,rfl,by simp⟩
  | succ n ih =>
    rw [Nat.succ_mul] at le
    obtain ⟨a,ys,hx,hy⟩ := one xs (by omega)
    obtain ⟨v,z,hv,hz⟩ := ih ys (by omega)
    refine ⟨⟨(a::v.toList).toArray,by simp⟩,z,?_,by rw [Nat.succ_mul]; omega⟩
    simp only [Vector.toList_mk,List.flatMap_cons,List.append_assoc,← hv,hx]

private theorem splitRow (N : ℕ) (xs : List ℕ) (le : groups N + 2 ≤ xs.length) :
    ∃ (p : Parent N) (ys : List ℕ), xs = record p ++ ys ∧ ys.length+(groups N+2) = xs.length := by
  match xs with
  | [] | [_] => simp at le
  | a::b::xs =>
    have one (zs : List ℕ) (h : 1 ≤ zs.length) :
        ∃ x ys, zs = [x] ++ ys ∧ ys.length+1 = zs.length := by
      cases zs with
      | nil => contradiction
      | cons x ys => exact ⟨x,ys,rfl,rfl⟩
    simp only [List.length_cons] at le
    obtain ⟨v,ys,hx,hy⟩ := splitVector (fun x => [x]) 1 one (groups N) xs (by omega)
    simp only [List.flatMap_singleton'] at hx
    exact ⟨⟨v,a,b⟩,ys,by simp only [record,List.cons_append,hx],by simp only [List.length_cons]; omega⟩

private theorem splitBank (N : ℕ) (l xs : List ℕ) (le : flatCount N l ≤ xs.length) :
    ∃ (b : Bank N l) (ys : List ℕ), xs = flatWords b ++ ys := by
  induction l generalizing xs with
  | nil =>
    cases xs with
    | nil => simp [flatCount] at le
    | cons x xs => exact ⟨.seed x,xs,rfl⟩
  | cons t l ih =>
    rw [flatCount] at le
    match xs with
    | [] | [_] => simp only [List.length_cons,List.length_nil] at le; omega
    | a::b::xs =>
      simp only [List.length_cons] at le
      obtain ⟨ps,ys,hx,hy⟩ := splitVector record _ (splitRow N) (groups N ^ l.length) xs (by omega)
      obtain ⟨old,z,hz⟩ := ih ys (by omega)
      exact ⟨.layer a b ps old,z,by simp only [flatWords,List.cons_append,List.append_assoc,hx,hz]⟩

/-- Agreement with the actual array/vector parser on every staged word tape,
    with exact failure time down to the EOF test. `reads` is observational. -/
theorem parse (N : ℕ) (l xs : List ℕ) (m : ℕ) (fit : ∀ x ∈ xs, x < 2^w) :
    let t := ticks (schedule (groups N) l.length) xs.length
    let out := (readBank N l ⟨xs,m⟩).map fun p => (events p.1,p.2.pending)
    Trace w (groups N) (.atPC (.init l) xs) t out ∧
      t ≤ cost (groups N) l.length ∧ (t = cost (groups N) l.length ↔ out ≠ none) := by
  dsimp only
  by_cases h : xs.length < flatCount N l
  · obtain ⟨lt,run⟩ := short w N l xs h
    rw [readBank_short _ h]
    exact ⟨run,lt.le,by simp [lt.ne]⟩
  · obtain ⟨b,ys,rfl⟩ := splitBank N l xs (by omega)
    obtain ⟨eq,run⟩ := success b ys (w := w) (fun x hx => fit x (List.mem_append_left _ hx))
    rw [readBank_spec,eq]
    exact ⟨run,le_rfl,by simp⟩

private theorem lows_full (i : ℕ) (q : Schedule) :
    full (lows i q) = full q + 1 + 6*i := by
  induction i with
  | zero => simp [lows,full]
  | succ i ih => simp only [lows,full,ih]; omega

private theorem rows_full (k r : ℕ) (q : Schedule) :
    full (rows k r q) = full q + 1 + 6*(r*(k+2)) := by
  induction r with
  | zero => simp [rows,full]
  | succ r ih => simp only [rows,full,lows_full,ih,Nat.succ_mul]; omega

/-- Eight transitions for seed only. Each additional layer contributes
    fifteen fixed transitions plus six per word in its parent records. -/
theorem cost_eq (N : ℕ) (l : List ℕ) :
    cost (groups N) l.length = 6*flatCount N l + 3*l.length + 2 := by
  have scan_eq (d : ℕ) (q : Schedule) : full (scan d q) = full q + 1 + 4*d := by
    induction d with
    | zero => simp [scan,full]
    | succ d ih => simp only [scan,full,ih]; omega
  have fee : full (layers (groups N) l.length) + l.length = 6*flatCount N l := by
    induction l with
    | nil => rfl
    | cons x l ih =>
      simp only [List.length_cons,layers,full,rows_full,flatCount]
      omega
  simp only [cost,schedule,full,scan_eq]
  omega

theorem cost_le (N : ℕ) (l : List ℕ) : cost (groups N) l.length ≤ 8*flatCount N l := by
  have h : 2*l.length+1 ≤ flatCount N l := by
    induction l with
    | nil => exact le_rfl
    | cons x l ih => rw [flatCount,List.length_cons]; omega
  rw [cost_eq]
  omega

/-- The stack has one count per link, and even the last (discarded)
    multiplication is bounded by the staged payload reservation. -/
theorem power_bound (N : ℕ) (l : List ℕ) (i : ℕ) (hi : i ≤ l.length) :
    groups N ^ i ≤ flatCount N l ∧ (powers (groups N) i).length = i ∧
      ∀ p ∈ powers (groups N) i, p ≤ groups N ^ i := by
  have pos : 0 < groups N := Nat.two_pow_pos _
  obtain ⟨eq,_,_,_,le⟩ := Layout.scan_spec N l
  rw [eq] at le
  refine ⟨(Nat.pow_le_pow_right pos hi).trans le,?_⟩
  clear hi
  induction i with
  | zero => simp [powers]
  | succ i ih =>
    have h : groups N ^ i ≤ groups N ^ (i+1) := Nat.pow_le_pow_right pos (by omega)
    rw [powers,List.length_cons,ih.1]
    refine ⟨rfl,fun p hp => ?_⟩
    rcases List.mem_cons.mp hp with rfl | hp
    · exact h
    · exact (ih.2 p hp).trans h

def budgetSteps (N : ℕ) :=
  let r := (synthesize N).value
  Packing.cost r.header.wordBits (wordSlots N) + Layout.budgetSteps N +
    cost r.header.k r.stages.length

theorem bit_bound (large : 16 ≤ depth N) :
    (synthesize N).value.header.wordBits * budgetSteps N ≤
      2^42*N^8*(Nat.log 2 N+1)^2 := by
  let w := (synthesize N).value.header.wordBits
  let r := (synthesize N).value
  have hk : r.header.k = groups N := by unfold r; rw [synthesize_eq large]
  have hl : r.stages = plan N := by unfold r; rw [synthesize_eq large]
  have space := (Layout.setup_spec large).2.2.2.2
  rw [(Layout.setup_spec large).1] at space
  have fit : flatCount N (plan N) ≤ wordSlots N := (Nat.le_add_left _ _).trans space
  have hw : 1 ≤ w := by
    have cap : wordSlots N < 2^w := by unfold w; rw [synthesize_eq large]; exact (storage_spec large).2.1
    have pos : 1 ≤ flatCount N (plan N) := by cases plan N <;> rw [flatCount]; omega
    by_contra! he
    rw [show w = 0 by omega,pow_zero] at cap
    omega
  have fee : cost r.header.k r.stages.length ≤ Packing.cost w (wordSlots N) := by
    rw [hk,hl,Packing.cost]
    refine (cost_le _ _).trans ?_
    rw [Nat.mul_comm 8]
    exact (Nat.mul_le_mul fit (show 8 ≤ 5*w+5 by omega)).trans (Nat.le_add_right _ _)
  have prior := Packing.bit_bound large
  have extra : w * cost r.header.k r.stages.length ≤ 2^41*N^8*(Nat.log 2 N+1)^2 :=
    (Nat.mul_le_mul_left w (fee.trans (Nat.le_add_right _ _))).trans prior
  change w * (Packing.cost w (wordSlots N) + Layout.budgetSteps N +
    cost r.header.k r.stages.length) ≤ _
  rw [Nat.mul_add]
  exact (Nat.add_le_add prior extra).trans_eq (by ring)

/-- The output of the packing, positioning and staging machines is the
    actual parser input. The decoded bank is identified with `readBank`,
    including cursor, and hence with the bank consumed by the caller. -/
theorem written (large : 16 ≤ depth N) (T : OrderedFiber.Table N) (b : ℕ → Bool)
    (a : Array ℕ) (allocated : a.size = wordSlots N) (tail : List Bool) :
    let p := (synthesize N).value
    let w := p.header.wordBits
    let bank := (compile N (plan N)).bank
    let r := writeBank bank a (bankBase N)
    ∃ bits words,
      Packing.Trace w (.read r.data.toList) (Packing.cost w (wordSlots N)) bits ∧
      Layout.Run N (bits ++ tail) (Layout.budgetSteps N)
        (some (words,flatBits w (a.toList.drop r.next) ++ tail)) ∧
      Trace w p.header.k (.atPC (.init p.stages) words) (cost p.header.k p.stages.length)
        (some (events bank,[])) ∧
      readBank N (plan N) ⟨words,0⟩ = some (bank,⟨[],r.writes⟩) ∧
      w * budgetSteps N ≤ 2^42*N^8*(Nat.log 2 N+1)^2 := by
  intro p w bank r
  obtain ⟨bits,pack,run,_⟩ := Packing.written large T b a allocated tail
  refine ⟨bits,flatWords bank,pack,run,?_,?_,bit_bound large⟩
  · have fit : ∀ x ∈ flatWords bank, x < 2^w := by
      unfold w p; rw [synthesize_eq large]
      simpa using (compiled_flat_bank large T b).2.2.1
    have hk : p.header.k = groups N := by unfold p; rw [synthesize_eq large]
    have hl : p.stages = plan N := by unfold p; rw [synthesize_eq large]
    rw [hk,hl]
    simpa only [List.append_nil] using (success bank [] fit).2
  · have count := (compiled_writeBank large T b a allocated).2.1
    rw [show wordSlots N - bankWords bank = bankBase N by
      rw [← bankBase_eq large]; exact Nat.add_sub_cancel _ _] at count
    rw [show r.writes = flatCount N (plan N) from count]
    simpa using readBank_spec bank [] 0

private theorem cell_fit {xs ys : List Bool} {x : ℕ} (h : pullCell w xs = some (x,ys)) :
    x < 2^w := by
  induction w generalizing xs x with
  | zero => simp [pullCell] at h; simp [← h.1]
  | succ w ih =>
    cases xs with
    | nil => contradiction
    | cons b xs =>
      cases e : pullCell w xs with
      | none => simp [pullCell,e] at h
      | some p =>
        obtain ⟨y,z⟩ := p
        simp [pullCell,e] at h
        rw [h.2] at e
        have := ih e
        rw [← h.1,pow_succ]
        cases b <;> simp <;> omega

private theorem cells_fit {xs ys : List Bool} {words : List ℕ} {n : ℕ}
    (h : pullCells w n xs = some (words,ys)) :
    words.length = n ∧ ∀ x ∈ words, x < 2^w := by
  induction n generalizing xs words with
  | zero => simp [pullCells] at h; simp [h.1]
  | succ n ih =>
    cases e : pullCell w xs with
    | none => simp [pullCells,e] at h
    | some p =>
      obtain ⟨x,z⟩ := p
      cases g : pullCells w n z with
      | none => simp [pullCells,e,g] at h
      | some p =>
        obtain ⟨ws,r⟩ := p
        simp [pullCells,e,g] at h
        obtain ⟨rfl,rfl⟩ := h
        obtain ⟨len,fit⟩ := ih g
        simp [len,cell_fit e]
        exact fit

/-- Relational semantics at the bit port. A bank is the meaning of the
    emitted fields. No call to `readBank` is part of this machine. -/
def Run (N : ℕ) (xs : List Bool) (t : ℕ) (out : Option (Bank N (plan N) × List Bool)) : Prop :=
  let p := (synthesize N).value
  ∃ u staged, Layout.Run N xs u staged ∧
    match staged, out with
    | none, none => t = u
    | some (words,rest), some (bank,ys) =>
      rest = ys ∧ ∃ v, Trace p.header.wordBits p.header.k (.atPC (.init p.stages) words)
        v (some (events bank,[])) ∧ t = u+v
    | _, _ => False

/-- All bit streams, including truncated positions and partial cells.
    Staging failure does not start the parser; success pays its full price. -/
theorem run_spec (large : 16 ≤ depth N) (xs : List Bool) :
    let p := (synthesize N).value
    let out := (readPositioned N (plan N) p.header.wordBits (bankBase N) xs).map
      fun z => (z.1,z.2.2)
    let bound := Layout.budgetSteps N + cost p.header.k p.stages.length
    ∃ t ≤ bound, Run N xs t out ∧ (out ≠ none → t = bound) := by
  intro p out bound
  let payload := (position p.header.wordBits (bankBase N) xs).1
  let staged := payload.bind (pullCells p.header.wordBits (flatCount N (plan N)))
  have eq : out = staged.bind (fun z =>
      (readBank N (plan N) ⟨z.1,0⟩).map fun r => (r.1,z.2)) := by
    unfold out readPositioned staged payload
    cases (position p.header.wordBits (bankBase N) xs).1 with
    | none => rfl
    | some ys =>
      simp only [Option.bind_eq_bind,Option.bind_some]
      cases pullCells p.header.wordBits (flatCount N (plan N)) ys with
      | none => rfl
      | some z =>
        simp only [Option.bind_some]
        cases readBank N (plan N) ⟨z.1,0⟩ <;> rfl
  obtain ⟨u,le,run,paid⟩ := Layout.run_spec N xs
  rw [(Layout.setup_spec large).1] at run paid
  change Layout.Run N xs u staged at run
  change staged ≠ none → u = Layout.budgetSteps N at paid
  rw [eq]
  cases e : staged with
  | none =>
    rw [e] at run
    exact ⟨u,le.trans (Nat.le_add_right _ _),⟨u,none,run,rfl⟩,by simp⟩
  | some z =>
    obtain ⟨words,rest⟩ := z
    have good := paid (by rw [e]; simp)
    rw [e] at run
    have info : words.length = flatCount N (plan N) ∧ ∀ x ∈ words, x < 2^p.header.wordBits := by
      unfold staged at e
      cases hp : payload with
      | none => simp [hp] at e
      | some ys => rw [hp] at e; exact cells_fit e
    obtain ⟨bank,ys,hb⟩ := splitBank N (plan N) words info.1.ge
    have nil : ys = [] := by
      have h := info.1
      rw [hb,List.length_append,(flatCount_spec bank).1] at h
      exact List.length_eq_zero_iff.mp (by omega)
    subst ys
    rw [List.append_nil] at hb
    subst words
    have tr := (success bank [] info.2).2
    rw [List.append_nil] at tr
    have hk : p.header.k = groups N := by unfold p; rw [synthesize_eq large]
    have hl : p.stages = plan N := by unfold p; rw [synthesize_eq large]
    have read := readBank_spec bank [] 0
    rw [List.append_nil] at read
    simp only [Option.bind_some,read,Option.map_some]
    refine ⟨bound,le_rfl,⟨u,some (flatWords bank,rest),run,?_⟩,fun _ => rfl⟩
    refine ⟨rfl,cost (groups N) (plan N).length,?_,?_⟩
    · change Trace p.header.wordBits p.header.k (.atPC (.init p.stages) _) _ _
      rw [hk,hl]; exact tr
    · unfold bound; rw [hk,hl,good]

end Parser
end PartialComposition.Secret.Linear.Sweep.BitTime.Addresses.StageSynthesis.IndexConversion
