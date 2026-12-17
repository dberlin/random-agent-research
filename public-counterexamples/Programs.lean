module
public import Machines
@[expose] public section
noncomputable section
namespace Public

abbrev U : Ty := fun _ => Unit
abbrev Opt (X : Ty) : Ty := fun n => Option (X n)
abbrev Kernel (X Y : Ty) := ∀ n, X n → Law (Y n)
abbrev At (X : Ty) (a : ℕ) : Ty := fun n => X (n^a)
abbrev Cost := ℕ → ℕ
abbrev unitCost : Cost := fun _ => 1

def constK {X : Ty} (f : ∀ n, Law (X n)) : Kernel U X := fun n _ => f n

def bare {C : CircuitSAT} {m} (H : Rival C m) (x : Word m) :=
  (H x).map (Option.map Subtype.val)

/-- Bounded preimage search, transporting the result to the exact public length. -/
def indexOf (p : ℕ → ℕ) (m : ℕ) := (List.range (m+1)).find? (fun i => decide (p i = m))

theorem indexOf_some {p : ℕ → ℕ} {m i} (h : indexOf p m = some i) : p i = m := by
  unfold indexOf at h
  have e := List.find?_some h
  exact of_decide_eq_true e

theorem indexOf_eq {p : ℕ → ℕ} (hi : Function.Injective p) (i : ℕ) (h : i ≤ p i) :
    indexOf p (p i) = some i := by
  cases e : indexOf p (p i) with
  | none => exact (List.find?_eq_none.mp e i (List.mem_range.mpr (by omega)) (decide_eq_true rfl)).elim
  | some j =>
    have he : p j = p i := indexOf_some e
    rw [hi he]

def install {X : Ty} (p : ℕ → ℕ) (base : ∀ m, X m) (f : ∀ n, X (p n)) (m : ℕ) : X m :=
  match h : indexOf p m with
  | none => base m
  | some n => (show p n = m from indexOf_some h) ▸ f n

theorem install_eq {X : Ty} {p : ℕ → ℕ} (hi : Function.Injective p) (base : ∀ m, X m)
    (f : ∀ n, X (p n)) (i : ℕ) (h : i ≤ p i) : install p base f (p i) = f i := by
  unfold install; split
  · rename_i e; rw [indexOf_eq hi i h] at e; contradiction
  · rename_i n e; rw [indexOf_eq hi i h] at e; cases e; rfl

/-- Truncated orbit arithmetic. No integer larger than (m+1)^a is formed. -/
def boundedLevel (a b m : ℕ) : ℕ → ℕ
  | 0 => min (m+1) b
  | j+1 => min (m+1) ((boundedLevel a b m j)^a)

theorem level_eq {a : ℕ} (ha : 2 ≤ a) (b m i : ℕ) :
    boundedLevel a b m i = min (m+1) (orbit (· ^ a) b i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [boundedLevel,ih,orbit]
    by_cases h : orbit (· ^ a) b i ≤ m+1
    · rw [min_eq_right h]
    · rw [min_eq_left (le_of_not_ge h)]
      have na : a ≠ 0 := by omega
      rw [min_eq_left (Nat.le_self_pow na (m+1)),min_eq_left ((le_of_not_ge h).trans (Nat.le_self_pow na _))]

def traceLaw {a b : ℕ} (seed : Pair b) (step : Kernel Pair (At Pair a)) :
    (i : ℕ) → Law (Pair (orbit (· ^ a) b i))
  | 0 => Law.pure seed
  | i+1 => (traceLaw seed step i).bind (step _)

def onOrbit {a b : ℕ} (ha : 2 ≤ a) (seed : Pair b) (step : Kernel Pair (At Pair a))
    (m : ℕ) : Law (Option (Pair m)) :=
  match h : indexOf (boundedLevel a b m) m with
  | none => Law.pure none
  | some i =>
    have e : boundedLevel a b m i = m := indexOf_some h
    have w : orbit (· ^ a) b i = m := by rw [level_eq ha] at e; omega
    (traceLaw seed step i).map (fun z => some (w ▸ z))

theorem orbit_strict {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) : StrictMono (orbit (· ^ a) b) := by
  apply strictMono_nat_of_lt_succ; intro i
  have g : 2 ≤ orbit (· ^ a) b i := by
    induction i with
    | zero => exact hb
    | succ i ih => exact ih.trans (Nat.le_self_pow (by omega : a ≠ 0) _)
  rw [orbit]; have := grow ha g; omega

theorem onOrbit_eq {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (seed : Pair b)
    (step : Kernel Pair (At Pair a)) (i : ℕ) :
    onOrbit ha seed step (orbit (· ^ a) b i) = (traceLaw seed step i).map some := by
  let m := orbit (· ^ a) b i
  have ei : boundedLevel a b m i = m := by rw [level_eq ha,min_eq_right (by unfold m; omega)]
  have h : i ≤ m := (orbit_strict ha hb).id_le i
  unfold onOrbit; split
  · rename_i e
    have bad := List.find?_eq_none.mp e i (List.mem_range.mpr (by omega))
    exact (bad (decide_eq_true ei)).elim
  · rename_i j e
    have w : boundedLevel a b m j = m := indexOf_some e
    rw [level_eq ha] at w
    have same : j = i := (orbit_strict ha hb).injective (show orbit (· ^ a) b j = m by omega)
    subst j; rfl

/-- Worst-case number of calls to fixed uniform polynomial-time blocks. A single
finite derivation gives the program for *all* lengths. A block is circuit
wiring, drawing a rectangular bit array, a word operation or a counter step.
The two size-changing instructions search only through the public length;
`iterate` keeps a single pair and runs at most m transitions of size ≤ m. -/
inductive Runs (C : CircuitSAT) : {X Y : Ty} → Kernel X Y → Cost → Prop
  | wire {X Y} {f : Arr X Y} : Circuit f →
      Runs C (X := X) (Y := Y) (fun n x => Law.pure (f n x)) unitCost
  | serial {X Y Z} {f : Kernel X Y} {g : Kernel Y Z} {u v} : Runs C f u → Runs C g v →
      Runs C (X := X) (Y := Z) (fun n x => (f n x).bind (g n)) (fun n => u n + v n)
  | parallel {X Y Z} {f : Kernel X Y} {g : Kernel X Z} {u v} : Runs C f u → Runs C g v →
      Runs C (X := X) (Y := ProdTy Y Z) (fun n x => (f n x).bind fun y => (g n x).map (y,·))
        (fun n => u n + v n)
  | shift {X Y} {f : Kernel X Y} {u a} : Runs C f u →
      Runs C (X := At X a) (Y := At Y a) (fun n => f (n^a)) (fun n => u (n^a))
  | table {k b : Cost} : Poly k → Poly b →
      Runs C (X := U) (Y := fun n => Fin (k n) → Word (b n)) (fun _ _ => coinLaw _) unitCost
  | play (F : Solver C) : Runs C (X := Word) (Y := Opt Word) (fun n => bare (F.play n)) unitCost
  | mapSome {X Y Z} {f : Kernel X (Opt Y)} {g : Arr Y Z} {u} : Runs C f u → Circuit g →
      Runs C (X := X) (Y := Opt Z) (fun n x => (f n x).map (Option.map (g n))) (fun n => u n+1)
  | guardSize {Y} {f : Kernel Strings (Opt Y)} {u} : Runs C f u →
      Runs C (X := Strings) (Y := Opt Y) (fun n p => if p.length ≤ 2*n then f n p else Law.pure none)
        (fun n => u n+1)
  | estimate {X Y} {f : Kernel X (Opt Y)} {u l t d} : Runs C f u → Poly l → Poly t → Poly d →
      Runs C (X := X) (Y := Bit) (fun n x => test (f n x) Option.isSome (l n) (t n / (d n:ℚ)))
        (fun n => l n * (u n+1) + 1)
  | prefixWalk {f : Kernel Strings Bit} {u} : Runs C f u → (full : Bool) →
      Runs C (X := U) (Y := Strings) (fun n _ => if full then walk (f n) (2*n)
        else (depthClock n).bind (walk (f n))) (fun n => 2*n*(u n+1)+1)
  | retry {X Y} {f : Kernel X (Opt Y)} {u l} : Runs C f u → Poly l →
      Runs C (X := X) (Y := Opt Y) (fun n x => retries (f n x) (l n)) (fun n => l n*(u n+1)+1)
  | checkAt {q : Cost} {f : Kernel (fun n => Word (q n)) (fun n => Option (Word (q n)))} {u} :
      Runs C f u → Poly q →
      Runs C (X := fun n => Word (q n)) (Y := fun n => Option (Word (q n))) (fun n x => (f n x).map fun w =>
        (attempt (C := C) x w).map Subtype.val) (fun n => u n+1)
  | unpack : Runs C (X := Strings) (Y := Pair) (fun n p => Law.pure (splitPair n p)) unitCost
  | push (b : Bool) : Runs C (X := Strings) (Y := Strings) (fun _ p => Law.pure (b::p)) unitCost
  | pop : Runs C (X := Strings) (Y := Strings) (fun _ p => Law.pure p.tail) unitCost
  | forget {X} : Runs C (X := X) (Y := U) (fun _ _ => Law.pure ()) unitCost
  | wrap {X} : Runs C (X := X) (Y := Opt X) (fun _ x => Law.pure (some x)) unitCost
  | fallback {X} {f : Kernel X (Opt Word)} {u} : Runs C f u → Runs C (X := X) (Y := Word)
      (fun n x => (f n x).map fun w => w.getD (C.dummy n ())) (fun n => u n+1)
  | select : Runs C (X := ProdTy Word (ProdTy Bit (Opt Word))) (Y := Opt Word)
      (fun _ z => Law.pure (if z.2.1 && z.2.2.isSome then some z.1 else none)) unitCost
  | preimage {a : ℕ} {X Y} {f : Kernel (At X a) (At Y a)} {d : Kernel X Y} {u v}
      {g : Kernel X Y} : 2 ≤ a → Runs C f u → Runs C d v → (∀ n, g (n^a) = f n) →
      (∀ m, (∀ n : ℕ, n^a ≠ m) → g m = d m) → Runs C g (fun m => m+2+u m+v m)
  | iterate {a b} {step : Kernel Pair (At Pair a)} {u} (ha : 2 ≤ a) (hb : 2 ≤ b)
      (seed : Pair b) : Runs C step u → Runs C (constK (X := Opt Pair) (onOrbit ha seed step))
        (fun m => (m+1)*(m+1+u m)+1)

theorem Runs.polynomial {C : CircuitSAT} {X Y} {f : Kernel X Y} {u} (h : Runs C f u) : Poly u := by
  induction h with
  | wire | table | play | unpack | push | pop | forget | wrap | select => exact .const _
  | serial _ _ hf hg | parallel _ _ hf hg => exact hf.add hg
  | shift _ hf => exact hf.comp (.pow .size _)
  | mapSome _ _ hf | guardSize _ hf | fallback _ hf | checkAt _ _ hf => exact hf.add (.const _)
  | estimate _ l _ _ hf | retry _ l hf => exact (l.mul (hf.add (.const _))).add (.const _)
  | prefixWalk _ _ hf => exact (((Poly.const 2).mul .size).mul (hf.add (.const _))).add (.const _)
  | preimage _ _ _ _ _ hf hd => exact ((Poly.size.add (.const _)).add hf).add hd
  | iterate _ _ _ _ hf =>
    have t := Poly.size.add (.const 1)
    exact (t.mul (t.add hf)).add (.const _)

def Fast (C : CircuitSAT) {X Y} (f : Kernel X Y) := ∃ u, Runs C f u

def PPTSampler (C : CircuitSAT) (G : Sampler) := Fast C (constK (X := Word) G)
def PPTFinder (C : CircuitSAT) (H : Finder C) := Fast C (X := Word) (Y := Opt Word) (fun n => bare (H n))

variable {C : CircuitSAT} (F : Solver C) (c a : ℕ)

theorem Runs.same {X Y} {f g : Kernel X Y} {u} (hf : Runs C f u) (eq : ∀ n x, f n x = g n x) :
    Runs C g u := (show f = g from funext fun n => funext (eq n)) ▸ hf

theorem play_fast : PPTFinder C F.play := ⟨_,.play F⟩

theorem paper_fast : Fast C (X := Strings) (Y := At Word (degree F c))
    (fun n p => (coinLaw (Rows F c n)).map (paper F c p)) := by
  have ht := Runs.table (C := C) (Poly.tape c) F.polynomial
  have idP := Runs.wire (C := C) (Circuit.ident (X := Strings))
  exact ⟨_,(idP.parallel (Runs.forget.serial ht)).serial
    (Runs.wire (image F c).encoder)⟩

theorem draw_fast : Fast C (X := Strings) (Y := Opt Pair) (draw F c) := by
  obtain ⟨_,h⟩ := paper_fast F c
  have k := (h.serial ((Runs.play F).shift (a := degree F c))).mapSome (image F c).reading
  refine ⟨_,k.guardSize.same ?_⟩
  intro n p; apply Law.ext; intro f
  unfold draw source; by_cases hp : p.length ≤ 2*n
  · simp only [hp,ite_true]
    apply (coinLaw (Rows F c n)).congr; intro r
    apply (F.play _ (paper F c p r)).congr; intro w; cases w <;> rfl
  · simp [hp,Law.bind,Law.const,Law.pure]

theorem policy_fast : Fast C (X := Strings) (Y := Bit) (playBit F c) := by
  obtain ⟨_,h⟩ := draw_fast F c
  have w := Poly.size.pow (degree F c)
  have l : Poly (walkTrials c (degree F c)) :=
    ((((Poly.const 1024).mul .size).mul (w.pow c)).mul (w.pow c))
  have r := ((Runs.push false).serial h).estimate l (.const 3) ((Poly.const 32).mul (w.pow c))
  refine ⟨_,r.same ?_⟩
  intro n p; unfold playBit cap q; push_cast
  rw [show (3:ℚ) / (32 * ((n:ℚ)^degree F c)^c) =
      3 * (1 / (4 * ((n:ℚ)^degree F c)^c)) / 8 by rw [div_mul_eq_div_div,div_mul_eq_div_div]; ring]
  rfl

theorem intermediate_fast : Fast C (constK (X := Strings) (intermediate F c)) := by
  obtain ⟨_,h⟩ := policy_fast F c; exact ⟨_,h.prefixWalk false⟩

theorem inner_fast (z : Probe) : PPTSampler C (inner F c z) := by
  obtain ⟨_,h⟩ := intermediate_fast F c
  obtain ⟨_,d⟩ := draw_fast F c
  have pre : Fast C (X := Strings) (Y := Strings) (fun _ p => Law.pure (origin p z)) := by
    cases z <;> first | exact ⟨_,.wire .ident⟩ | exact ⟨_,.push false⟩
  obtain ⟨_,t⟩ := pre
  exact ⟨_,((h.serial t |>.serial d).mapSome Circuit.fst).fallback⟩

theorem outer_fast (z : Probe) : Fast C (constK (X := At Word (degree F c)) (outer F c z)) := by
  obtain ⟨_,h⟩ := intermediate_fast F c
  obtain ⟨_,d⟩ := paper_fast F c
  have pre : Fast C (X := Strings) (Y := Strings) (fun _ p => Law.pure (dest p z)) := by
    cases z <;> first | exact ⟨_,.wire .ident⟩ | exact ⟨_,.push false⟩ | exact ⟨_,.push true⟩
  obtain ⟨_,t⟩ := pre
  refine ⟨_,(h.serial (t.serial d)).same ?_⟩
  intro n _; apply Law.ext; intro f
  apply (intermediate F c n).congr; intro p; rfl

theorem recycle_fast (z : Probe) : Fast C (X := At Word (degree F c)) (Y := At (Opt Word) (degree F c))
    (fun n => bare (recycle F c z n)) := by
  obtain ⟨_,h⟩ := draw_fast F c
  have pre : Fast C (X := Strings) (Y := Strings) (fun _ p => Law.pure (revertProbe z p)) := by
    cases z <;> first | exact ⟨_,.wire .ident⟩ | exact ⟨_,.pop⟩
  obtain ⟨_,t⟩ := pre
  have d := ((Runs.wire (C := C) C.read).shift (a := degree F c)).serial t
  have r := (d.serial h).mapSome (image F c).packing
  exact ⟨_,r.checkAt (Poly.size.pow _)⟩

theorem leaves_fast : PPTSampler C (leaves F c) ∧ PPTFinder C (leafTry F c) := by
  obtain ⟨_,t⟩ := policy_fast F c
  have r := (t.prefixWalk true).serial Runs.unpack
  exact ⟨⟨_,r.serial (.wire .fst)⟩,⟨_,((Runs.forget.serial (r.serial (.wire .snd))).serial .wrap).checkAt .size⟩⟩

theorem attempts_poly : Poly (attempts c a) :=
  ((Poly.const 4).mul ((Poly.const 4).mul (.pow .size c))).mul
    ((((Poly.const 512).mul ((Poly.const 4).mul .size)).mul (Poly.tape c)).mul
      (((Poly.const 2).mul .size).mul ((Poly.tape c).comp (.pow .size a))))

theorem screening_poly : Poly (screening c a) :=
  (attempts_poly c a).mul (((Poly.const 4).mul (.pow .size c)).pow 2)

theorem recover_fast {H : Finder C} (h : PPTFinder C H) : PPTFinder C (recover c a H) := by
  obtain ⟨_,t⟩ := h
  refine ⟨_, (t.retry (attempts_poly c a)).same ?_⟩
  intro n x; unfold bare recover
  generalize attempts c a n = l
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [retries,retries,ih]
    apply Law.ext; intro f
    apply (H n x).congr; intro w; cases w <;> rfl

theorem sample_fast {G : Sampler} {H : Finder C} (g : PPTSampler C G) (h : PPTFinder C H) :
    PPTSampler C (sample F c a G H) := by
  obtain ⟨_,t⟩ := g
  obtain ⟨_,u⟩ := h
  have e := (Runs.play F).estimate (screening_poly c a) (.const 3)
    ((Poly.const 8).mul (Poly.size.pow c))
  have trial := t.serial (((Runs.wire .ident).parallel (e.parallel u)).serial .select)
  have ht : Fast C (constK (X := Opt Word) (publicTrial F c a G H)) := by
    refine ⟨_,trial.same ?_⟩
    intro n _; apply Law.ext; intro f
    apply (G n).congr; intro x
    have eq : test (bare (F.play n) x) Option.isSome (screening c a n) ((3:ℕ) / ((8*n^c:ℕ):ℚ)) =
        test (F.play n x) Option.isSome (screening c a n) (3 * cap c n / 2) := by
      rw [test_eq,test_eq]
      have he : chance (bare (F.play n) x) Option.isSome = chance (F.play n x) Option.isSome := by
        apply (F.play n x).congr; intro w; cases w <;> rfl
      have ht : ((3:ℕ):ℚ) / ((8*n^c:ℕ):ℚ) = 3 * cap c n / 2 := by
        unfold cap; push_cast; rw [div_mul_eq_div_div,div_mul_eq_div_div]; ring
      simp only [he,ht]
    simp only [Law.map,Law.bind,Law.pure,eq]
    apply Law.congr; intro b
    apply (H n x).congr; intro w; cases w <;> rfl
  obtain ⟨_,v⟩ := ht
  exact ⟨_,(v.retry (attempts_poly c a)).fallback⟩

def publicG (C : CircuitSAT) (D : ∀ n, Law (Word (n^a))) : Sampler :=
  install (X := fun m => Law (Word m)) (· ^ a) (fun m => Law.pure (C.dummy m ())) D

def publicH (H : ∀ n, Rival C (n^a)) : Finder C :=
  install (X := Rival C) (· ^ a) F.play H

theorem G_eq (ha : 2 ≤ a) (D : ∀ n, Law (Word (n^a))) (n) :
    publicG a C D (n^a) = D n :=
  install_eq (Nat.pow_left_injective (by omega : a ≠ 0)) _ _ n (Nat.le_self_pow (by omega) n)

theorem H_eq (ha : 2 ≤ a) (H : ∀ n, Rival C (n^a)) (n) :
    publicH F a H (n^a) = H n :=
  install_eq (Nat.pow_left_injective (by omega : a ≠ 0)) _ _ n (Nat.le_self_pow (by omega) n)

theorem G_fast (ha : 2 ≤ a) {D : ∀ n, Law (Word (n^a))}
    (h : Fast C (constK (X := At Word a) D)) : PPTSampler C (publicG a C D) := by
  obtain ⟨_,t⟩ := h
  refine ⟨_,Runs.preimage ha t (Runs.wire C.blank) ?_ ?_⟩
  · intro n; funext x; exact G_eq a ha D n
  · intro m no; funext x; unfold constK publicG install; split
    · rfl
    · rename_i n e; exact (no n (indexOf_some (i := n) e)).elim

theorem H_fast (ha : 2 ≤ a) {H : ∀ n, Rival C (n^a)}
    (h : Fast C (X := At Word a) (Y := At (Opt Word) a) (fun n => bare (H n))) :
    PPTFinder C (publicH F a H) := by
  obtain ⟨_,t⟩ := h
  refine ⟨_,Runs.preimage ha t (Runs.play F) ?_ ?_⟩
  · intro n; rw [H_eq F a ha]
  · intro m no; unfold publicH install; split
    · rfl
    · rename_i n e; exact (no n (indexOf_some (i := n) e)).elim

#print axioms Runs.polynomial
#print axioms sample_fast
#print axioms recover_fast
end Public
