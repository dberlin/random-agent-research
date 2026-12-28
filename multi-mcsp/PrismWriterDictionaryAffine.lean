module

public import LabelOrder
public import Reduction
import all Lexicode

@[expose] public section
noncomputable section
namespace Multi.PrismWriter.DictionaryOrder
open Classical Finset

variable {n w x y z : ℕ}

/-- The last bit at which `x < n` differs from `n`. The corresponding
aligned interval has a free suffix of exactly this many bits. -/
def width (n x : ℕ) := Nat.log 2 (x ^^^ n)

private theorem zero_iff (a b : ℕ) : a ^^^ b = 0 ↔ a = b := by
  constructor
  · intro h
    have e := congrArg (a ^^^ ·) h
    rwa [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor,Nat.xor_zero,eq_comm] at e
  · rintro rfl; exact Nat.xor_self _

private theorem cancel (a b : ℕ) : a ^^^ (a ^^^ b) = b := by
  rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]

private theorem diff_small (a b d : ℕ) : a ^^^ b < 2^d ↔ a / 2^d = b / 2^d := by
  rw [← zero_iff (a / 2^d),← Nat.xor_div_two_pow,Nat.div_eq_zero_iff]
  simp

private theorem split_width (hx : x < n) (d : ℕ) :
    width n x < d ↔ x / 2^d = n / 2^d := by
  rw [← diff_small,width,Nat.log_lt_iff_lt_pow (by decide) (mt (zero_iff x n).mp hx.ne)]

theorem width_anti (h : x ≤ y) (hy : y < n) : width n y ≤ width n x := by
  have e := (split_width (h.trans_lt hy) (width n x + 1)).mp (by omega)
  apply Nat.le_of_lt_succ
  apply (split_width hy _).mpr
  exact le_antisymm (Nat.div_le_div_right hy.le) (e.symm.trans_le (Nat.div_le_div_right h))

private theorem width_le (hx : x < n) : width n x ≤ n := by
  apply Nat.le_of_lt_succ
  apply (split_width hx _).mpr
  have hn : n < 2^(n+1) := (Nat.lt_two_pow_self).trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.le_succ n))
  rw [Nat.div_eq_of_lt hn,Nat.div_eq_of_lt (hx.trans hn)]

/-- The interval is the entire high-bit fibre, not merely a subset. -/
theorem interval (hx : x < n) (hw : width n x = w) (y : ℕ) :
    (y < n ∧ width n y = w) ↔ y / 2^w = x / 2^w := by
  have upper := (split_width hx (w+1)).mp (by omega)
  have lower : x / 2^w < n / 2^w := lt_of_le_of_ne (Nat.div_le_div_right hx.le)
    (fun h => (not_lt_of_ge hw.ge) ((split_width hx w).mpr h))
  have half (a : ℕ) : a / 2^(w+1) = a / 2^w / 2 := by rw [pow_succ,Nat.div_div_eq_div_mul]
  constructor
  · rintro ⟨hy,hw'⟩
    have u := (split_width hy (w+1)).mp (by omega)
    have l : y / 2^w < n / 2^w := lt_of_le_of_ne (Nat.div_le_div_right hy.le)
      (fun h => (not_lt_of_ge hw'.ge) ((split_width hy w).mpr h))
    rw [half,half] at upper u
    omega
  · intro e
    have hy : y < n := Nat.lt_of_div_lt_div (e.trans_lt lower)
    have u : width n y < w+1 := (split_width hy _).mpr (by rw [half,e,← half,upper])
    have l : ¬ width n y < w := fun h => lower.ne (e.symm.trans ((split_width hy w).mp h))
    omega

private theorem shift_interval (hx : x < n) (hw : width n x = w) (hd : y < 2^w) :
    x ^^^ y < n ∧ width n (x ^^^ y) = w := by
  apply (interval hx hw _).mpr
  rw [Nat.xor_div_two_pow,Nat.div_eq_of_lt hd,Nat.xor_zero]

private theorem same_diff (hx : x < n) (hw : width n x = w) (hy : y < n) (hw' : width n y = w) :
    x ^^^ y < 2^w := (diff_small ..).mpr ((interval hy hw' x).mp ⟨hx,hw⟩)

/-- For a fixed nonzero kernel difference, lexicographic leaders are closed
under XOR. This uses the leading differing bit, not preservation of order
under arbitrary translation. -/
private theorem leader_add {h : ℕ} (hx : x ≤ x ^^^ h) (hy : y ≤ y ^^^ h) :
    x ^^^ y ≤ x ^^^ y ^^^ h := by
  rcases hy.eq_or_lt with e|lt
  · rw [Nat.xor_assoc,← e]
  · rw [Nat.xor_assoc]
    exact (Lexicode.xor_order lt (by rw [cancel]; exact hx)).le

/-- A binary basis enumeration in increasing integer order. The affine
origin is the zeroth member, not necessarily the zero vector. -/
structure BasisOrder (P : ℕ → Prop) (d : ℕ) (f : ℕ → ℕ) : Prop where
  strict : StrictMonoOn f (Set.Iio (2^d))
  image : ∀ x, P x ↔ ∃ i < 2^d, f i = x
  affine : ∀ i j, i < 2^d → j < 2^d → f (i ^^^ j) = f 0 ^^^ (f i ^^^ f j)

private theorem chosen_subspace {P : ℕ → Prop} (zero : P 0)
    (add : ∀ x y, P x → P y → P (x ^^^ y)) (x : ℕ) : Lexicode.chosen P x ↔ P x := by
  have mem (y : ℕ) (h : Lexicode.chosen P y) : P y := by
    by_cases e : y = 0
    · rwa [e]
    · simpa using Lexicode.chosen_iff.mp h 0 (Nat.pos_of_ne_zero e) (Lexicode.chosen_zero P)
  exact ⟨mem x,fun h => Lexicode.chosen_iff.mpr fun y _ hy => add x y h (mem y hy)⟩

theorem basis_order {P : ℕ → Prop} (ne : ∃ x, P x) (bound : ∀ x, P x → x < n)
    (closed : ∀ x y z, P x → P y → P z → P (x ^^^ (y ^^^ z))) :
    ∃ d f, BasisOrder P d f := by
  let b := Nat.find ne
  have hb : P b := Nat.find_spec ne
  have low (x) (hx : P x) : b ≤ x := Nat.find_min' ne hx
  let Q := fun x => P (b ^^^ x)
  have zero : Q 0 := by simpa [Q] using hb
  have add (x y) (hx : Q x) (hy : Q y) : Q (x ^^^ y) := by
    have h := closed b _ _ hb hx hy
    rw [Nat.xor_comm b x,Nat.xor_assoc x b,cancel] at h
    exact h
  obtain ⟨d,_,f,hf⟩ := Lexicode.sorted_linear Q n
  have im (x) : Q x ↔ ∃ i < 2^d, f i = x := by
    rw [← hf.image,chosen_subspace zero add]
    refine ⟨fun hx => ⟨?_,hx⟩,And.right⟩
    have t : n < 2^n := Nat.lt_two_pow_self
    simpa only [cancel] using Nat.xor_lt_two_pow ((bound b hb).trans t) ((bound _ hx).trans t)
  have mem (i) (hi : i < 2^d) : Q (f i) := (im _).mpr ⟨i,hi,rfl⟩
  have f0 : f 0 = 0 := by
    have h := hf.linear 0 0 (by positivity) (by positivity)
    simpa using h
  refine ⟨d,fun i => b ^^^ f i,?_,?_,?_⟩
  · intro i hi j hj le
    exact Lexicode.xor_order (hf.strict hi hj le) (low _ (add _ _ (mem _ hi) (mem _ hj)))
  · intro x
    constructor
    · intro hx
      have h : Q (b ^^^ x) := by simpa [Q,cancel] using hx
      obtain ⟨i,hi,he⟩ := (im _).mp h
      exact ⟨i,hi,by rw [he,cancel]⟩
    · rintro ⟨i,hi,rfl⟩
      exact mem i hi
  · intro i j hi hj
    rw [hf.linear i j hi hj,f0,Nat.xor_zero,Nat.xor_comm b (f i),Nat.xor_assoc (f i) b,cancel]

/-- Extend the linear label map past `n` only for algebra. The actual
enumeration always uses ranks strictly below `n`. -/
def linearWord (n : ℕ) := (Lexicode.build_linear (Nat.log 2 n + 1)).choose_spec.2.choose

theorem linearWord_add {i j : ℕ} (hi : i < n) (hj : j < n) :
    linearWord n (i ^^^ j) = linearWord n i ^^^ linearWord n j := by
  obtain ⟨hs,h⟩ := (Lexicode.build_linear (Nat.log 2 n + 1)).choose_spec.2.choose_spec
  have lim := (h n (Nat.lt_pow_succ_log_self (by decide) n).le).1
  exact hs.linear _ _ (hi.trans_le lim) (hj.trans_le lim)

def digit (n i x : ℕ) := linearWord n x / 2^(5*i) % 2^5

theorem digit_lt (i x : ℕ) : digit n i x < 32 := Nat.mod_lt _ (by decide : 0 < 2^5)

theorem digit_add (i : ℕ) (hx : x < n) (hy : y < n) :
    digit n i (x ^^^ y) = digit n i x ^^^ digit n i y := by
  unfold digit
  rw [linearWord_add hx hy,Nat.xor_div_two_pow]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow,Nat.testBit_xor,Nat.testBit_xor,
    Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
  cases decide (j < 5) <;> simp

theorem mem_code (r : Fin n) (x : CodeBit n) :
    x ∈ code n r.rev ↔ x.2.val = digit n x.1.val r.val := by
  let L := Nat.log 2 n + 1
  let hn := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  let w := Greedy.build L n hn
  have eq := ((Lexicode.build_linear L).choose_spec.2.choose_spec.2 n hn).2 r.rev
  rw [Fin.val_rev,show n-1-(n-(r.val+1)) = r.val by omega] at eq
  have val : digit n x.1.val r.val = (w r.rev x.1).val := by
    unfold digit linearWord
    rw [pow_mul 2 5 x.1.val,← eq]
    exact congrArg (fun z : Greedy.Word L => (z x.1).val)
      (finFunctionFinEquiv.symm_apply_apply (w r.rev))
  rw [val,Fin.val_inj]
  exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_univ _,h⟩⟩

abbrev bits (n : ℕ) := Nat.log 2 n
abbrev length (n : ℕ) := 4*(bits n+1)
def cut (n j : ℕ) := min ((j+1)*bits n) (32*length n)

/-- Condition only when the boundary really splits a symbol. -/
def symbol (n j x : ℕ) : Fin 32 :=
  if cut n j % 32 = 0 then 0 else ⟨digit n (cut n j / 32) x,digit_lt ..⟩

def visible (n j : ℕ) (s : Fin 32) (i : ℕ) : Prop :=
  i < cut n j / 32 ∨ (i = cut n j / 32 ∧ s.val < cut n j % 32)

def part (n j x : ℕ) : Finset (CodeBit n) :=
  univ.filter fun p => p.2.val = digit n p.1.val x ∧ index p < cut n j

theorem visible_iff (n j i x : ℕ) :
    visible n j (symbol n j x) i ↔ i*32 + digit n i x < cut n j := by
  unfold visible symbol
  have := digit_lt (n := n) i x
  split
  · omega
  · by_cases he : i = cut n j / 32
    · subst i
      simp only [lt_self_iff_false,false_or,true_and]
      omega
    · omega

theorem part_mem (n j x : ℕ) (p : CodeBit n) :
    p ∈ part n j x ↔ p.2.val = digit n p.1.val x ∧ visible n j (symbol n j x) p.1.val := by
  rw [part,mem_filter,visible_iff,index]
  simp only [mem_univ,true_and]
  exact ⟨fun ⟨h,l⟩ => ⟨h,by rwa [← h]⟩,fun ⟨h,l⟩ => ⟨h,by rwa [h]⟩⟩

theorem part_eq (j : ℕ) (h : 0 < bits n) (r : Fin n) :
    part n j r.val = code n r.rev ∩ univ.filter (fun x => index x / bits n ≤ j) := by
  ext p
  simp only [part,mem_filter,mem_univ,true_and,mem_inter,mem_code,cut,lt_min_iff]
  have le : index p < 32*length n := by unfold index length bits; omega
  rw [and_iff_left le,← Nat.div_lt_iff_lt_mul h]
  omega

/-- Symbol tuples rather than arbitrary subsets: equality means exactly the
same included positions with the same symbol in each. -/
theorem part_ext (j : ℕ) :
    part n j x = part n j y ↔
      (∀ i < length n, visible n j (symbol n j x) i ↔ visible n j (symbol n j y) i) ∧
      (∀ i < length n, visible n j (symbol n j x) i → digit n i x = digit n i y) := by
  have lookup (u v : ℕ) (e : part n j u = part n j v) (i : ℕ) (hi : i < length n)
      (vis : visible n j (symbol n j u) i) :
      digit n i u = digit n i v ∧ visible n j (symbol n j v) i := by
    let p : CodeBit n := (⟨i,hi⟩,⟨digit n i u,digit_lt ..⟩)
    have h : p ∈ part n j u := (part_mem ..).mpr ⟨rfl,vis⟩
    exact (part_mem n j v p).mp (e ▸ h)
  constructor
  · intro h
    exact ⟨fun i hi => ⟨fun z => (lookup x y h i hi z).2,fun z => (lookup y x h.symm i hi z).2⟩,
      fun i hi z => (lookup x y h i hi z).1⟩
  · rintro ⟨pos,dig⟩
    ext p
    rw [part_mem,part_mem,← pos p.1.val p.1.isLt]
    by_cases h : visible n j (symbol n j x) p.1.val
    · rw [dig _ p.1.isLt h]
    · simp [h]

variable {j : ℕ} {s : Fin 32}

/-- The source for one projection after fixing the exposed part of the symbol. -/
def Slice (n j w : ℕ) (s : Fin 32) (x : ℕ) : Prop :=
  x < n ∧ width n x = w ∧ symbol n j x = s

private theorem diff_bound (hx : Slice n j w s x) (hy : Slice n j w s y) : x ^^^ y < n := by
  have e : x / 2^w < n / 2^w := lt_of_le_of_ne (Nat.div_le_div_right hx.1.le)
    (fun h => (not_lt_of_ge hx.2.1.ge) ((split_width hx.1 w).mpr h))
  have b : 2^w ≤ n := by
    have l : 1 ≤ n / 2^w := lt_of_le_of_lt (Nat.zero_le _) e
    simpa using (Nat.le_div_iff_mul_le (by positivity : 0 < 2^w)).mp l
  exact (same_diff hx.1 hx.2.1 hy.1 hy.2.1).trans_le b

private theorem shift_slice {u : ℕ} {t : Fin 32} (hx : Slice n j w s x)
    (hy : Slice n j w s y) (hz : Slice n j u t z) (le : w ≤ u) :
    Slice n j u t (z ^^^ (x ^^^ y)) := by
  have b := (same_diff hx.1 hx.2.1 hy.1 hy.2.1).trans_le (Nat.pow_le_pow_right (by decide) le)
  obtain ⟨bound,eq⟩ := shift_interval hz.1 hz.2.1 b
  refine ⟨bound,eq,?_⟩
  rw [← hz.2.2]
  have same := hx.2.2.trans hy.2.2.symm
  unfold symbol at same ⊢
  split
  · rfl
  · next h =>
    rw [ite_eq_right h,ite_eq_right h] at same
    apply Fin.ext
    have he : digit n (cut n j / 32) x = digit n (cut n j / 32) y := congrArg Fin.val same
    simp only [digit_add _ hz.1 (diff_bound hx hy),digit_add _ hx.1 hy.1,he,
      Nat.xor_self,Nat.xor_zero]

/-- Transfer a difference into an earlier source interval. This is the nested\nprojected-directions argument, including the case where both partial symbols\nare omitted and their conditioned values need not be equal. -/
theorem overlap_transfer {u : ℕ} {t : Fin 32} (hx : Slice n j w s x)
    (hy : Slice n j w s y) (hz : Slice n j u t z) (le : w ≤ u)
    (eq : part n j z = part n j x) :
    Slice n j u t (z ^^^ (x ^^^ y)) ∧ part n j (z ^^^ (x ^^^ y)) = part n j y := by
  have moved := shift_slice hx hy hz le
  obtain ⟨pos,dig⟩ := (part_ext j).mp eq
  refine ⟨moved,(part_ext _).mpr ⟨?_,?_⟩⟩
  · intro i hi
    rw [moved.2.2,← hz.2.2,pos _ hi,hx.2.2,hy.2.2]
  · intro i hi vis
    rw [moved.2.2,← hz.2.2] at vis
    rw [digit_add _ hz.1 (diff_bound hx hy),digit_add _ hx.1 hy.1,dig i hi vis,cancel]

/-- Earlier aligned intervals have larger free suffixes. Among copies from\none interval keep the smaller condition, then the first source in the fibre. -/
def priority (n j x : ℕ) := (n-width n x)*32 + (symbol n j x).val

def First (n j x : ℕ) : Prop :=
  x < n ∧ ∀ y, y < n → part n j y = part n j x →
    priority n j x ≤ priority n j y ∧ (priority n j x = priority n j y → x ≤ y)

def Kept (n j w : ℕ) (s : Fin 32) (x : ℕ) : Prop := Slice n j w s x ∧ First n j x

theorem first_exists (j : ℕ) (hx : x < n) : ∃ y, First n j y ∧ part n j y = part n j x := by
  let A := (range n).filter fun y => part n j y = part n j x
  have hA : A.Nonempty := ⟨x,mem_filter.mpr ⟨mem_range.mpr hx,rfl⟩⟩
  let p := (A.image (priority n j)).min' (hA.image _)
  obtain ⟨z,hz,hp⟩ := mem_image.mp ((A.image (priority n j)).min'_mem (hA.image _))
  let B := A.filter fun y => priority n j y = p
  have hB : B.Nonempty := ⟨z,mem_filter.mpr ⟨hz,hp⟩⟩
  let y := B.min' hB
  obtain ⟨hy,ey⟩ := mem_filter.mp (B.min'_mem hB)
  obtain ⟨by',e⟩ := mem_filter.mp hy
  refine ⟨y,⟨mem_range.mp by',?_⟩,e⟩
  intro u hu eu
  have mem : u ∈ A := mem_filter.mpr ⟨mem_range.mpr hu,eu.trans e⟩
  rw [show priority n j y = p from ey]
  exact ⟨Finset.min'_le _ _ (mem_image_of_mem _ mem),fun h =>
    B.min'_le _ (mem_filter.mpr ⟨mem,h.symm⟩)⟩

theorem first_unique (hx : First n j x) (hy : First n j y) (eq : part n j x = part n j y) :
    x = y := by
  obtain ⟨l,le⟩ := hx.2 y hy.1 eq.symm
  obtain ⟨r,ge⟩ := hy.2 x hx.1 eq
  exact le_antisymm (le (le_antisymm l r)) (ge (le_antisymm r l))

private theorem same_priority (hx : Slice n j w s x) (hy : Slice n j w s y) :
    priority n j x = priority n j y := by
  rw [priority,priority,hx.2.1,hy.2.1,hx.2.2,hy.2.2]

private theorem priority_width (hx : x < n) (hy : y < n)
    (hp : priority n j x ≤ priority n j y) : width n y ≤ width n x := by
  have := width_le hx
  have := width_le hy
  unfold priority at hp
  omega

/-- One surviving point forces the entire conditioned image to survive.
The sole residual test is minimality within the fibre of this one piece. -/
theorem kept_iff (rep : Kept n j w s x) (hy : Slice n j w s y) :
    Kept n j w s y ↔
      ∀ z, Slice n j w s z → part n j z = part n j y → y ≤ z := by
  constructor
  · exact fun h z hz he => (h.2.2 z hz.1 he).2 (same_priority hy hz)
  intro h
  refine ⟨hy,hy.1,?_⟩
  intro z hz he
  have le : priority n j y ≤ priority n j z := by
    by_contra! hp
    have wz := priority_width hz hy.1 hp.le
    rw [hy.2.1] at wz
    have sz : Slice n j (width n z) (symbol n j z) z := ⟨hz,rfl,rfl⟩
    obtain ⟨m,e⟩ := overlap_transfer hy rep.1 sz wz he
    have l := (rep.2.2 _ m.1 e).1
    rw [same_priority rep.1 hy,same_priority m sz] at l
    omega
  refine ⟨le,fun eq => h z ⟨hz,?_,?_⟩ he⟩
  · have l := priority_width hz hy.1 eq.ge
    have r := priority_width hy.1 hz eq.le
    exact (le_antisymm r l).trans hy.2.1
  · have hx := width_le hz
    have hy' := width_le hy.1
    rw [← hy.2.2]
    apply Fin.ext
    unfold priority at eq
    omega

private theorem leader (hx : Kept n j w s x) (hy : Slice n j w s y)
    (hz : Slice n j w s z) (eq : part n j z = part n j y) :
    x ≤ x ^^^ (y ^^^ z) := by
  have sh := shift_slice hy hz hx.1 le_rfl
  apply (kept_iff hx hx.1).mp hx _ sh
  obtain ⟨_,he⟩ := (part_ext _).mp eq
  apply (part_ext _).mpr
  rw [sh.2.2,hx.1.2.2]
  refine ⟨fun _ _ => Iff.rfl,fun i hi vis => ?_⟩
  rw [digit_add _ hx.1.1 (diff_bound hy hz),digit_add _ hy.1 hz.1,
    he i hi (by rwa [hz.2.2]),Nat.xor_self,Nat.xor_zero]

theorem kept_closed (hx : Kept n j w s x) (hy : Kept n j w s y) (hz : Kept n j w s z) :
    Kept n j w s (x ^^^ (y ^^^ z)) := by
  have sh := shift_slice hy.1 hz.1 hx.1 le_rfl
  apply (kept_iff hx sh).mpr
  intro p hp eq
  have le := leader_add (leader hx sh hp eq) (leader_add (leader hy sh hp eq) (leader hz sh hp eq))
  rwa [cancel] at le

/-- Consecutive binary basis indices give the retained prefix symbols by an
affine map, with no collisions and no skipped member of the original image. -/
theorem retained_basis (ne : ∃ x, Kept n j w s x) :
    ∃ d f, BasisOrder (Kept n j w s) d f ∧
      (∀ x, Slice n j w s x → ∃ i < 2^d, part n j (f i) = part n j x) ∧
      (∀ i l, i < 2^d → l < 2^d → part n j (f i) = part n j (f l) → i = l) ∧
      (∀ i l, i < 2^d → l < 2^d → ∀ p, digit n p (f (i ^^^ l)) =
        digit n p (f 0) ^^^ (digit n p (f i) ^^^ digit n p (f l))) := by
  obtain ⟨d,f,h⟩ := basis_order (n := n) ne (fun _ h => h.1.1)
    (fun _ _ _ => kept_closed)
  have mem (i) (hi : i < 2^d) := (h.image (f i)).mpr ⟨i,hi,rfl⟩
  refine ⟨d,f,h,?_,?_,?_⟩
  · intro x hx
    obtain ⟨r,hr⟩ := ne
    let P := fun y => Slice n j w s y ∧ part n j y = part n j x
    have ex : ∃ y, P y := ⟨x,hx,rfl⟩
    obtain ⟨hy,ey⟩ := Nat.find_spec ex
    have ky := (kept_iff hr hy).mpr fun z hz ez => Nat.find_min' ex ⟨hz,ez.trans ey⟩
    obtain ⟨i,hi,e⟩ := (h.image _).mp ky
    exact ⟨i,hi,by rw [e,ey]⟩
  · intro i l hi hl eq
    exact h.strict.injOn hi hl (first_unique (mem i hi).2 (mem l hl).2 eq)
  · intro i l hi hl p
    have u := (mem i hi).1
    have v := (mem l hl).1
    rw [h.affine _ _ hi hl,digit_add _ (mem 0 (by positivity)).1.1 (diff_bound u v),
      digit_add _ u.1 v.1]

/-- At most `log₂ n + 1` source intervals, independently of the condition. -/
theorem width_bound (hx : x < n) : width n x ≤ bits n := by
  apply Nat.le_of_lt_succ
  apply (split_width hx _).mpr
  have b : n < 2^(bits n+1) := Nat.lt_pow_succ_log_self (by decide) n
  rw [Nat.div_eq_of_lt b,Nat.div_eq_of_lt (hx.trans b)]

/-- Each nonempty original piece is covered by one surviving piece. This
uses one fixed interval and one fixed condition for its *entire* image. -/
theorem piece_cover (hx : Slice n j w s x) :
    ∃ (u : ℕ) (t : Fin 32), w ≤ u ∧ u ≤ bits n ∧ (u = w → t.val ≤ s.val) ∧
      ∀ y, Slice n j w s y → ∃ z, Kept n j u t z ∧ part n j z = part n j y := by
  obtain ⟨r,hr,eq⟩ := first_exists j hx.1
  have hp := (hr.2 x hx.1 eq.symm).1
  have le := priority_width hr.1 hx.1 hp
  rw [hx.2.1] at le
  have keep : Kept n j (width n r) (symbol n j r) r := ⟨⟨hr.1,rfl,rfl⟩,hr⟩
  refine ⟨width n r,symbol n j r,le,width_bound hr.1,?_,?_⟩
  · intro e
    unfold priority at hp
    rw [e,hx.2.1,hx.2.2] at hp
    omega
  · intro y hy
    obtain ⟨v,ev⟩ := overlap_transfer hx hy keep.1 le eq
    obtain ⟨d,f,h,full,_⟩ := retained_basis (show ∃ z, Kept n j (width n r) (symbol n j r) z from
      ⟨r,keep⟩)
    obtain ⟨i,hi,ei⟩ := full _ v
    exact ⟨f i,(h.image _).mpr ⟨i,hi,rfl⟩,ei.trans ev⟩

theorem piece_disjoint {u : ℕ} {t : Fin 32} (hx : Kept n j w s x)
    (hy : Kept n j u t y) (ne : (w,s) ≠ (u,t)) : part n j x ≠ part n j y := by
  intro eq
  have e := first_unique hx.2 hy.2 eq
  subst y
  exact ne (Prod.ext (hx.1.2.1.symm.trans hy.1.2.1) (hx.1.2.2.symm.trans hy.1.2.2))

#check piece_cover
#check piece_disjoint
#print axioms piece_cover
#print axioms piece_disjoint

#check overlap_transfer
#check kept_iff
#check retained_basis
#print axioms overlap_transfer
#print axioms kept_iff
#print axioms retained_basis

#check basis_order
#check interval
#check part_ext
#print axioms basis_order
#print axioms interval
#print axioms part_ext

end Multi.PrismWriter.DictionaryOrder
