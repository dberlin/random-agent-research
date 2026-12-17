module
public import Circuits
@[expose] public section

noncomputable section
namespace Public
variable {C : CircuitSAT} (F : Solver C) (c : ℕ)

abbrev Rows (n : ℕ) := Table F (tapes c n) n

def body : Arr (ProdTy Pair (ProdTy Strings (Rows F c))) Bit := fun n z =>
  (C.V n z.1 && fits z.2.1 z.1) && misses F z.1.1 z.2.2

def blockSize (n : ℕ) := 4*n+20+F.b n+tapes c n+F.clock n

theorem blockPoly : Poly (blockSize F c) :=
  (((((Poly.const 4).mul .size).add (.const 20)).add F.polynomial).add (Poly.tape c)).add F.time

structure Image extends Capacity (blockSize F c)

def image : Image F c := ⟨Classical.choice (blockPoly F c).capacity⟩

namespace Image
open Public.Stream
variable {F c} (E : Image F c)

def jobs : Arr (ProdTy Strings (Rows F c)) Tasks := fun n args =>
  Binary.bundle n args.1 (F.code n) args.2

theorem caps (n) (z : ProdTy Strings (Rows F c) n) :
    (jobs n z).length ≤ blockSize F c n ∧ ∀ j ∈ jobs n z, Job.ok (blockSize F c n) j := by
  have h : (F.code n).length ≤ F.clock n := F.printer.length _ _
  exact Binary.bundle_ok _ _ _ (by unfold blockSize; omega)

def emit (n) (p : Prefix) (r : Rows F c n) : Word (n^E.a) :=
  Binary.emit _ (2*n) (p.take (2*n)) (compile (jobs n (p,r)))

def pack (n) (z : Pair n) : Word (n^E.a) := readWord _ (bits z)

def decode (n) (w : Word (n^E.a)) : Pair n :=
  (readWord n (slice w 0 n),readWord n (slice w n n))

theorem packing : Circuit (X := Pair) (Y := fun n => Word (n^E.a)) E.pack := .pack (.pow .size _)
theorem reading : Circuit (X := fun n => Word (n^E.a)) (Y := Pair) E.decode := .unpack (.pow .size _)

theorem encoder : Circuit (X := ProdTy Strings (Rows F c)) (Y := fun n => Word (n^E.a))
    (fun n z => E.emit n z.1 z.2) := by
  have j : Circuit (jobs (F := F) (c := c)) :=
    (Circuit.assemble (Poly.tape c) F.polynomial).comp
      (.pair .fst (.pair (.print F.printer F.time) .snd))
  exact (Circuit.write (.pow .size E.a) ((Poly.const 2).mul .size)).comp
    (.pair .fst (j.render (blockPoly F c) caps))

theorem room2 (n) (h : E.start ≤ n) : 2*n ≤ Binary.slots (n^E.a) := by
  have k := (E.room n h).2; unfold blockSize at k; omega

theorem size (n) (h : E.start ≤ n) : 2*n ≤ n^E.a := by
  have k := E.room2 n h; unfold Binary.slots at k; omega

theorem visible (n) (h : E.start ≤ n) (p : Prefix) (hp : p.length ≤ 2*n) (r : Rows F c n) :
    C.header _ (E.emit n p r) = p := by
  rw [emit,List.take_of_length_le hp]
  exact Binary.header_emit _ _ (hp.trans (E.room2 n h))

theorem read_of_slice (n m) (w : Word m) (a i) (hi : i < n) :
    bitAt (readWord n (slice w a n)) i = bitAt w (a+i) := by
  rw [bitAt_of_lt _ _ hi,readWord]
  have e : i < (slice w a n).length := by simpa [slice] using hi
  simp [List.getElem?_eq_getElem e,slice_get]

theorem bits_decode (n) (hs : E.start ≤ n) (w : Word (n^E.a)) :
    bits (E.decode n w) = (List.ofFn w).take (2*n) := by
  have room := E.size n hs
  have e (a) : List.ofFn (readWord n (slice w a n)) = slice w a n := by
    rw [zeroPad (by simp [slice])]; simp [slice]
  unfold bits decode; dsimp only; rw [e,e]
  apply List.ext_getElem (by simp [slice,two_mul]; omega)
  intro i hi hi'
  have l : i < n^E.a := by simp at hi'; omega
  have t : ((List.ofFn w).take (2*n))[i] = bitAt w i := by
    rw [bitAt_of_lt _ _ l]; simp
  by_cases k : i < n
  · rw [List.getElem_append_left (by simpa [slice] using k),slice_get,zero_add]; exact t.symm
  · rw [List.getElem_append_right (by simp [slice]; omega),slice_get,
      show n + (i - (slice w 0 n).length) = i by simp [slice]; omega]
    exact t.symm

theorem roundtrip (n) (hs : E.start ≤ n) (z : Pair n) : E.decode n (E.pack n z) = z := by
  have e := E.bits_decode n hs (E.pack n z)
  have len : (bits z).length = 2*n := by simp [bits,two_mul]
  rw [pack,zeroPad (by rw [len]; exact E.size n hs),List.take_left' len] at e
  rw [pack,← split_bits_pair (E.decode n _),e,split_bits_pair]

theorem semantics (n) (hs : E.start ≤ n) (p : Prefix) (hp : p.length ≤ 2*n)
    (r : Rows F c n) (w : Word (n^E.a)) :
    C.V _ (E.emit n p r,w) = true ↔ E.pack n (E.decode n w) = w ∧
      body F c n (E.decode n w,p,r) = true := by
  obtain ⟨h2,hc⟩ := E.room n hs
  obtain ⟨l,hj⟩ := caps n (p,r)
  have bound := (compile_length l hj).trans (show codeLimit (blockSize F c n) ≤ Binary.slots (n^E.a) by omega)
  have v := Binary.emitted (pow_pos (by omega : 0 < n) E.a) (E.room2 n hs)
    (p.take (2*n)) _ hj bound w
  have e := Binary.bundle_spec p (F.code n) r (by omega) hp (E.size n hs) w
    (E.decode n w).1 (E.decode n w).2
    (fun i hi => by simpa [decode] using (read_of_slice n _ w 0 i hi).symm)
    (fun i hi => (read_of_slice n _ w n i hi).symm)
  simp only [F.accepts] at e
  unfold CircuitSAT.V emit; dsimp only
  rw [v,pack,E.bits_decode n hs]
  rw [jobs,e]
  simp [body,CircuitSAT.V,fits,E.bits_decode n hs,List.take_take,min_eq_left hp,misses]

#print axioms semantics
end Image

abbrev degree := (image F c).a
abbrev q (n : ℕ) := n^degree F c

variable {n : ℕ}

def paper (p : Prefix) (r : Rows F c n) : Word (q F c n) := (image F c).emit n p r

def source (n : ℕ) (p : Prefix) (r : Rows F c n) : Law (Option (Pair n)) :=
  if p.length ≤ 2*n then (F.play _ (paper F c p r)).map
    (fun w => w.map fun v => (image F c).decode n v.val) else Law.pure none

def draw (n : ℕ) (p : Prefix) := (coinLaw _).bind (source F c n p)

def instanceOf (w : Option (Pair n)) : Word n := (w.map Prod.fst).getD (C.dummy n ())

def record (p : Prefix) (w : Option (Pair n)) : Reply where
  ok := w.isSome
  bit := (w.map (nextBit p)).getD false
  s := F.rate (instanceOf (C := C) w)
  lo := chance0 _ _
  hi := chance1 _ _

def responses (n : ℕ) (p : Prefix) := (draw F c n p).map (record F p)

theorem source_value (p : Prefix) (hp : p.length ≤ 2*n) (r : Rows F c n) :
    success (source F c n p r) = F.rate (paper F c p r) := by
  rw [source, ite_eq_left hp]
  change (F.play _ _).avg _ = (F.play _ _).avg _
  apply Law.congr; intro w; cases w <;> rfl

theorem source_rule {p : Prefix} (hs : (image F c).start ≤ n) (r : Rows F c n)
    {f g : Option (Pair n) → ℚ} (h0 : f none ≤ g none)
    (h : ∀ z, C.V n z → fits p z → misses F z.1 r → f (some z) ≤ g (some z)) :
    (source F c n p r).avg f ≤ (source F c n p r).avg g := by
  unfold source; split
  · rename_i hp
    apply (F.play _ _).mono; intro w
    cases w with
    | none => exact h0
    | some v =>
      have hv := ((image F c).semantics n hs p hp r v.val).mp v.property
      simp only [body,Bool.and_eq_true] at hv
      exact h _ hv.2.1.1 hv.2.1.2 hv.2.2
  · exact h0

theorem union_bound (hs : (image F c).start ≤ n) (hn : 0 < n) (p : Prefix) :
    (responses F c n p).avg (accident (cap c n)) ≤ (1/16:ℚ)^n := by
  let d := cap c n
  let bad := fun (r : Rows F c n) (x : Word n) => if d < F.rate x then ind (misses F x r) else 0
  have pos (r) (x) : 0 ≤ bad r x := by unfold bad; split; exact ind0 _; exact le_rfl
  have a : (responses F c n p).avg (accident d) ≤ (coinLaw (Rows F c n)).avg
      (fun r => ∑ x, bad r x) := by
    apply (coinLaw (Rows F c n)).mono; intro r
    rw [← (source F c n p r).const (∑ x, bad r x)]
    apply source_rule F c hs r
    · have := Finset.sum_nonneg (s := Finset.univ) (fun x _ => pos r x)
      simpa [Law.pure,accident,hit,record] using this
    · intro z _ _ h
      apply le_trans _ (Finset.single_le_sum (f := bad r) (fun x _ => pos r x) (Finset.mem_univ z.1))
      simp [accident,record,instanceOf,bad,Law.pure,h,hit,ind]
  have hd := Menu.cap_pos c n hn
  have hd1 : d ≤ 1 := (cap_small c hn).trans (by norm_num)
  rw [Law.sum] at a
  have b (x : Word n) : (coinLaw (Rows F c n)).avg (fun r => bad r x) ≤ (1-d)^tapes c n := by
    by_cases hx : d < F.rate x
    · simp only [bad,hx,ite_true]
      exact (F.missProb x _).le.trans (suppress hx.le (chance1 _ _) _)
    · simp only [bad,hx,ite_false,Law.const]; exact pow_nonneg (sub_nonneg.mpr hd1) _
  have h := a.trans (Finset.sum_le_sum (fun x _ => b x))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] at h
  rw [show tapes c n = 4*n^c*(5*n) by unfold tapes; ring] at h
  exact h.trans (table_bound hd.le hd1 (by unfold cap; push_cast; field_simp; norm_num) n)

def keep (p : Prefix) (a : Probe) (w : Option (Pair n)) : Bool :=
  w.isSome && match branch a with
    | none => true
    | some b => decide ((w.map (nextBit (origin p a))).getD false = b)

theorem mask_eq (p : Prefix) (a : Probe) (w : Option (Pair n)) :
    mask (branch a) (record F (origin p a) w) = ind (keep p a w) := by
  unfold keep; cases h : branch a <;> cases w <;> simp [mask,record,ind,hit]

def transient (p : Prefix) (a : Probe) (r : Rows F c n) (w : Option (Pair n)) :=
  keep p a w && misses F (instanceOf (C := C) w) r

def target (p : Prefix) (a : Probe) (r : Rows F c n) :
    Target ((responses F c n (origin p a)).avg (mask (branch a))) where
  score := ⟨success (source F c n (dest p a) r),
    chance (draw F c n (origin p a)) (transient F c p a r),
    chance0 _ _,chance1 _ _,chance0 _ _,chance1 _ _⟩
  subset := by
    change chance _ _ ≤ (draw F c n (origin p a)).avg (fun w => mask _ (record F _ w))
    apply Law.mono; intro w; rw [mask_eq]; unfold transient; rw [ind_and]
    exact mul_le_of_le_one_right (ind0 _) (ind1 _)

def comparison (n : ℕ) (p : Prefix) (a : Probe) :
    Edge (responses F c n (origin p a)) (branch a) (tapes c n)
      (value (responses F c n (dest p a))) where
  fresh := (coinLaw (Rows F c n)).map (target F c p a)
  marginal := rfl
  independent := by
    let D := draw F c n (origin p a)
    let R := coinLaw (Rows F c n)
    change D.avg (fun w => mask _ (record F _ w) * (1 - (record F _ w).s)^_) =
      R.avg (fun r => D.avg (fun w => ind (transient F c p a r w)))
    rw [R.swap D]; apply D.congr; intro w
    simp only [mask_eq,transient,ind_and,Law.scale]
    exact congrArg (ind (keep p a w) * ·) (F.missProb _ _).symm

def playBit (n : ℕ) (p : Prefix) : Law Bool :=
  test (draw F c n (false::p)) Option.isSome (walkTrials c (degree F c) n)
    (3*cap c (q F c n)/8)

def leafWord (n : ℕ) (p : Prefix) := (splitPair n p).1

def leafTry (n : ℕ) (x : Word n) : Law (Answer C x) :=
  (walk (playBit F c n) (2*n)).map (fun p => verified x (splitPair n p).2)

def score {n} (x : Word n) (H : Law (Answer C x)) : Score :=
  ⟨F.rate x,success H,chance0 _ _,chance1 _ _,chance0 _ _,chance1 _ _⟩

def leafScore (n : ℕ) (p : Prefix) := score F (leafWord n p) (leafTry F c n (leafWord n p))

def Good (n : ℕ) := (image F c).start ≤ n ∧ 2 ≤ n ∧
  (tapes c n:ℚ)*(1/16:ℚ)^n ≤ γ c (degree F c) n/8

theorem eventually_good : ∀ᶠ n in Filter.atTop, Good F c n := by
  filter_upwards [Filter.eventually_ge_atTop (image F c).start,Filter.eventually_ge_atTop 2,
    eventual_tail c (degree F c)] with n h g k using ⟨h,g,k⟩

def stage (n : ℕ) (h : Good F c n) : Stage where
  k := tapes c n
  depth := 2*n
  d := cap c n
  e := cap c (q F c n)
  γ := γ c (degree F c) n
  err := ε n
  width := 4*n
  k1 := by exact_mod_cast tapes_pos c (lt_of_lt_of_le (by decide : 0 < 2) h.2.1)
  γ0 := γ_pos _ _ (lt_of_lt_of_le (by decide : 0 < 2) h.2.1)
  small := γ_small _ _ (lt_of_lt_of_le (by decide : 0 < 2) h.2.1)
  err0 := by unfold ε; positivity
  accumulated := ε_depth (lt_of_lt_of_le (by decide : 0 < 2) h.2.1)
  reply := responses F c n
  tail p := (mul_le_mul_of_nonneg_left (union_bound F c h.1 (by have := h.2.1; omega) p)
    (Nat.cast_nonneg _)).trans h.2.2
  edge := comparison F c n
  choose := playBit F c n
  high p hp := by
    have hn : 0 < n := by have := h.2.1; omega
    have pr := precision c (degree F c) hn
    unfold playBit; rw [test_eq]
    exact Bias.walk_high _ (Menu.cap_pos _ _ (Nat.pow_pos hn)) pr.1 pr.2 hp
  low p hp := by
    have hn : 0 < n := by have := h.2.1; omega
    have pr := precision c (degree F c) hn
    unfold playBit; rw [test_eq]
    exact Bias.walk_low _ (Menu.cap_pos _ _ (Nat.pow_pos hn)) pr.1 pr.2
      (hp.le.trans (γ_small _ _ hn))
  clock := depthClock n
  width0 := by have : 0 < n := by have := h.2.1; omega
               positivity
  cover := depth_cover (by have := h.2.1; omega)
  leaf := leafScore F c n
  valid p := C.V n (splitPair n p)
  sound p hp hv := by
    by_contra no
    apply hv.not_ge
    rw [← (responses F c n p).const 0]
    apply (coinLaw (Rows F c n)).mono; intro r
    apply source_rule F c h.1 r
    · exact le_rfl
    · intro z hz hf _; rw [fits_full hp hf] at no; exact (no hz).elim
  fixed p hp hd := by
    apply (coinLaw (Rows F c n)).mono; intro r
    apply source_rule F c h.1 r
    · simp [Law.pure,hit,record,accident]
    · intro z _ hf _
      have h' : cap c n < F.rate (splitPair n p).1 := hd
      rw [fits_full hp hf] at h'
      simp [Law.pure,hit,record,accident,instanceOf,h']
  recover p _ hv := by
    apply (walk (playBit F c n) (2*n)).mono; intro z
    change _ ≤ ind (verified (C := C) (leafWord n p) (splitPair n z).2).isSome
    rw [verified_some]; by_cases hz : z = p
    · simp [hz,leafWord,ind,hv]
    · simp only [hz,ite_false]; exact ind0 _

#print axioms stage
end Public
