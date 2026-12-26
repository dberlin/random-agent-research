module

public import PrismReversal
public import LabelOrder
public import MonotoneLookup
public import PermuteSelector

@[expose] public section
noncomputable section
namespace Multi.Reference
open Finset Classical Lookup Clone OrderReversal Prism

local instance (priority := high) tableEq (D : Type) : DecidableEq (Table D) :=
  inferInstanceAs (DecidableEq (Bool → Finset D → Prop))

variable {D : Type} {n a N m l w k s t o : ℕ}

private abbrev W (D : Type) (m : ℕ) := D ⊕ Addr m
private def row [Fintype D] (u : Finset (W D m)) : Finset D :=
  univ.filter fun x => Sum.inl x ∈ u
private def hit (m o i : ℕ) : Table (W D m) :=
  matchBits Sum.inr (binaryCode _ (o+i))

/-- Correctness restricted to one consecutive run of addresses. The guard and every
    data bit are still arbitrary; `closeRun` below enforces zero outside the run. -/
private def Reads [Fintype D] (m o : ℕ) (f : Fin l → Table D) (s : ℕ) :=
  ∃ g : Table (W D m), Cost g s ∧ ∀ i b u, hit m o i.val b u → (g b u ↔ f i b (row u))

private theorem combine {X : Type} {f g h : Table X} (a : Cost f s) (b : Cost g t)
    (step : ∀ {U}, Has U f → Has U g → Step U h) : Cost h (s+t+1) := by
  obtain ⟨p,hp,np,ap⟩ := a
  obtain ⟨q,hq,nq,aq⟩ := b
  exact ⟨h :: (p ++ q), .cons (concatenate hp hq) (step (ap.mono (by simp)) (aq.mono (by simp))),
    by rw [List.length_cons,List.length_append]; omega, .inr (by simp)⟩

private theorem invert {X : Type} {f : Table X} (a : Cost f s) : Cost (neg f) (s+1) := by
  obtain ⟨p,hp,np,ap⟩ := a
  exact ⟨_ :: p,.cons hp (.inv ap),Nat.succ_le_succ np,.inr (by simp)⟩

section
variable [Fintype D] {f g : Fin l → Table D}

private theorem Reads.change (a : Reads m o f s) (le : s ≤ t)
    (eq : ∀ i b u, f i b u ↔ g i b u) : Reads m o g t := by
  obtain ⟨h,⟨p,hp,np,ah⟩,e⟩ := a
  exact ⟨h,⟨p,hp,np.trans le,ah⟩,fun i b u hu => (e i b u hu).trans (eq i b _)⟩

private theorem Reads.and (a : Reads m o f s) (b : Reads m o g t) :
    Reads m o (fun i => both (f i) (g i)) (s+t+1) := by
  obtain ⟨x,hx,ex⟩ := a
  obtain ⟨y,hy,ey⟩ := b
  exact ⟨both x y,combine hx hy Step.conj,fun i b u hu => and_congr (ex i b u hu) (ey i b u hu)⟩

private theorem Reads.not (a : Reads m o f s) : Reads m o (fun i => neg (f i)) (s+1) := by
  obtain ⟨x,hx,ex⟩ := a
  exact ⟨neg x,invert hx,fun i b u hu => not_congr (ex i b u hu)⟩

private theorem constRead (P : Prop) : Reads m o (fun _ : Fin l => fun _ (_ : Finset D) => P) 2 := by
  have h : Cost (guard (W D m)) 0 := ⟨[],.nil,le_rfl,.inl (.inl rfl)⟩
  by_cases hp : P
  · exact ⟨_,combine h (invert h) Step.disj,fun _ _ _ _ => by simp [either,neg,hp,or_not]⟩
  · exact ⟨_,combine h (invert h) Step.conj,fun _ _ _ _ => by simp [both,neg,hp]⟩

private theorem allRead {I : Type} (A : Finset I) (p : I → Fin l → Table D)
    (h : ∀ i ∈ A, Reads m o (p i) s) :
    Reads m o (fun j b u => ∀ i ∈ A, p i j b u) (2 + A.card*(s+1)) := by
  induction A using Finset.induction_on with
  | empty => exact (constRead True).change (by simp) (by simp)
  | @insert i A hi ih =>
    exact ((h i (mem_insert_self ..)).and (ih fun j hj => h j (mem_insert_of_mem hj))).change
      (by rw [card_insert_of_notMem hi,Nat.succ_mul]; omega) (by simp [both])

private theorem dataRead (x : D) : Reads m o (fun _ : Fin l => fun _ u => x ∈ u) 0 :=
  ⟨mono {Sum.inl x},⟨[],.nil,le_rfl,.inl (.inr ⟨_,rfl⟩)⟩,fun _ _ _ _ => by simp [mono,row]⟩

private theorem bitRead (j : Addr m) :
    Reads m 0 (fun i : Fin m => fun _ (_ : Finset D) => i.val.testBit j.val = true) 0 := by
  refine ⟨mono {Sum.inr j},⟨[],.nil,le_rfl,.inl (.inr ⟨_,rfl⟩)⟩,?_⟩
  intro i b u h
  simpa [mono,binaryCode] using h j (mem_univ _)

/-- Four gates, reusing the previous accumulator instead of copying its circuit. -/
private theorem toggle {p q : Fin l → Bool}
    (a : Reads m o (fun i _ (_ : Finset D) => p i = true) s)
    (b : Reads m o (fun i _ (_ : Finset D) => q i = true) 0) :
    Reads m o (fun i _ (_ : Finset D) => (p i ^^ q i) = true) (s+4) := by
  obtain ⟨x,⟨r,hr,nr,hx⟩,ex⟩ := a
  obtain ⟨y,⟨z,hz,nz,hy⟩,ey⟩ := b
  have h₁ : Program (both x y :: (r ++ z)) := .cons (concatenate hr hz)
    (.conj (hx.mono (by simp)) (hy.mono (by simp)))
  have h₂ := Program.cons h₁ (Step.inv (f := both x y) (.inr (by simp)))
  have h₃ := Program.cons h₂ (Step.disj (hx.mono (by intro z h; simp [h]))
    (hy.mono (by intro z h; simp [h])))
  refine ⟨both (either x y) (neg (both x y)),⟨both (either x y) (neg (both x y)) :: _,.cons h₃ (.conj (.inr (by simp))
    (.inr (by simp))),by simp only [List.length_cons,List.length_append]; omega,.inr (by simp)⟩,?_⟩
  intro i b u hu
  simp only [both,either,neg,ex i b u hu,ey i b u hu]
  cases p i <;> cases q i <;> simp

private theorem lowStep (x j : ℕ) : x % 2^(j+1) =
    x % 2^j ^^^ (if x.testBit j then 2^j else 0) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow,Nat.testBit_xor,Nat.testBit_mod_two_pow]
  rcases lt_trichotomy i j with h | rfl | h
  · split <;> simp [h,h.ne',Nat.lt_succ_of_lt h]
  · cases x.testBit i <;> simp
  · split <;> simp [h.ne,not_lt.mpr h.le,show ¬ i < j+1 by omega]

private theorem linearRead {d : ℕ} (F : ℕ → ℕ)
    (lin : ∀ x y, x < 2^d → y < 2^d → F (x ^^^ y) = F x ^^^ F y)
    (bound : N ≤ 2^d) (r : ℕ) :
    Reads N 0 (fun i : Fin N => fun _ (_ : Finset D) => (F i.val).testBit r = true)
      (2 + 4 * Nat.clog 2 N) := by
  suffices h : ∀ j ≤ Nat.clog 2 N, Reads N 0
      (fun i : Fin N => fun _ (_ : Finset D) => (F (i.val % 2^j)).testBit r = true) (2+4*j) by
    exact (h _ le_rfl).change le_rfl fun i _ _ => by
      rw [Nat.mod_eq_of_lt (i.isLt.trans_le (Nat.le_pow_clog (by decide) N))]
  intro j hj
  induction j with
  | zero => exact (constRead ((F 0).testBit r = true)).change (by simp) (by simp [Nat.mod_one])
  | succ j ih =>
    have jd : j < d := hj.trans (Nat.clog_le_of_le_pow bound)
    have lt : 2^j < 2^d := Nat.pow_lt_pow_right (by decide) jd
    have eq (i : Fin N) : (F (i.val % 2^(j+1))).testBit r =
        ((F (i.val % 2^j)).testBit r ^^ (i.val.testBit j && (F (2^j)).testBit r)) := by
      rw [lowStep]
      cases h : i.val.testBit j
      · simp
      · simp [lin _ _ ((Nat.mod_lt _ (by positivity)).trans lt) lt,Nat.testBit_xor]
    have prev := ih (by omega)
    cases e : (F (2^j)).testBit r with
    | false => exact prev.change (by omega) (fun i _ _ => by simp [eq,e])
    | true => exact (toggle prev (bitRead ⟨j,hj⟩)).change (by omega) (fun i _ _ => by simp [eq,e])
end

private def decodeCost (N : ℕ) := 2 + (128 * (Nat.log 2 N + 1)) * (5*(4*Nat.clog 2 N+4)+6)

/-- Read an actual label in *rank* order, optionally projecting to any fixed mask. -/
private theorem labelRead (N : ℕ) (A : Finset (CodeBit N)) :
    Reads N 0 (fun i : Fin N => mono (code N i.rev ∩ A)) (decodeCost N) := by
  let L := Nat.log 2 N + 1
  let hN := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le
  let w := Greedy.build L N hN
  obtain ⟨d,_,F,hs,h⟩ := Lexicode.build_linear L
  obtain ⟨bound,eq⟩ := h N hN
  have symbol (x : CodeBit N) : Reads N 0 (fun i : Fin N => fun _ (_ : Finset (CodeBit N)) =>
      x ∈ code N i.rev) (2 + 5*(4*Nat.clog 2 N+4)) := by
    let p (j : Fin 5) (i : Fin N) : Table (CodeBit N) := fun _ _ =>
      (F i.val).testBit (j.val+5*x.1.val) = x.2.val.testBit j.val
    have bits (j : Fin 5) (_ : j ∈ (univ : Finset (Fin 5))) :
        Reads N 0 (p j) (4*Nat.clog 2 N+3) := by
      have hb := linearRead (D := CodeBit N) F hs.linear bound (j.val+5*x.1.val)
      cases e : x.2.val.testBit j.val
      · exact hb.not.change (by omega) (by simp [neg,p,e])
      · exact hb.change (by omega) (by simp [p,e])
    apply (allRead univ p bits).change (by simp)
    intro i b u
    have val : F i.val / 2^(5*x.1.val) % 2^5 = (w i.rev x.1).val := by
      have he := eq i.rev
      rw [Fin.val_rev,show N-1-(N-(i.val+1)) = i.val by omega] at he
      rw [pow_mul 2 5 x.1.val,← he]
      exact congrArg (fun z : Greedy.Word L => (z x.1).val)
        (finFunctionFinEquiv.symm_apply_apply (w i.rev))
    have digit (j : Fin 5) : (F i.val).testBit (j.val+5*x.1.val) =
        (w i.rev x.1).val.testBit j.val := by
      rw [← val,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow,decide_eq_true j.isLt,Bool.true_and]
    change (∀ j ∈ (univ : Finset (Fin 5)), p j i b u) ↔ x ∈ univ.filter (fun z => z.2 = w i.rev z.1)
    simp only [p,digit,mem_filter,mem_univ,true_and,forall_const]
    constructor
    · intro h
      exact Fin.ext (binaryCode_inj (w := 5) x.2.isLt (w i.rev x.1).isLt (by ext j; simp [binaryCode,h j]))
    · intro he j; rw [he]
  let p (x : CodeBit N) (i : Fin N) : Table (CodeBit N) := fun _ u => x ∈ code N i.rev → x ∈ u
  have step (x : CodeBit N) (_ : x ∈ A) : Reads N 0 (p x) (5*(4*Nat.clog 2 N+4)+5) :=
    ((symbol x).and (dataRead x).not).not.change (by omega) (by simp [p,both,neg])
  exact (allRead A p step).change (by
    unfold decodeCost; apply Nat.add_le_add_left; apply Nat.mul_le_mul_right
    simpa only [card_codeBit] using card_le_univ A) (by
      intro i b u; simp only [p,mono,Finset.subset_iff,mem_inter]; grind)

/-- One unit absorbs one padded monotone lookup, or the overhead of a full
    lookup. The scale is `2^k ≤ n < 2^(k+1)`, even for the enlarged graph. -/
def unitCost (k : ℕ) := 1000000 * Nat.clog 2 k * 2^k / k

private structure Scale (k m N : ℕ) : Prop where
  large : 4096 ≤ k
  batch : 12 * Nat.clog 2 k ≤ k
  mBound : m ≤ 4096 * 2^k
  nBound : N ≤ 4096 * 2^k
  pos : 2 ≤ N

private theorem widthBound (h : m ≤ 4096*2^k) : Nat.clog 2 m ≤ k+12 := by
  apply Nat.clog_le_of_le_pow
  rw [pow_add,Nat.mul_comm]; exact h

private theorem smallCost (hk : 4096 ≤ k) (hj : 12 * Nat.clog 2 k ≤ k) :
    100000*k^2 ≤ unitCost k := by
  have h : k^3 ≤ 2^k := calc
    _ ≤ (2^Nat.clog 2 k)^3 := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) k) _
    _ ≤ _ := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have h1 : 1 ≤ Nat.clog 2 k := Nat.clog_pos (by decide) (by omega)
  apply (Nat.le_div_iff_mul_le (by omega : 0 < k)).mpr
  rw [Nat.mul_assoc,← pow_succ]
  exact Nat.mul_le_mul (by omega) h

private theorem Scale.bounds (h : Scale k m N) :
    decodeCost N ≤ unitCost k ∧ 2 * Nat.clog 2 m + 10 ≤ unitCost k ∧
    monotoneBudget k m N ≤ unitCost k := by
  have hk := h.large
  have hj := h.batch
  have hN := h.pos
  have hm := widthBound h.mBound
  have hn := widthBound h.nBound
  have hl : Nat.log 2 N < k+13 := Nat.log_lt_of_lt_pow (by omega) (by
    have := h.nBound; rw [pow_add]; omega)
  have sm := smallCost hk hj
  refine ⟨le_trans ?_ sm,le_trans ?_ sm,?_⟩
  · unfold decodeCost
    have hx := Nat.mul_le_mul (show 128*(Nat.log 2 N+1) ≤ 256*k by omega)
      (show 5*(4*Nat.clog 2 N+4)+6 ≤ 50*k by omega)
    nlinarith only [hx,hk]
  · nlinarith only [hm,hk]
  · apply (Nat.le_div_iff_mul_le (by omega : 0 < k)).mpr
    rw [Nat.mul_comm]
    exact (monotone_rate (by omega) hk hj h.mBound h.nBound).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))

private theorem fullLookup {R X : Type} [Fintype R]
    (hk : 4096 ≤ k) (hj : 12*Nat.clog 2 k ≤ k) (hm : m ≤ 4096*2^k)
    (hr : Fintype.card R ≤ k+13) (pos : Addr m → X) (word : Fin m → R → Bool) :
    Fits (univ.image (binaryTable pos word)) (m + unitCost k) := by
  have he : 0 < batchWidth k := by unfold batchWidth; omega
  have rate := dyadic_rate (by omega) hk hj hm (show Fintype.card R ≤ k+4096 by omega)
  have cost : dyadicBudget k m (Fintype.card R) ≤ m + unitCost k := by
    rw [← Nat.sub_le_iff_le_add',unitCost,Nat.le_div_iff_mul_le (by omega : 0 < k),
      Nat.mul_comm,Nat.mul_sub_left_distrib]
    have hj1 : 1 ≤ Nat.clog 2 k := Nat.clog_pos (by decide) (by omega)
    have extra := Nat.mul_le_mul_right (2^k) hj1
    have h := Nat.mul_le_mul_left m hr
    rw [Nat.mul_add,Nat.mul_comm m k] at h
    rw [Nat.mul_assoc 1000000]
    rw [Nat.mul_assoc (48*4096+60)] at rate
    omega
  revert pos
  unfold Addr
  rw [← (address_rounding k m).1]
  intro pos
  obtain ⟨p,hp,np,all⟩ := binaryLookup pos word he
  exact ⟨p,hp,np.trans ((unpadded_le _ _ _ _ he).trans cost),all⟩

section
variable [Fintype D]

private theorem viaLookup {f : Fin N → Table D} (decode : Reads N 0 f s)
    (v : Fin l → Fin N) (pins : Addr N → Table (W D m))
    (lookup : Fits (univ.image pins) t)
    (spec : ∀ i b u, hit m o i.val b u → ∀ j, pins j b u ↔ (v i).val.testBit j.val = true) :
    Reads m o (fun i => f (v i)) (s+t) := by
  obtain ⟨g,⟨q,hq,nq,hg⟩,eg⟩ := decode
  obtain ⟨p,hp,np,all⟩ := lookup
  let τ (b : Bool) (u : Finset (W D m)) : Finset (W D N) :=
    univ.filter fun x => match x with
      | .inl a => Sum.inl a ∈ u
      | .inr j => pins j b u
  have inputs (x : W D N) : Has p.toFinset (fun b u => x ∈ τ b u) := by
    cases x with
    | inl a => exact .inl (.inr ⟨Sum.inl a,by funext b u; simp [τ,mono]⟩)
    | inr j =>
      have eq : (fun b u => Sum.inr j ∈ τ b u) = pins j := by funext b u; simp [τ]
      rw [eq]; exact all _ (mem_image_of_mem _ (mem_univ j))
  have cost : Fits {g} s := ⟨q,hq,nq,by intro a ha; rwa [mem_singleton.mp ha]⟩
  obtain ⟨r,hr,nr,ar,_⟩ := substitute τ hp inputs cost
  refine ⟨_,⟨r,hr,by omega,ar⟩,?_⟩
  intro i b u hu
  have bits : hit N 0 (v i).val b (τ b u) := by
    intro j _
    simpa [τ,binaryCode] using spec i b u hu j
  have data : row (τ b u) = row u := by ext; simp [row,τ]
  rw [eg _ _ _ bits,data]

/-- Pad both ends with constants, so a monotone table on an arbitrary consecutive
    subinterval is still monotone on the full common address domain. -/
private theorem orderedRead (h : Scale k m N) {f : Fin N → Table D} (decode : Reads N 0 f s)
    (v : Fin l → Fin N) (hv : Monotone v) (lim : o+l ≤ m) :
    Reads m o (fun i => f (v i)) (s+unitCost k) := by
  let g (i : Fin m) : Fin N :=
    if h₁ : i.val < o then ⟨0,by have := h.pos; omega⟩
    else if h₂ : i.val-o < l then v ⟨i.val-o,h₂⟩ else ⟨N-1,by have := h.pos; omega⟩
  have mono : Monotone g := by
    intro i j hij
    have le : i.val ≤ j.val := hij
    unfold g
    split_ifs <;> first | exact hv (Fin.mk_le_mk.mpr (Nat.sub_le_sub_right le _))
                          | simp only [Fin.le_def]; omega
  have he : 0 < batchWidth k := by have := h.large; have := h.batch; unfold batchWidth; omega
  obtain ⟨p,hp,np,all⟩ := monotoneLookup (Sum.inr : Addr m → W D m) g mono he
  apply viaLookup decode v _ (t := unitCost k) ⟨p,hp,np.trans h.bounds.2.2,all⟩
  intro i b u hu j
  let a : Fin m := ⟨o+i.val,by omega⟩
  have eq : g a = v i := by
    simp only [g,a,not_lt.mpr (Nat.le_add_right o i.val),dite_false,Nat.add_sub_cancel_left,
      i.isLt,dite_true,Fin.eta]
  rw [binaryTable_at _ _ _ (Nat.le_pow_clog (by decide) m) a hu,eq]

private theorem directRead (h : Scale k m N) {f : Fin N → Table D} (decode : Reads N 0 f s)
    (v : Fin l → Fin N) (lim : l ≤ m) :
    Reads m 0 (fun i => f (v i)) (s+(l+unitCost k)) := by
  let pos (j : Addr l) : W D m := Sum.inr (Fin.castLE (Nat.clog_mono_right 2 lim) j)
  have hr : Fintype.card (Addr N) ≤ k+13 := by
    rw [Fintype.card_fin]; have := widthBound h.nBound; omega
  let word := fun i (j : Addr N) => (v i).val.testBit j.val
  apply viaLookup decode v _ (fullLookup h.large h.batch (lim.trans h.mBound) hr pos word)
  intro i b u hu j
  apply binaryTable_at pos word j (Nat.le_pow_clog (by decide) l) i
  intro r _
  simpa [pos,binaryCode] using hu (Fin.castLE (Nat.clog_mono_right 2 lim) r) (mem_univ _)

private def run (m o : ℕ) (f : Fin l → Table D) : Table (W D m) :=
  fun b u => ∃ i, hit m o i.val b u ∧ f i b (row u)

private theorem closeRun {f : Fin l → Table D} (a : Reads m o f s) (lim : o+l ≤ m) :
    Cost (run m o f) (s + (2*Nat.clog 2 m+7)) := by
  obtain ⟨g,hg,eg⟩ := a
  obtain ⟨x,hx,ex⟩ := binaryThreshold (Sum.inr : Addr m → W D m) o
  obtain ⟨y,hy,ey⟩ := binaryThreshold (Sum.inr : Addr m → W D m) (o+l)
  have eq : run m o f = both g (both x (neg y)) := by
    funext b u
    apply propext
    constructor
    · rintro ⟨i,hi,hf⟩
      have lt : o+i.val < 2^Nat.clog 2 m := lt_of_lt_of_le (by omega) (Nat.le_pow_clog (by decide) m)
      exact ⟨(eg i b u hi).mpr hf,(ex _ lt b u hi).mpr (by omega),
        fun a => (show ¬o+l ≤ o+i.val by omega) ((ey _ lt b u hi).mp a)⟩
    · rintro ⟨hg,hx,hy⟩
      obtain ⟨n,hn,_⟩ := binaryAddress (Sum.inr : Addr m → W D m) b u
      have lo := (ex _ n.isLt b u hn).mp hx
      have up := mt (ey _ n.isLt b u hn).mpr hy
      let i : Fin l := ⟨n.val-o,by omega⟩
      have hi : hit m o i.val b u := by unfold hit i; simp only [Nat.add_sub_of_le lo]; exact hn
      exact ⟨i,hi,(eg _ _ _ hi).mp hg⟩
  rw [eq,show s+(2*Nat.clog 2 m+7) =
    s+((Nat.clog 2 m+2)+(Nat.clog 2 m+2+1)+1)+1 by omega]
  exact combine hg (combine hx (invert hy) Step.conj) Step.conj

private def Packed (m o : ℕ) (S : Finset (Table D)) (s : ℕ) :=
  ∃ (l : ℕ) (f : Fin l → Table D), l = S.card ∧ (∀ g, g ∈ S ↔ ∃ i, f i = g) ∧
    Cost (run m o f) s

private theorem Packed.weaken {S : Finset (Table D)} (h : Packed m o S s) (le : s ≤ t) :
    Packed m o S t := by
  obtain ⟨l,f,e,hf,p,hp,np,ap⟩ := h
  exact ⟨l,f,e,hf,p,hp,np.trans le,ap⟩

private theorem Packed.append {S T : Finset (Table D)} (h : Packed m o S s)
    (h' : Packed m (o+S.card) T t) (dis : Disjoint S T) : Packed m o (S ∪ T) (s+t+1) := by
  obtain ⟨_,f,rfl',hf,cf⟩ := h
  obtain ⟨_,g,eq,hg,cg⟩ := h'
  subst_vars
  refine ⟨_,Fin.append f g,(card_union_of_disjoint dis).symm,?_,?_⟩
  · intro x
    rw [mem_union,hf,hg]
    constructor
    · rintro (⟨i,rfl⟩|⟨j,rfl⟩)
      · exact ⟨_,Fin.append_left f g i⟩
      · exact ⟨_,Fin.append_right f g j⟩
    · rintro ⟨i,rfl⟩
      cases i using Fin.addCases with
      | left i => exact .inl ⟨i,(Fin.append_left f g i).symm⟩
      | right j => exact .inr ⟨j,(Fin.append_right f g j).symm⟩
  have e : run m o (Fin.append f g) = either (run m o f) (run m (o+S.card) g) := by
    funext b u
    apply propext
    constructor
    · rintro ⟨i,hi,hu⟩
      cases i using Fin.addCases with
      | left i => exact .inl ⟨i,hi,by rwa [Fin.append_left] at hu⟩
      | right j => exact .inr ⟨j,by simpa [hit,Nat.add_assoc] using hi,by rwa [Fin.append_right] at hu⟩
    · rintro (⟨i,hi,hu⟩|⟨j,hj,hu⟩)
      · exact ⟨i.castAdd T.card,hi,by rwa [Fin.append_left]⟩
      · exact ⟨j.natAdd S.card,by simpa [hit,Nat.add_assoc] using hj,by rwa [Fin.append_right]⟩
  rw [e]; exact combine cf cg Step.disj

/-- Any subfamily can be packed, so columns shared by many description lists
    (notably the prefixes) are charged and enumerated only once. -/
private def Easy (m : ℕ) (P : Table D → Prop) (s : ℕ) :=
  ∀ (S : Finset (Table D)), (∀ g ∈ S, P g) → ∀ o, o + S.card ≤ m → Packed m o S s

private theorem Easy.sub {P Q : Table D → Prop} (h : Easy m P s)
    (sub : ∀ g, Q g → P g) (le : s ≤ t) : Easy m Q t :=
  fun S hs o ho => (h S (fun g hg => sub g (hs g hg)) o ho).weaken le

private theorem Easy.or {P Q : Table D → Prop} (h : Easy m P s) (h' : Easy m Q t) :
    Easy m (fun g => P g ∨ Q g) (s+t+1) := by
  intro S hs o ho
  let A := S.filter P
  have sub : A ⊆ S := filter_subset _ _
  have c := card_le_card sub
  have e := card_sdiff_of_subset sub
  have ha := h A (fun g hg => (mem_filter.mp hg).2) o (by omega)
  have hb := h' (S \ A) (by
    intro g hg
    obtain ⟨hg,hn⟩ := mem_sdiff.mp hg
    exact (hs g hg).resolve_left fun hp => hn (mem_filter.mpr ⟨hg,hp⟩)) (o+A.card) (by omega)
  simpa only [union_sdiff_of_subset sub] using ha.append hb disjoint_sdiff_self_right

private theorem easyUnion {I : Type} (A : Finset I) (p : I → Table D → Prop)
    (h : ∀ i ∈ A, Easy m (p i) s) :
    Easy m (fun g => ∃ i ∈ A, p i g) (2+A.card*(s+1)) := by
  induction A using Finset.induction_on with
  | empty =>
    intro S hs o _
    have e : S = ∅ := eq_empty_iff_forall_notMem.mpr fun g hg => by simpa using hs g hg
    subst S
    have h0 : Cost (guard (W D m)) 0 := ⟨[],.nil,le_rfl,.inl (.inl rfl)⟩
    refine ⟨0,Fin.elim0,rfl,by simp,?_⟩
    convert combine h0 (invert h0) Step.conj using 1
    · funext b u; simp [run,both,neg]
    · simp
  | @insert i A hi ih =>
    exact ((h i (mem_insert_self ..)).or (ih fun j hj => h j (mem_insert_of_mem hj))).sub
      (by simp) (by rw [card_insert_of_notMem hi,Nat.succ_mul]; omega)

omit [Fintype D] in
/-- Stable sorting is not required; any order of equal keys is allowed. -/
private theorem rankOrder {I : Type} [LinearOrder I] (S : Finset (Table D)) (key : S → I) :
    ∃ e : Fin S.card → S, Function.Surjective e ∧ Monotone (key ∘ e) := by
  let le (x y : S) := decide (key x ≤ key y)
  let L := (univ : Finset S).toList.mergeSort le
  have len : L.length = S.card := by simp [L]
  have pairs : L.Pairwise (fun x y => le x y = true) :=
    List.pairwise_mergeSort (by simp only [le,decide_eq_true_eq]; exact fun _ _ _ => le_trans)
      (by simp only [le,Bool.or_eq_true,decide_eq_true_eq]; exact fun x y => le_total _ _) _
  refine ⟨fun i => L.get (i.cast len.symm),?_,?_⟩
  · intro x
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp (show x ∈ L by simp [L])
    exact ⟨i.cast len,hi⟩
  · intro i j hij
    rcases hij.eq_or_lt with rfl|lt
    · exact le_rfl
    · exact of_decide_eq_true (List.pairwise_iff_get.mp pairs (i.cast len.symm) (j.cast len.symm) lt)

private theorem packSorted {S : Finset (Table D)} {e : Fin S.card → S} (surj : Function.Surjective e)
    (a : Reads m o (fun i => (e i).val) s) (lim : o+S.card ≤ m) (le : s+ (2*Nat.clog 2 m+7) ≤ t) :
    Packed m o S t := by
  apply Packed.weaken _ le
  refine ⟨_,_,rfl,?_,closeRun a lim⟩
  intro g
  constructor
  · intro hg
    obtain ⟨i,hi⟩ := surj ⟨g,hg⟩
    exact ⟨i,congrArg Subtype.val hi⟩
  · rintro ⟨i,rfl⟩; exact (e i).property

private theorem easyOne (h : Scale k m N) {f : Fin N → Table D}
    (decode : Reads N 0 f (decodeCost N)) :
    Easy m (fun g => ∃ i, f i = g) (3 * unitCost k) := by
  intro S hs o ho
  choose key eq using fun x : S => hs x x.property
  obtain ⟨e,surj,mono⟩ := rankOrder S key
  have a := orderedRead h decode _ mono ho
  exact packSorted surj (a.change le_rfl (fun i b u => by simp [eq])) ho
    (by obtain ⟨h1,h2,_⟩ := h.bounds; omega)
end

private def localMask (B : Finset (CodeBit N)) (idx : B → Addr N) (v : Fin N) :=
  B.attach.filter (fun x => v.val.testBit (idx x).val) |>.image Subtype.val

private theorem localRead (B : Finset (CodeBit N)) (idx : B → Addr N) :
    Reads N 0 (fun i : Fin N => mono (localMask B idx i)) (decodeCost N) := by
  let p (x : B) (i : Fin N) : Table (CodeBit N) := fun _ u =>
    i.val.testBit (idx x).val = true → x.val ∈ u
  have step (x : B) (_ : x ∈ B.attach) : Reads N 0 (p x) 3 :=
    ((bitRead (idx x)).and (dataRead x.val).not).not.change le_rfl (by simp [p,both,neg])
  apply (allRead B.attach p step).change
  · rw [card_attach,decodeCost]
    have hc := card_le_univ B
    rw [card_codeBit] at hc
    exact Nat.add_le_add_left (Nat.mul_le_mul hc (by omega)) _
  · intro i b u
    simp [p,mono,localMask,Finset.subset_iff]

private theorem easyLocal (h : Scale k m N) (B : Finset (CodeBit N)) (small : B.card ≤ Nat.log 2 N) :
    Easy m (fun g => ∃ A ⊆ B, mono A = g) (3 * unitCost k) := by
  have lim : 2^B.card ≤ N := (Nat.pow_le_pow_right (by decide) small).trans
    (Nat.pow_log_le_self 2 (by have := h.pos; omega))
  have le : B.card ≤ Nat.clog 2 N := by
    rw [← Nat.clog_pow 2 B.card (by decide)]
    exact Nat.clog_mono_right 2 lim
  let e : B ≃ Fin B.card := B.equivFin
  let idx : B → Addr N := fun x => (e x).castLE le
  apply (easyOne h (localRead B idx)).sub _ le_rfl
  rintro g ⟨A,sub,rfl⟩
  let mask := (univ : Finset (Fin B.card)).filter fun j => (e.symm j).val ∈ A
  obtain ⟨v,hv,_⟩ := binaryAddress id false mask
  refine ⟨v.castLE lim,congrArg mono ?_⟩
  have bit (x : B) : v.val.testBit (idx x).val = true ↔ x.val ∈ A := by
    simpa [idx,binaryCode,mask] using (hv (e x) (mem_univ _)).symm
  ext x
  simp only [localMask,mem_image,mem_filter,mem_attach,true_and,Fin.val_castLE,bit]
  exact ⟨by rintro ⟨y,hy,rfl⟩; exact hy,fun hx => ⟨⟨x,sub hx⟩,hx,rfl⟩⟩

/-- Sort local supports by their actual block masks and prefixes by one
    representative rank. Thus no distinct-prefix or coset counting is needed. -/
private theorem easyAux (h : Scale k m N) :
    Easy m (fun g => g ∈ (aux N).image mono) (1800 * unitCost k) := by
  let q := fun x : CodeBit N => index x / Nat.log 2 N
  let p (j : ℕ) (g : Table (CodeBit N)) :=
    (∃ A ⊆ Blocks.block q j, mono A = g) ∨
    ∃ v : Fin N, mono (code N v.rev ∩ univ.filter (fun x => q x ≤ j)) = g
  have step (j : ℕ) (_ : j ∈ range 256) : Easy m (p j) (6*unitCost k+1) := by
    have inj : Function.Injective (index (n := N)) := by
      rintro ⟨i,a⟩ ⟨j,b⟩ he
      simp only [index] at he
      exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
    have small := Blocks.block_card index inj (Nat.log_pos (by decide) h.pos) j
    exact ((easyLocal h _ small).or (easyOne h (labelRead N _))).sub (fun _ hg => hg) (by omega)
  apply (easyUnion (range 256) p step).sub
  · rintro g hg
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hg
    let _ : DecidableEq (CodeBit N) := fun x y => propDecidable (x = y)
    simp only [aux,dictionaryOf,Fintype.card_fin,Blocks.family,mem_filter] at hA
    obtain ⟨j,hj,hj'⟩ := mem_biUnion.mp hA.1
    refine ⟨j,hj,?_⟩
    rcases mem_union.mp hj' with loc | pref
    · exact .inl ⟨A,mem_powerset.mp loc,rfl⟩
    · obtain ⟨v,_,rfl⟩ := mem_image.mp pref
      exact .inr ⟨v.rev,congrArg mono (by ext; simp [Blocks.through,q])⟩
  · rw [card_range]; have := h.bounds.2.1; omega

private def pairAt (x y : Fin N) : Table (CodeBit N) := edge (code N) {x.rev,y.rev}

private theorem pairRead {x y : Fin l → Fin N}
    (left : Reads m o (fun i => mono (code N (x i).rev ∩ univ)) s)
    (right : Reads m o (fun i => mono (code N (y i).rev ∩ univ)) t) :
    Reads m o (fun i => pairAt (x i) (y i)) (s+t+2) := by
  have hg : Reads m o (fun _ : Fin l => guard (CodeBit N)) 0 :=
    ⟨guard _,⟨[],.nil,le_rfl,.inl (.inl rfl)⟩,fun _ _ _ _ => Iff.rfl⟩
  exact (hg.and (left.and right)).change (by omega)
    (by simp [pairAt,edge,both,mono,union_subset_iff])

/-- Arbitrary representative edges come first. Sort by one actual port rank,
    and store just the other rank in a full table on the low address bits. -/
private theorem packEdges (h : Scale k m N) (S : Finset (Table (CodeBit N)))
    (pairs : ∀ g ∈ S, ∃ x y : Fin N, pairAt x y = g) (lim : S.card ≤ m) :
    Packed m 0 S (S.card + 5*unitCost k) := by
  choose x y eq using fun z : S => pairs z z.property
  obtain ⟨e,surj,hx⟩ := rankOrder S x
  have left := orderedRead h (labelRead N univ) _ hx (by omega : 0 + S.card ≤ m)
  have right := directRead h (labelRead N univ) (y ∘ e) lim
  exact packSorted surj ((pairRead left right).change le_rfl (by simp [eq])) (by omega)
    (by obtain ⟨h1,h2,_⟩ := h.bounds; omega)

/-- The local edges need only monotone tables. Deleting arbitrary entries
    from a pair of monotone lists preserves this bound. -/
private theorem easyPairs (h : Scale k m N) (p : Fin a → Prop) (x y : Fin a → Fin N)
    (hx : MonotoneOn x {i | p i}) (hy : MonotoneOn y {i | p i}) :
    Easy m (fun g => ∃ i, p i ∧ pairAt (x i) (y i) = g) (5*unitCost k) := by
  intro S hs o ho
  choose j hj eq using fun z : S => hs z z.property
  obtain ⟨e,surj,hj'⟩ := rankOrder S j
  have mono {z : Fin a → Fin N} (hz : MonotoneOn z {i | p i}) : Monotone (z ∘ j ∘ e) :=
    fun i l hil => hz (hj (e i)) (hj (e l)) (hj' hil)
  have left := orderedRead h (labelRead N univ) _ (mono hx) ho
  have right := orderedRead h (labelRead N univ) _ (mono hy) ho
  exact packSorted surj ((pairRead left right).change le_rfl (by simp [eq])) ho
    (by obtain ⟨h1,h2,_⟩ := h.bounds; omega)

private theorem easyCyclic (h : Scale k m N) (x y : Fin a → Fin N) (hx : Monotone x)
    (hy : Monotone y) :
    Easy m (fun g => ∃ i, pairAt (x i) (y (finRotate a i)) = g) (10*unitCost k+1) := by
  let p := fun i : Fin a => i.val + 1 < a
  have h₁ : MonotoneOn (finRotate a) {i | p i} := by
    cases a with
    | zero => exact fun i => Fin.elim0 i
    | succ a =>
      rintro ⟨i,hi⟩ hi' ⟨j,hj⟩ hj' hij
      change i+1 < a+1 at hi'
      change j+1 < a+1 at hj'
      rw [finRotate_of_lt (Nat.lt_of_succ_lt_succ hi'),finRotate_of_lt (Nat.lt_of_succ_lt_succ hj')]
      exact Nat.succ_le_succ hij
  have h₂ : MonotoneOn (finRotate a) {i | ¬p i} := by
    intro i hi j hj _
    change ¬i.val+1 < a at hi
    change ¬j.val+1 < a at hj
    rw [show i = j by omega]
  have u := easyPairs h p x (y ∘ finRotate a) (hx.monotoneOn _)
    (fun _ hi _ hj le => hy (h₁ hi hj le))
  have v := easyPairs h (fun i => ¬p i) x (y ∘ finRotate a) (hx.monotoneOn _)
    (fun _ hi _ hj le => hy (h₂ hi hj le))
  apply (u.or v).sub _ (by omega)
  rintro g ⟨i,rfl⟩
  by_cases hi : p i
  · exact .inl ⟨i,hi,rfl⟩
  · exact .inr ⟨i,hi,rfl⟩

/-- Consecutive rank groups, reversed once because `Greedy.build` prepends. -/
private def rank : Vertex (Fin n) (Fin a) → Fin (n+8*a)
  | .inl i => ⟨i.val,by omega⟩
  | .inr (i,j) => ⟨n + 8*i.val + j.val,by omega⟩

private def numbering (n a : ℕ) : Vertex (Fin n) (Fin a) ≃ Fin (n+8*a) :=
  Equiv.ofBijective (fun v => (rank v).rev) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    constructor
    · intro v w h
      have e : rank v = rank w := by simpa using congrArg Fin.rev h
      rcases v with i|⟨i,j⟩ <;> rcases w with t|⟨t,u⟩ <;>
        simp only [rank,Fin.mk.injEq,Sum.inl.injEq,Sum.inr.injEq,Prod.mk.injEq] at e ⊢ <;> omega
    · simp [Vertex]; omega)

private theorem easyBlocks (h : Scale k m (n+8*a)) (M : Marks (Fin n) (Fin a))
    (sorted : Monotone M.mark) (cycle : M.next = finRotate a) :
    Easy m (fun g => ∃ i e, e ∈ block M i ∧ edge (code (n+8*a)) (e.image (numbering n a)) = g)
      (1200 * unitCost k) := by
  let X := fun (j : Fin 8) (i : Fin a) => rank (n := n) (new i j)
  let Y := fun i => rank (a := a) (old (M.mark i))
  have mx (j : Fin 8) : Monotone (X j) := by
    intro i l hil
    change n+8*i.val+j.val ≤ n+8*l.val+j.val
    omega
  have my : Monotone Y := fun _ _ h => sorted h
  let links (j : Fin 8 × Fin 8) (g : Table (CodeBit (n+8*a))) :=
    (∃ i, True ∧ pairAt (X j.1 i) (X j.2 i) = g) ∨
    ∃ i, pairAt (X j.1 i) (X j.2 (finRotate a i)) = g
  have step (j : Fin 8 × Fin 8) (_ : j ∈ univ) :
      Easy m (links j) (15*unitCost k+2) :=
    ((easyPairs h (fun _ => True) _ _ ((mx j.1).monotoneOn _) ((mx j.2).monotoneOn _)).or
      (easyCyclic h _ _ (mx j.1) (mx j.2))).sub (fun _ hg => hg) (by omega)
  have path := easyPairs h (fun _ => True) _ _ (my.monotoneOn _) ((mx 0).monotoneOn _)
  apply (path.or (easyUnion univ links step)).sub
  · rintro g ⟨i,e,he,rfl⟩
    let _ : DecidableEq (Fin n) := fun x y => propDecidable (x = y)
    let _ : DecidableEq (Fin a) := fun x y => propDecidable (x = y)
    have same (j l : Fin 8) : ∃ p ∈ univ,
        links p (edge (code (n+8*a)) (({new i j,new i l} : Finset (Vertex (Fin n) (Fin a))).image
          (numbering n a))) := by
      exact ⟨(j,l),mem_univ _,.inl ⟨i,trivial,by rw [image_insert,image_singleton]; rfl⟩⟩
    have next (j l : Fin 8) : ∃ p ∈ univ,
        links p (edge (code (n+8*a)) (({new i j,new (M.next i) l} : Finset (Vertex (Fin n) (Fin a))).image
          (numbering n a))) := by
      exact ⟨(j,l),mem_univ _,.inr ⟨i,by rw [cycle,image_insert,image_singleton]; rfl⟩⟩
    simp only [block,mem_insert,mem_singleton] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact .inl ⟨i,trivial,by rw [image_insert,image_singleton]; rfl⟩
    · exact .inr (same 0 1)
    · exact .inr (same 0 2)
    · exact .inr (same 1 5)
    · exact .inr (same 2 3)
    · exact .inr (same 2 4)
    · exact .inr (same 3 4)
    · exact .inr (same 5 6)
    · exact .inr (same 5 7)
    · exact .inr (same 6 7)
    · exact .inr (next 6 3)
    · exact .inr (next 7 4)
  · simp only [card_univ,Fintype.card_prod,Fintype.card_fin]
    have := h.bounds.2.1; omega

private theorem listing [Fintype D] {S : Finset (Table D)} (size : S.card = m)
    (packed : Packed m 0 S s) :
    ∃ L : Fin m ≃ S, Fits {address (binaryTag m) (fun i => (L i).val)} s := by
  obtain ⟨l,f,len,hf,p,hp,np,ap⟩ := packed
  have lm := len.trans size
  clear len
  subst l
  let F : Fin m → S := fun i => ⟨f i,(hf _).mpr ⟨i,rfl⟩⟩
  have surj : Function.Surjective F := by
    intro g
    obtain ⟨i,he⟩ := (hf g).mp g.property
    exact ⟨i,Subtype.ext he⟩
  let L := Equiv.ofBijective F ((Fintype.bijective_iff_surjective_and_card F).mpr
    ⟨surj,by rw [Fintype.card_fin,Fintype.card_coe,size]⟩)
  have eq : address (binaryTag m) (fun i => (L i).val) = run m 0 f := by
    funext b u
    change address (binaryTag m) f b u = _
    simp [address,run,row,hit,matchBits,binaryTag,Finset.ext_iff]
    apply exists_congr
    intro i
    apply and_congr Iff.rfl
    apply iff_of_eq
    exact congrArg (f i b) (by ext; simp)
  refine ⟨L,p,hp,np,?_⟩
  intro g hg
  rw [mem_singleton.mp hg,eq]
  exact ap

private theorem permuted [Fintype D] {S : Finset (Table D)}
    (hk : 4096 ≤ k) (hj : 12*Nat.clog 2 k ≤ k) (hm : m ≤ 4096*2^k)
    (L : Fin m ≃ S) (ref : Fits {address (binaryTag m) (fun i => (L i).val)} s)
    (L' : Fin m ≃ S) :
    Fits {address (binaryTag m) (fun i => (L' i).val)} (s+(m+unitCost k)+1) := by
  let π := L'.trans L.symm
  have hr : Fintype.card (Option (Addr m)) ≤ k+13 := by
    rw [Fintype.card_option,Fintype.card_fin]; have := widthBound hm; omega
  have table := fullLookup hk hj hm hr (Sum.inr : Addr m → W D m) (permWord π)
  simpa only [Function.comp_def,π,Equiv.trans_apply,Equiv.apply_symm_apply] using
    permute π _ ref table

private theorem packedGraph {E : Finset (Finset (Fin n))} (M : Marks (Fin n) (Fin a))
    (sorted : Monotone M.mark) (cycle : M.next = finRotate a)
    (simple : Graph E) (h : Scale k m (n+8*a))
    (size : base (relabel (numbering n a) (graph M E)) = m) :
    let F := relabel (numbering n a) (graph M E)
    let T := targets (code (n+8*a)) (aux (n+8*a)) F
    ∃ L : Fin m ≃ T, Fits {address (binaryTag m) (fun i => (L i).val)}
      (E.card + 3100*unitCost k) := by
  intro F T
  let N := n+8*a
  let σ := numbering n a
  have hs : Graph F := relabel_simple _ (graph_simple M simple)
  have card : T.card = m := (count_targets (code_separates _) hs (aux N)).trans size
  let A := E.image (fun e => edge (code N) ((rep M e).image σ))
  have sub : A ⊆ T := by
    intro g hg
    obtain ⟨e,he,rfl⟩ := mem_image.mp hg
    refine mem_union.mpr (.inr (mem_image.mpr ⟨(rep M e).image σ,?_,rfl⟩))
    let _ : DecidableEq (Fin N) := fun x y => propDecidable (x = y)
    refine mem_image.mpr ⟨rep M e,(mem_graph M).mpr (.inl ⟨e,he,rfl⟩),?_⟩
    exact Finset.ext fun x => by simp only [mem_image,σ]
  have lim := (card_le_card sub).trans_eq card
  have a₁ := packEdges h A (by
    intro g hg
    obtain ⟨e,he,rfl⟩ := mem_image.mp hg
    obtain ⟨x,y,_,rfl⟩ := card_eq_two.mp (simple e he)
    exact ⟨(σ (port M {x,y} x)).rev,(σ (port M {x,y} y)).rev,by simp [pairAt,rep,N]⟩) lim
  have a₂ := (easyAux h).or (easyBlocks h M sorted cycle)
  have tail := a₂ (T \ A) (by
    intro g hg
    obtain ⟨ht,ha⟩ := mem_sdiff.mp hg
    rcases mem_union.mp ht with aux | edges
    · exact .inl aux
    obtain ⟨f,hf,rfl⟩ := mem_image.mp edges
    let _ : DecidableEq (Fin N) := fun x y => propDecidable (x = y)
    obtain ⟨e,he,rfl⟩ := mem_image.mp hf
    rcases (mem_graph M).mp he with ⟨d,hd,rfl⟩ | ⟨i,hi⟩
    · exact (ha (mem_image.mpr ⟨d,hd,congrArg (edge (code N)) (by ext; simp [σ])⟩)).elim
    · exact .inr ⟨i,e,hi,congrArg (edge (code N)) (by ext; simp)⟩)
    (0+A.card) (by rw [card_sdiff_of_subset sub]; omega)
  have both := a₁.append tail disjoint_sdiff_self_right
  rw [union_sdiff_of_subset sub] at both
  apply listing card (both.weaken ?_)
  have b : A.card ≤ E.card := card_image_le
  have := h.bounds.2.1
  omega

private theorem sortedMarks {E : Finset (Finset (Fin n))} (simple : Graph E)
    (cubic : ∀ v, #{e ∈ E | v ∈ e} = 3) :
    ∃ mark : Fin ((n+3)/4) ↪ Fin n, Monotone mark ∧ ∀ v, ∃ i, Reach E v (mark i) := by
  have marks := exists_marks simple cubic
  rw [Fintype.card_fin] at marks
  obtain ⟨mark,hit⟩ := marks
  let A := univ.image mark
  have size : A.card = (n+3)/4 := by
    unfold A
    rw [card_image_of_injective _ mark.injective,card_univ,Fintype.card_fin]
  let e := A.orderIsoOfFin size
  refine ⟨A.orderEmbOfFin size |>.toEmbedding,(A.orderEmbOfFin size).monotone,?_⟩
  intro v
  obtain ⟨i,hv⟩ := hit v
  let x : A := ⟨mark i,mem_image_of_mem _ (mem_univ _)⟩
  refine ⟨e.symm x,?_⟩
  change Reach E v (e (e.symm x)).val
  rwa [e.apply_symm_apply]

private theorem cubicCount {E : Finset (Finset (Fin n))} (simple : Graph E)
    (cubic : ∀ v, #{e ∈ E | v ∈ e} = 3) : 2*E.card = 3*n := by
  have h : ∑ v : Fin n, #{e ∈ E | v ∈ e} = ∑ e ∈ E, e.card := by
    simp only [card_filter]
    rw [sum_comm]
    simp only [← card_filter,filter_mem_eq_inter,univ_inter]
  rw [sum_congr (rfl : E = E) (fun e he => simple e he)] at h
  simp [cubic] at h
  omega

/-- The finite, uniform selector bound. `L` is a reference order of the actual
    columns; `L'` ranges over all orders, with the shortest binary address.
    The same connected graph and numbering witness both cost statements. -/
theorem connected_reference :
    ∀ {n k : ℕ} {E : Finset (Finset (Fin n))} (simple : Graph E),
    (∀ v, #{e ∈ E | v ∈ e} = 3) → 4096 ≤ k →
    12*Nat.clog 2 k ≤ k → 2^k ≤ n → n < 2^(k+1) →
    let a := (n+3)/4
    let N := n+8*a
    ∃ F : Finset (Finset (Fin N)), Graph F ∧ Connected F ∧
      (∀ v, #{e ∈ F | v ∈ e} = 3) ∧ F.card = E.card + 12*a ∧
      let m := base F
      let T := targets (code N) (aux N) F
      T.card = m ∧ m ≤ 4096*2^k ∧
      (∀ s, Fits T s ↔ m + 5*a + coverPrice E simple ≤ s) ∧
      (∀ b, Fits T (m + 5*a + b) ↔ ∃ C, Cover E C ∧ C.card ≤ b) ∧
      (∃ L : Fin m ≃ T, Fits {address (binaryTag m) (fun i => (L i).val)}
        (3*n/2 + 3100*unitCost k)) ∧
      (∀ L' : Fin m ≃ T, Fits {address (binaryTag m) (fun i => (L' i).val)}
        (m + 3*n/2 + 3102*unitCost k)) := by
  intro n k E simple cubic hk hj lo hi
  let a := (n+3)/4
  let N := n+8*a
  obtain ⟨mark,sorted,hit⟩ := sortedMarks simple cubic
  let M := arrange mark cubic
  let σ := numbering n a
  let F := relabel σ (graph M E)
  let m := base F
  obtain ⟨hs,hc,hd,he⟩ := arranged_structure mark cubic σ simple hit
  have count := cubicCount simple cubic
  have hn : 8 ≤ n := (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ k)).trans lo
  have hN : 2 ≤ N := by unfold N; omega
  have bound : N ≤ 4*n := by unfold N a; omega
  have size : F.card = E.card + 12*a := he
  have scale : Scale k m N := by
    rw [pow_succ] at hi
    refine ⟨hk,hj,?_,by omega,hN⟩
    have : (aux N).card ≤ 512*N := (aux_spec hN).2
    change (aux N).card + F.card ≤ _
    unfold a at size
    omega
  have price (s : ℕ) : Fits (targets (code N) (aux N) F) s ↔
      m + 5*a + coverPrice E simple ≤ s := by
    rw [joint M hN σ simple (coverPrice_spec simple),Fintype.card_fin]
    change m + coverPrice E simple + 5*a ≤ s ↔ _
    omega
  obtain ⟨L,ref⟩ := packedGraph M sorted rfl simple scale (show base F = m from rfl)
  refine ⟨F,hs,hc,hd,size,count_targets (code_separates _) hs (aux N),scale.mBound,price,
    fun b => ?_,⟨L,?_⟩,fun L' => ?_⟩
  · rw [price,coverPrice_spec simple]; omega
  · rwa [show 3*n/2 = E.card by omega]
  · obtain ⟨p,hp,np,ap⟩ := permuted hk hj scale.mBound L ref L'
    have := scale.bounds.2.1
    exact ⟨p,hp,by omega,ap⟩

/-- A cutoff independent of the graph, for any reciprocal error tolerance.
    The integer estimate is stronger than a real little-o limit. -/
theorem uniform_error (z : ℕ) :
    ∃ K : ℕ, ∀ k ≥ K, 4096 ≤ k ∧ 12*Nat.clog 2 k ≤ k ∧
      (z+4) * (3102*unitCost k) ≤ 2^k := by
  let c := (z+4)*3102*1000000
  refine ⟨4096 + 2^(2*(c+12)+4),?_⟩
  intro k hk
  have hj := clog_small (c+12) (k := k) (by omega)
  rw [Nat.add_mul] at hj
  have big : 4096 ≤ k := (Nat.le_add_right _ _).trans hk
  refine ⟨big,by omega,?_⟩
  apply Nat.le_of_mul_le_mul_right _ (show 0 < k by omega)
  calc
    _ = (z+4)*3102*(unitCost k*k) := by ring
    _ ≤ (z+4)*3102*(1000000*Nat.clog 2 k*2^k) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
    _ = 2^k*(c*Nat.clog 2 k) := by unfold c; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

/-- Theorem 7's cost and transport conclusions, with explicit uniform quantifiers.
    At every inherited threshold with `n ≤ 2*b` the selector leaves at least
    `⌊n/4⌋ - r` gates unused. There is no such restriction on the joint test. -/
theorem connected_selector (z : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ {E : Finset (Finset (Fin n))} (simple : Graph E),
      (∀ v, #{e ∈ E | v ∈ e} = 3) →
      let a := (n+3)/4
      let N := n+8*a
      let r := 3102*unitCost (Nat.log 2 n)
      (z+4)*r ≤ n ∧
      ∃ F : Finset (Finset (Fin N)), Graph F ∧ Connected F ∧
        (∀ v, #{e ∈ F | v ∈ e} = 3) ∧ F.card = E.card + 12*a ∧
        let m := base F
        let T := targets (code N) (aux N) F
        T.card = m ∧ (∀ s, Fits T s ↔ m + 5*a + coverPrice E simple ≤ s) ∧
        (∀ b, Fits T (m + 5*a + b) ↔ ∃ C, Cover E C ∧ C.card ≤ b) ∧
        (∃ L : Fin m ≃ T, Fits {address (binaryTag m) (fun i => (L i).val)} (3*n/2+r)) ∧
        (∀ L' : Fin m ≃ T, Fits {address (binaryTag m) (fun i => (L' i).val)} (m+3*n/2+r)) ∧
        (∀ b, n ≤ 2*b → m+3*n/2+r + (n/4-r) ≤ m+5*a+b) := by
  obtain ⟨K,hK⟩ := uniform_error z
  refine ⟨2^K,?_⟩
  intro n hn E simple cubic a N r
  have pos : 0 < n := lt_of_lt_of_le (by positivity) hn
  have lo := Nat.pow_log_le_self 2 pos.ne'
  have hi := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have large : K ≤ Nat.log 2 n := by
    by_contra! h
    exact (hi.trans_le ((Nat.pow_le_pow_right (by decide) h).trans hn)).false
  obtain ⟨hk,hj,small⟩ := hK _ large
  obtain ⟨F,hs,hc,hd,he,card,_,price,test,⟨L,p,hp,np,ap⟩,all⟩ :=
    connected_reference simple cubic hk hj lo hi
  refine ⟨small.trans lo,F,hs,hc,hd,he,card,price,test,⟨L,p,hp,?_,ap⟩,all,?_⟩
  · unfold r; omega
  · intro b hb
    have le : 4*r ≤ n := (Nat.mul_le_mul_right r (Nat.le_add_left _ _)).trans (small.trans lo)
    unfold a
    omega

#check connected_reference
#check connected_selector
#print axioms connected_reference
#print axioms uniform_error
#print axioms connected_selector
end Multi.Reference
