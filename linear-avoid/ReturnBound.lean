module

public import ShortOrder

/-! The four-leaf return lower bound. Before the last inverse the procedure
can read rows or ask for arbitrary inverses, with adversarial choice of any
correct reply. We even give it the first pair's root in advance and allow
arbitrary processing of the last inverse when forming the key. Recovery
gets only that key and a fresh oracle. -/
@[expose] public section
namespace LinearAvoid.Return
open Path Short Finset
variable {X K : Type} {p q n : ℕ}

inductive Process (X K : Type) : ℕ → Type where
  | key {p : ℕ} (f : Oracle X → X → K) : Process X K p
  | read {p : ℕ} (r : X) (next : X × Bool → Process X K p) : Process X K (p+1)
  | invert {p : ℕ} (z : X × Bool) (next : X → Process X K p) : Process X K (p+1)

def Legal (g : Oracle X) (x : X) (k : K) : {p : ℕ} → Process X K p → Prop
  | _, .key f => k = f g x
  | _, .read r next => Legal g x k (next (g r))
  | _, .invert z next => ∃ y, g y = z ∧ Legal g x k (next y)

inductive Recover (X : Type) : ℕ → Type where
  | yield {q : ℕ} (v : X × X) : Recover X q
  | read {q : ℕ} (r : X) (next : X × Bool → Recover X q) : Recover X (q+1)

def run (g : Oracle X) : {q : ℕ} → Recover X q → X × X
  | _, .yield v => v
  | _, .read r next => run g (next (g r))

variable [DecidableEq X]

private theorem respond (A : Process X K p) (B D : Finset X) (room : D.card + p ≤ B.card)
    (g : Oracle X) : ∃ (f : Oracle X) (F : Finset X), D ⊆ F ∧ F.card ≤ D.card+p ∧
    (∀ r, r ∉ B ∨ r ∈ D → f r = g r) ∧
    ∀ (u : Oracle X), (∀ r ∈ F, u r = f r) → ∀ x, ∃ k, Legal u x k A := by
  induction A generalizing D g with
  | key f => exact ⟨g,D,Subset.rfl,by omega,fun _ _ => rfl,fun u _ x => ⟨f u x,rfl⟩⟩
  | @read a r next ih =>
    have c := card_insert_le r D
    obtain ⟨f,F,sub,size,fix,cont⟩ := ih (g r) (insert r D) (by omega) g
    refine ⟨f,F,(subset_insert _ _).trans sub,by omega,?_,?_⟩
    · exact fun i hi => fix i (hi.imp_right (mem_insert_of_mem ·))
    · intro u agree x
      have eq := (agree r (sub (mem_insert_self _ _))).trans (fix r (Or.inr (mem_insert_self _ _)))
      simp only [Legal,eq]
      exact cont u agree x
  | @invert a z next ih =>
    obtain ⟨r,inB,fresh⟩ := exists_mem_notMem_of_card_lt_card (show D.card < B.card by omega)
    obtain ⟨f,F,sub,size,fix,cont⟩ := ih r (insert r D)
      (by have := card_insert_le r D; omega) (Function.update g r z)
    refine ⟨f,F,(subset_insert _ _).trans sub,by have := card_insert_le r D; omega,?_,?_⟩
    · intro i hi
      rw [fix i (hi.imp_right (mem_insert_of_mem ·)),Function.update_of_ne]
      rintro rfl; exact hi.elim (· inB) fresh
    · intro u agree x
      obtain ⟨k,hk⟩ := cont u agree x
      exact ⟨k,r,by rw [agree r (sub (mem_insert_self _ _)),fix r (Or.inr (mem_insert_self _ _)),
        Function.update_self],hk⟩

/-- First access, counted down from the remaining probe budget; zero for absence. -/
def hit (g : Oracle X) (B : Finset X) : {q : ℕ} → Recover X q → ℕ
  | _, .yield _ => 0
  | q+1, .read r next => if r ∈ B then q+1 else hit g B (next (g r))

theorem hit_le (g : Oracle X) (B : Finset X) (A : Recover X q) : hit g B A ≤ q := by
  induction A with
  | yield => exact Nat.zero_le _
  | read r next ih => rw [hit]; split; exact le_rfl; exact Nat.le_succ_of_le (ih _)

private theorem access {B C : Finset X} {f g : Oracle X} {r : X}
    {next : X × Bool → Recover X q}
    (same : hit f B (.read r next) = hit g C (.read r next)) : r ∈ B ↔ r ∈ C := by
  have l := hit_le f B (next (f r))
  have u := hit_le g C (next (g r))
  rw [hit,hit] at same
  split at same <;> split at same <;> first | omega | simp_all

private theorem simulate {I : Type} (B : I → Finset X)
    (uniq : ∀ i j r, r ∈ B i → r ∈ B j → i = j)
    (f : I → Oracle X) (base : Oracle X) (locality : ∀ i r, r ∉ B i → f i r = base r)
    (v : X × Bool) (i j : I) (x y : X) (A : Recover X q)
    (blocks : i = j ∨ hit (Function.update (f i) x v) (B i) A =
      hit (Function.update (f j) y v) (B j) A)
    (points : x = y ∨ hit (Function.update (f i) x v) {x} A =
      hit (Function.update (f j) y v) {y} A) :
    run (Function.update (f i) x v) A = run (Function.update (f j) y v) A := by
  induction A with
  | yield => rfl
  | read r next ih =>
    have eq : f i r = f j r := by
      rcases blocks with h|h
      · rw [h]
      · by_cases e : r ∈ B i
        · rw [uniq i j r e ((access h).mp e)]
        · rw [locality i r e,locality j r (mt (access h).mpr e)]
    have row : Function.update (f i) x v r = Function.update (f j) y v r := by
      have same : r = x ↔ r = y := by
        rcases points with e|e
        · rw [e]
        · simpa using access e
      simp only [Function.update_apply,same,eq]
    rw [run,run,row]
    apply ih
    · rcases blocks with h|h
      · exact Or.inl h
      · by_cases e : r ∈ B i
        · exact Or.inl (uniq i j r e ((access h).mp e))
        · have ne := mt (access h).mpr e
          simp only [hit,e,ne,ite_false,row] at h
          exact Or.inr h
    · rcases points with h|h
      · exact Or.inl h
      · have same : r = x ↔ r = y := by simpa using access h
        by_cases e : r = x
        · exact Or.inl (e.symm.trans (same.mp e))
        · have ne := mt same.mpr e
          simp only [hit,mem_singleton,e,ne,ite_false,row] at h
          exact Or.inr h

abbrev zeros (n : ℕ) : Bits n := fun _ => false
abbrev ones (n : ℕ) : Bits n := fun _ => true

def address4 (n : ℕ) (i : Fin 4) : Bits n := fun j =>
  if j.val+2 < n then false else i.val.testBit (n-1-j.val)

def Prescription (hn : 0 < n) (g : Oracle (Bits n)) := ∀ i : Fin 4,
  target (model hn g) (route (model hn g) (address4 n i) n) = ones n

/-- Every supplied step before the final one uses the all-ones row. -/
def Chain (hn : 0 < n) (g : Oracle (Bits n)) (z : Bits n) :=
  g (ones n) = (ones n,true) ∧ g z = (ones n,true) ∧
  branch (model hn g) z = (ones n,ones n)

def Returns (hn : 0 < n) (A : Bits n → Process (Bits n) K p)
    (R : K → Recover (Bits n) q) :=
  ∀ g, Prescription hn g → ∀ y x, Chain hn g y → Chain hn g x →
    ∀ k, Legal g x k (A y) → run g (R k) = (y,x)

private theorem fixed {g : Oracle (Bits n)} {z x : Bits n} {b : Bool}
    (same : g z = (z,b)) (step : g x = (z,b)) (t : ℕ) (bs : List Bool) :
    grow g (t+1) x bs = (z,List.replicate (t+1) b ++ bs) := by
  have loop (d : ℕ) (v : List Bool) : grow g d z v = (z,List.replicate d b ++ v) := by
    induction d generalizing v with
    | zero => rfl
    | succ d ih => simp [grow,same,ih,List.replicate_succ',List.append_assoc]
  rw [grow,step,loop,List.replicate_succ',List.append_assoc]; rfl

private theorem children (hn : 0 < n) {g : Oracle (Bits n)} {x : Bits n} {b : Bool}
    (same : g (fun _ => b) = (fun _ => b,b)) (step : g x = (fun _ => b,b)) :
    branch (model hn g) x = (fun _ => b,fun _ => b) := by
  have z := fixed same step (n-1) []
  rw [Nat.sub_add_cancel hn,List.append_nil,← List.ofFn_const] at z
  change (pad n (grow g n x []).2,(grow g n x []).1) = _
  rw [z]; exact Prod.ext (pad_list _) rfl

private theorem prescribed (hn : 3 ≤ n) {g : Oracle (Bits n)}
    (same : g (zeros n) = (zeros n,false))
    (good : ∀ i, g (address4 n i) = (zeros n,false)) : Prescription (by omega : 0 < n) g := by
  intro i
  let m := model (show 0 < n by omega) g
  let a := address4 n i
  have eq (t : ℕ) : trace m a (t+1) = zeros n := by
    induction t with
    | zero =>
      rw [trace,trace,show branch m a = _ from children m.pos same (good i)]
      split <;> rfl
    | succ t ih =>
      rw [trace,ih,show branch m (zeros n) = _ from children m.pos same same]
      split <;> rfl
  have h := eq (n-1)
  rw [Nat.sub_add_cancel m.pos] at h
  rw [target,inverse]
  change m.flip (trace m a n) = _
  rw [h]; rfl

private theorem pack [Fintype K] {I J : Type} [Fintype I] [Fintype J]
    (R : K → Recover X q) (B : I → Finset X)
    (uniq : ∀ i j r, r ∈ B i → r ∈ B j → i = j)
    (f : I → Oracle X) (base : Oracle X) (locality : ∀ i r, r ∉ B i → f i r = base r)
    (v : X × Bool) (y : I → X) (hy : Function.Injective y)
    (x : I → J → X) (hx : ∀ i, Function.Injective (x i))
    (works : ∀ i j, ∃ k, run (Function.update (f i) (x i j) v) (R k) = (y i,x i j)) :
    Fintype.card I * Fintype.card J ≤ Fintype.card K * (q+1)^2 := by
  choose key ok using works
  let code (a : I × J) : K × Fin (q+1) × Fin (q+1) :=
    let g := Function.update (f a.1) (x a.1 a.2) v
    let k := key a.1 a.2
    (k,⟨hit g (B a.1) (R k),Nat.lt_succ_of_le (hit_le ..)⟩,
      ⟨hit g {x a.1 a.2} (R k),Nat.lt_succ_of_le (hit_le ..)⟩)
  have inj : Function.Injective code := by
    rintro ⟨i,j⟩ ⟨u,w⟩ e
    simp only [code,Prod.mk.injEq,Fin.mk.injEq] at e
    obtain ⟨k,b,c⟩ := e
    rw [k] at b c
    have eq := simulate B uniq f base locality v i u (x i j) (x u w) (R (key u w))
      (Or.inr b) (Or.inr c)
    rw [ok,← k,ok] at eq
    obtain ⟨l,r⟩ := Prod.mk.inj eq
    have iu := hy l
    subst u
    rw [hx i r]
  simpa only [Fintype.card_prod,Fintype.card_fin,sq] using Fintype.card_le_of_injective code inj

private theorem pairs [Fintype K] (hn : 3 ≤ n)
    (A : Bits n → Process (Bits n) K p) (R : K → Recover (Bits n) q)
    (correct : Returns (by omega : 0 < n) A R)
    {I J : Type} [Fintype I] [Fintype J] (B : I → Finset (Bits n)) (y : I → Bits n)
    (sel : ∀ i, y i ∈ B i) (uniq : ∀ i j r, r ∈ B i → r ∈ B j → i = j)
    (space : ∀ i, p+1 ≤ (B i).card)
    (P : Finset (Bits n)) (protectedRows : ∀ i r, r ∈ P → r ∉ B i)
    (zero : zeros n ∈ P) (one : ones n ∈ P) (addr : ∀ j, address4 n j ∈ P)
    (room : Fintype.card J + P.card + (1+p) ≤ 2^n) :
    Fintype.card I * Fintype.card J ≤ Fintype.card K * (q+1)^2 := by
  let v := (ones n,true)
  let base : Oracle (Bits n) := fun r => if r = ones n then v else (zeros n,false)
  choose f F sub size fix cont using fun i => respond (A (y i)) (B i) {y i}
    (by rw [card_singleton,Nat.add_comm]; exact space i) (Function.update base (y i) v)
  have outside (i r) (h : r ∉ B i) : f i r = base r := by
    rw [fix i r (Or.inl h),Function.update_of_ne]
    rintro rfl; exact h (sel i)
  let allowed i := univ \ (P ∪ F i)
  have many (i : I) : Nonempty (J ↪ ↥(allowed i)) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_coe]
    have z := size i
    rw [card_singleton] at z
    have d := card_le_card_sdiff_add_card (s := (univ : Finset (Bits n))) (t := P ∪ F i)
    rw [card_univ,show Fintype.card (Bits n) = 2^n by simp [Bits]] at d
    unfold allowed
    have := card_union_le P (F i)
    omega
  let x (i : I) := Classical.choice (many i)
  have inj : Function.Injective y := fun i j h => uniq i j (y i) (sel i) (by rw [h]; exact sel j)
  apply pack R B uniq f base outside v y inj (fun i j => (x i j).val)
    (fun i => Subtype.val_injective.comp (x i).injective)
  · intro i j
    let r := (x i j).val
    let u := Function.update (f i) r v
    have ex : r ∉ P ∪ F i := (mem_sdiff.mp (x i j).property).2
    have agree (a) (ha : a ∈ P ∪ F i) : u a = f i a :=
      Function.update_of_ne (show a ≠ r from fun eq => ex (eq ▸ ha)) _ _
    have pub (a) (ha : a ∈ P) : u a = base a :=
      (agree a (mem_union_left _ ha)).trans (outside i a (protectedRows i a ha))
    have e : u (ones n) = v := by rw [pub _ one]; simp [base]
    have ey : u (y i) = v := by
      rw [agree _ (mem_union_right _ (sub i (mem_singleton_self _))),
        fix i _ (Or.inr (mem_singleton_self _)),Function.update_self]
    have er : u r = v := Function.update_self ..
    have z : u (zeros n) = (zeros n,false) := by
      rw [pub _ zero]
      exact ite_eq_right (fun he => Bool.false_ne_true (congrFun he ⟨0,by omega⟩))
    have haddr (a : Fin 4) : u (address4 n a) = (zeros n,false) := by
      rw [pub _ (addr a)]
      apply ite_eq_right
      intro eq
      have h := congrFun eq ⟨0,by omega⟩
      simp [ones,address4,show 2 < n by omega] at h
    obtain ⟨k,hk⟩ := cont i u (fun a ha => agree a (mem_union_right _ ha)) r
    exact ⟨k,correct u (prescribed hn z haddr) (y i) r ⟨e,ey,children (by omega) e ey⟩
      ⟨e,er,children (by omega) e er⟩ k hk⟩

/-- Quantitative restricted return bound. With `p = T(q+1)` and `w` key
bits this says `2^(2n) ≤ 32 (T(q+1)+2) (q+1)^2 2^w`. -/
theorem return_bound [Fintype K] (hn : 3 ≤ n) (large : 8*(p+2) ≤ 2^n)
    (A : Bits n → Process (Bits n) K p) (R : K → Recover (Bits n) q)
    (correct : Returns (by omega : 0 < n) A R) :
    2^(2*n) ≤ 32*(p+2)*(Fintype.card K * (q+1)^2) := by
  let N := 2^n
  let d := p+2
  let m := N/(2*d)
  let P : Finset (Bits n) := insert (ones n) (insert (zeros n) (univ.image (address4 n)))
  have small : P.card ≤ 6 := by
    have a := card_image_le (f := address4 n) (s := univ)
    rw [card_univ,Fintype.card_fin] at a
    unfold P
    exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
      (Nat.succ_le_succ a)))
  have bound : m*(2*d) ≤ N := Nat.div_mul_le_self ..
  have size : Fintype.card (Fin m × Fin d) ≤ Fintype.card ↥(univ \ P) := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_coe]
    have h := card_le_card_sdiff_add_card (s := (univ : Finset (Bits n))) (t := P)
    rw [card_univ,show Fintype.card (Bits n) = N by simp [Bits,N]] at h
    rw [show m*(2*d) = 2*(m*d) by ring] at bound
    change 8*d ≤ N at large
    have : 2 ≤ d := by unfold d; omega
    omega
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le size
  let row (i : Fin m) (j : Fin d) := (a (i,j)).val
  let B (i : Fin m) := univ.image (row i)
  have uniq (i j : Fin m) (r) (u : r ∈ B i) (v : r ∈ B j) : i = j := by
    obtain ⟨b,_,rfl⟩ := mem_image.mp u
    obtain ⟨c,_,eq⟩ := mem_image.mp v
    exact (Prod.mk.inj (a.injective (Subtype.ext eq))).1.symm
  have slots (i : Fin m) : p+1 ≤ (B i).card := by
    have inj : Function.Injective (row i) := fun _ _ e =>
      (Prod.mk.inj (a.injective (Subtype.ext e))).2
    unfold B
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin]
    unfold d; omega
  have safe (i : Fin m) (r) (h : r ∈ P) : r ∉ B i := by
    intro bad
    obtain ⟨b,_,rfl⟩ := mem_image.mp bad
    exact (mem_sdiff.mp (a (i,b)).property).2 h
  have count := pairs (I := Fin m) (J := Fin (N/4)) hn A R correct B
    (fun i => row i ⟨0,by unfold d; omega⟩) (fun _ => mem_image_of_mem _ (mem_univ _))
    uniq slots P safe (by simp [P]) (by simp [P]) (fun j => by simp [P])
    (by rw [Fintype.card_fin]; unfold N; omega)
  rw [Fintype.card_fin,Fintype.card_fin] at count
  have low : N ≤ 4*d*m := by
    have h : N < (m+1)*(2*d) := (Nat.div_lt_iff_lt_mul (by unfold d; omega)).mp (Nat.lt_succ_self _)
    change 8*d ≤ N at large
    nlinarith
  have low' : N ≤ 8*(N/4) := by unfold N; omega
  rw [two_mul,pow_add]
  calc
    N*N ≤ (4*d*m)*(8*(N/4)) := Nat.mul_le_mul low low'
    _ = 32*d*(m*(N/4)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ count

theorem width_bound {T w : ℕ} (hn : 3 ≤ n) (large : 8*(T*(q+1)+2) ≤ 2^n)
    (A : Bits n → Process (Bits n) (Bits w) (T*(q+1))) (R : Bits w → Recover (Bits n) q)
    (correct : Returns (by omega : 0 < n) A R) :
    2*n ≤ w + Nat.clog 2 (32*(T*(q+1)+2)*(q+1)^2) := by
  have h := return_bound hn large A R correct
  rw [show Fintype.card (Bits w) = 2^w by simp [Bits]] at h
  by_contra! bad
  have lt := Nat.pow_lt_pow_right (by decide : 1 < 2) bad
  rw [pow_add] at lt
  apply lt.not_ge
  apply h.trans
  rw [show 32*(T*(q+1)+2)*(2^w*(q+1)^2) = 2^w*(32*(T*(q+1)+2)*(q+1)^2) by ring]
  exact Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide) _)

#print axioms return_bound
#print axioms width_bound

end LinearAvoid.Return
