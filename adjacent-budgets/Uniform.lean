module
public import Protocol
public import DirectProduct

@[expose] public section
namespace Adjacent.Uniform
open Finset Filter Layout Protocol Product
open scoped Classical
noncomputable section

variable {b N q t s p : ℕ} {Ω : Type}

def get (f : Fin q × Fin t → Fin N) (x : Word N) : Batch q t := fun j k => x (f (j,k))

def setBits (f : Fin q × Fin t → Fin N) (x : Word N) (z : Batch q t) : Word N :=
  Function.extend f (fun jk => z jk.1 jk.2) x

theorem get_set {f : Fin q × Fin t → Fin N} (hf : Function.Injective f)
    (x : Word N) (z : Batch q t) : get f (setBits f x z) = z := by
  funext j k
  exact hf.extend_apply (fun jk => z jk.1 jk.2) x (j,k)

def swapBits (f : Fin q × Fin t → Fin N) (u : Batch q t × (Word N × Ω)) :=
  (get f u.2.1,(setBits f u.2.1 u.1,u.2.2))

theorem twice {f : Fin q × Fin t → Fin N} (hf : Function.Injective f) :
    Function.Involutive (swapBits (Ω := Ω) f) := by
  rintro ⟨z,x,c⟩
  change (get f (setBits f x z),setBits f (setBits f x z) (get f x),c) = (z,x,c)
  rw [get_set hf]
  have e : setBits f (setBits f x z) (get f x) = x := by
    funext i
    by_cases h : ∃ j, f j = i
    · obtain ⟨j,rfl⟩ := h
      rw [setBits,hf.extend_apply]
      rfl
    rw [setBits,Function.extend_apply' _ _ _ h,setBits,Function.extend_apply' _ _ _ h]
  rw [e]

theorem count_equiv {X : Type} [Fintype X] (e : Equiv.Perm X) (P : X → Prop) :
    count (P ∘ e) = count P := by
  have h := Equiv.sum_comp e fun x => if P x then 1 else (0 : ℕ)
  simp only [sum_boole,Nat.cast_id] at h
  exact h

/-- Freshly sampling an entire batch and overwriting its disjoint physical
positions leaves the exact input-and-coins law unchanged. -/
theorem overwrite_count [Fintype Ω] {f : Fin q × Fin t → Fin N} (hf : Function.Injective f)
    (P : Word N × Ω → Prop) :
    count (fun u : Batch q t × (Word N × Ω) => P (setBits f u.2.1 u.1,u.2.2)) =
      Fintype.card (Batch q t) * count P := by
  let e := Function.Involutive.toPerm _ (twice (Ω := Ω) hf)
  let R := fun u : Batch q t × (Word N × Ω) => P u.2
  change count (R ∘ e) = _
  rw [count_equiv]
  have h := Fintype.sum_prod_type fun u : Batch q t × (Word N × Ω) => if R u then 1 else (0 : ℕ)
  simp only [sum_boole,Nat.cast_id] at h
  exact h.trans (sum_const_nat (m := count P) (fun _ _ => rfl) |>.trans (by simp))

abbrev Query (s : ℕ) := Word (header s)
abbrev Witness (s : ℕ) := Word (2*s)
abbrev Verifiers := ∀ s : ℕ, Fin 2 → Query s → Witness s → Prop

def addr (h : payload s ≤ p) (d : Fin 2) (jk : Fin (s^6) × Fin (header s)) : Fin p :=
  Fin.castLE h (finProdFinEquiv (finProdFinEquiv (d,jk.1),jk.2))

theorem addr_inj (h : payload s ≤ p) (d : Fin 2) : Function.Injective (addr h d) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ e
  have a := finProdFinEquiv.injective (Fin.castLE_injective h e)
  have e₁ := finProdFinEquiv.injective (congrArg Prod.fst a)
  have hi : i = k := congrArg Prod.snd e₁
  have hj : j = l := congrArg Prod.snd a
  exact Prod.ext hi hj

variable (R : Verifiers)

def source (d : Fin 2) : Source := fun s p data j w =>
  if h : payload s ≤ p then R s d (fun k => decide (data (addr h d (j,k)))) w else False

theorem fits (h : Active b N) : payload (index b N) ≤ stageP b N := by
  obtain ⟨_,hp,_⟩ := groups_spec (index_fits (N := N) h.1)
  unfold stageP parityWidth; omega

def position (h : Active b N) (d : Fin 2) (jk : Fin ((index b N)^6) × Fin (header (index b N))) :=
  placement h (.inl (addr (fits h) d jk))

theorem position_inj (h : Active b N) (d : Fin 2) : Function.Injective (position h d) :=
  fun _ _ e => addr_inj _ d (Sum.inl.inj ((placement h).injective e))

theorem source_iff (h : Active b N) (d : Fin 2) (x : Word N) (j : Fin ((index b N)^6))
    (w : Witness (index b N)) :
    source R d _ _ (splitBits (placement h) x).data j w ↔
      R (index b N) d (get (position h d) x j) w := by
  rw [source,dite_eq_left (fits h)]
  have he : (fun k => decide ((splitBits (placement h) x).data (addr (fits h) d (j,k)))) =
      get (position h d) x j := by
    funext k
    rw [Bool.eq_iff_iff,decide_eq_true_iff]
    rfl
  rw [he]

variable {coins : ℕ → ℕ}

def chooseBatch (d : Fin 2) (B : Solver b coins) (N : ℕ) (u : Samples coins N) :=
  if d = 0 then (B N u).1 else (B N u).2

theorem wins (h : Active b N) (d : Fin 2) (B : Solver b coins) (u : Samples coins N)
    (hw : BatchWin (source R 0) (source R 1) d.val B N u) (j : Fin ((index b N)^6))
    (z : Witness (index b N)) (hz : R (index b N) d (get (position h d) u.1 j) z) :
    R (index b N) d (get (position h d) u.1 j) (chooseBatch d B N u j) := by
  rw [← source_iff R h d u.1 j] at hz ⊢
  obtain ⟨hs,hi⟩ := hw h
  have : d = 0 ∨ d = 1 := by omega
  rcases this with rfl|rfl
  · exact hs rfl j z hz
  · exact hi j z hz

def embed (d : Fin 2) (B : Solver b coins) (N : ℕ) :
    Algorithm (Query (index b N)) (Witness (index b N)) (Samples coins N) ((index b N)^6) :=
  fun z u => if h : Active b N then chooseBatch d B N (setBits (position h d) u.1 z,u.2)
    else fun _ _ => false

theorem embed_success (h : Active b N) (d : Fin 2) (B : Solver b coins) (c : ℕ)
    (hw : NotSmall N c (BatchWin (source R 0) (source R 1) d.val B N)) :
    Fintype.card (Tape (Query (index b N)) (Samples coins N) ((index b N)^6)) ≤
      N^c * count (allYes id (R (index b N) d) (embed d B N)) := by
  let P := BatchWin (source R 0) (source R 1) d.val B N
  let f := position h d
  let q := (index b N)^6
  let t := header (index b N)
  rw [Fintype.card_prod]
  apply (Nat.mul_le_mul_left _ hw).trans
  rw [Nat.mul_left_comm _ (N^c)]
  apply Nat.mul_le_mul_left
  rw [← overwrite_count (position_inj h d) P]
  apply card_le_card
  rintro ⟨z,x,c'⟩ hu
  have ok := (mem_filter.mp hu).2
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rintro j ⟨w,hw'⟩
  change R _ d (z j) w at hw'
  have hit := wins R h d B (setBits f x z,c') ok j w
  simp only [f,get_set (position_inj h d)] at hit
  change R _ d (z j) (embed d B N (id ∘ z) (x,c') j)
  rw [embed,dite_eq_left h]
  exact hit hw'

abbrev Attempts (b N c : ℕ) := (index b N)^5 * (2*N^c*(index b N)^6)
abbrev Randomness (coins : ℕ → ℕ) (b N c : ℕ) := Fin (Attempts b N c) →
  Tape (Query (index b N)) (Samples coins N) ((index b N)^6)

def finder (d : Fin 2) (A : Selector coins) (b c N : ℕ)
    (y : Query (index b N)) (u : Randomness coins b N c) : Witness (index b N) :=
  Product.search id (R _ d) (embed d (Protocol.read d.val A b) N) y u

def miss (d : Fin 2) (A : Selector coins) (b c N : ℕ)
    (u : Query (index b N) × Randomness coins b N c) :=
  (∃ w, R _ d u.1 w) ∧ ¬R _ d u.1 (finder R d A b c N u.1 u.2)

theorem clock_growth (hb : 0 < b) (c : ℕ) :
    ∀ᶠ N : ℕ in atTop, 2*N^c < 2^(index b N) := by
  let k := (2*b+10)*c
  obtain ⟨a,ha⟩ := eventually_atTop.mp (beats_power (k+1))
  refine eventually_atTop.mpr ⟨base b (a+2000),fun N hn => ?_⟩
  let s := index b N
  have hs : a+2000 ≤ s := le_index hb hn
  have hi := ((index_interval hb).mp (show index b N = s from rfl)).2
  have h := hi.le.trans (base_bound (by omega) b)
  apply lt_of_lt_of_le _ (ha s (by omega))
  apply Nat.mul_lt_mul_of_pos_left _ (by decide)
  apply lt_of_le_of_lt (Nat.pow_le_pow_left h _)
  rw [← pow_mul]
  exact Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self k)

/-- Both quantifiers use one fixed selector, with a single amplification
exponent chosen outside the length quantifier. At budget zero the extracted
problem is search; at budget one it is inversion. -/
theorem selector_to_question (kind : Frequency) (hb : 0 < b) (d : Fin 2) (A : Selector coins)
    (hw : Noticeable kind (CertWin (source R 0) (source R 1) b d.val A)) :
    ∃ c : ℕ, kind.lengths (fun N =>
      (index b N)^5 * count (miss R d A b c N) ≤
        2 * Fintype.card (Query (index b N) × Randomness coins b N c)) := by
  obtain ⟨c,hc⟩ := selector_to_batch _ _ kind hb _ (by omega) A hw
  refine ⟨c,Frequency.transfer hc ?_⟩
  filter_upwards [clock_growth hb c,eventually_ge_atTop (base b 2000),eventually_ge_atTop 1]
    with N hg hn hp
  intro hw'
  have h : Active b N := ⟨hb,hn⟩
  have hq : (index b N)^6 = index b N * (index b N)^5 := by ring
  exact direct_product id (R _ d) (embed d (Protocol.read d.val A b) N) hq
    (Nat.one_le_pow c N hp) hg (embed_success R h d _ c hw')

#print axioms selector_to_question
end
end Adjacent.Uniform
