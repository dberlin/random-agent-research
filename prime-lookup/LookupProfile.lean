module

public import LookupWeighted

@[expose] public section

namespace PrimeLookup

open Finset

variable {α ι : Type*} {p a T L U V : ℕ}

/-- Variables may repeat before the Boolean powers are reduced. -/
def bitMonomial (l : List α) (x : α → Bool) : ℤ :=
  (l.map fun i => ((x i).toNat : ℤ)).prod

/-- A finite sum of terms. A term needs only a lower bound `v` on the valuation
of its coefficient. Zero coefficients therefore require no special convention. -/
inductive DegreeProfile (p T L : ℕ) : ((α → Bool) → ℤ) → Prop where
  | term (c : ℤ) (l : List α) (v : ℕ) (hc : (p : ℤ) ^ v ∣ c)
      (hl : l.length ≤ T + v * L) : DegreeProfile p T L (fun x => c * bitMonomial l x)
  | add {F G : (α → Bool) → ℤ} (hF : DegreeProfile p T L F) (hG : DegreeProfile p T L G) :
      DegreeProfile p T L (fun x => F x + G x)

namespace DegreeProfile

variable {F G : (α → Bool) → ℤ}

theorem constant (c : ℤ) : DegreeProfile (α := α) p T L (fun _ => c) := by
  simpa [bitMonomial] using term (p := p) (T := T) (L := L) c ([] : List α) 0 (by simp) (by simp)

theorem input (i : α) : DegreeProfile p 1 0 (fun x => ((x i).toNat : ℤ)) := by
  simpa [bitMonomial] using term (p := p) (T := 1) (L := 0) 1 [i] 0 (by simp) (by simp)

theorem mono (hF : DegreeProfile p T L F) (hT : T ≤ U) (hL : L ≤ V) : DegreeProfile p U V F := by
  induction hF with
  | term c l v hc hl => exact term c l v hc (hl.trans (Nat.add_le_add hT (Nat.mul_le_mul_left v hL)))
  | add _ _ ih jh => exact ih.add jh

/-- A coefficient of order `v` can pay for `v * L` excess degree, even when
multiplying a whole polynomial rather than a single monomial. -/
theorem term_mul (hF : DegreeProfile p T L F) (c : ℤ) (l : List α) (v : ℕ)
    (hc : (p : ℤ) ^ v ∣ c) (hl : l.length + T ≤ U + v * L) :
    DegreeProfile p U L (fun x => c * bitMonomial l x * F x) := by
  induction hF with
  | term b k w hb hk =>
    have hd : (p : ℤ) ^ (v + w) ∣ c * b := by rw [pow_add]; exact mul_dvd_mul hc hb
    have he : (l ++ k).length ≤ U + (v + w) * L := by
      rw [List.length_append, add_mul]
      omega
    simpa only [bitMonomial, List.map_append, List.prod_append, mul_mul_mul_comm c b] using
      term (p := p) (T := U) (L := L) (c * b) (l ++ k) (v + w) hd he
  | add _ _ ih jh => simpa only [mul_add] using ih.add jh

theorem mul (hF : DegreeProfile p T L F) (hG : DegreeProfile p U L G) :
    DegreeProfile p (T + U) L (fun x => F x * G x) := by
  induction hF with
  | term c l v hc hl => exact hG.term_mul c l v hc (by omega)
  | add _ _ ih jh => simpa only [add_mul] using ih.add jh

theorem scale (hF : DegreeProfile p T L F) (c : ℤ) :
    DegreeProfile p T L (fun x => c * F x) := by
  simpa [bitMonomial] using hF.term_mul (U := T) c [] 0 (by simp) (by simp)

theorem sum (S : Finset ι) (f : ι → (α → Bool) → ℤ)
    (hf : ∀ i ∈ S, DegreeProfile p T L (f i)) :
    DegreeProfile p T L (fun x => ∑ i ∈ S, f i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using constant (α := α) (p := p) (T := T) (L := L) 0
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    exact (hf i (mem_insert_self _ _)).add (ih (fun j hj => hf j (mem_insert_of_mem hj)))

theorem prod (S : Finset ι) (f : ι → (α → Bool) → ℤ)
    (hf : ∀ i ∈ S, DegreeProfile p T L (f i)) :
    DegreeProfile p (T * S.card) L (fun x => ∏ i ∈ S, f i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using constant (α := α) (p := p) (T := 0) (L := L) 1
  | @insert i S hi ih =>
    simp only [prod_insert hi, card_insert_of_notMem hi, Nat.mul_succ, Nat.add_comm (T * S.card) T]
    exact (hf i (mem_insert_self _ _)).mul (ih (fun j hj => hf j (mem_insert_of_mem hj)))

private theorem budget {c : ℤ} {n : ℕ} (hL : 0 < L)
    (h : ∀ s : ℕ, T + s * L < n → (p : ℤ) ^ (s + 1) ∣ c) :
    ∃ v : ℕ, (p : ℤ) ^ v ∣ c ∧ n ≤ T + v * L := by
  have hex : ∃ v : ℕ, n ≤ T + v * L := ⟨n, (Nat.le_mul_of_pos_right n hL).trans (by omega)⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  cases he : Nat.find hex with
  | zero => simp
  | succ v => exact h v (lt_of_not_ge (Nat.find_min hex (show v < Nat.find hex by omega)))

/-- Substitute signed modular tests directly, with distinct pin indices but
no distinctness assumption on the functions supplied to those pins. -/
theorem modular (hp : p.Prime) (ha : 0 < a) (hL : L ≤ T) (g : ZMod (p ^ a) → ℤ)
    (w : ι → ℤ) (S : Finset ι) (c : ℤ) (f : ι → (α → Bool) → Bool)
    (hf : ∀ i ∈ S, DegreeProfile p T L (fun x => ((f i x).toNat : ℤ))) :
    DegreeProfile p (T * (p ^ a - 1)) (T * (p ^ a).totient)
      (fun x => g ((c : ZMod (p ^ a)) + ∑ i ∈ S, (w i : ZMod (p ^ a)) * (f i x).toNat)) := by
  obtain ⟨b, he, hd⟩ := modular_gate_expansion hp ha g w S c
  have hφ := Nat.totient_pos.mpr (pow_pos hp.pos a)
  have hnext := hL.trans (Nat.le_mul_of_pos_right T hφ)
  have eqn : (fun x => g ((c : ZMod (p ^ a)) + ∑ i ∈ S, (w i : ZMod (p ^ a)) * (f i x).toNat)) =
      fun x => ∑ R ∈ S.powerset, b R * ∏ i ∈ R, ((f i x).toNat : ℤ) :=
    funext fun x => he (fun i => f i x)
  rw [eqn]
  apply sum S.powerset (fun R x => b R * ∏ i ∈ R, ((f i x).toNat : ℤ))
  intro R hR
  obtain ⟨v, hv, hdeg⟩ := budget hφ (hd R)
  have hprod := prod R (fun i x => ((f i x).toNat : ℤ))
    (fun i hi => (hf i (mem_powerset.mp hR hi)).mono le_rfl hnext)
  have hbound : [].length (α := α) + T * R.card ≤ T * (p ^ a - 1) + v * (T * (p ^ a).totient) := by
    simpa only [List.length_nil, zero_add, mul_add, mul_left_comm T v] using Nat.mul_le_mul_left T hdeg
  simpa only [bitMonomial, List.map_nil, List.prod_nil, mul_one] using hprod.term_mul (b R) [] v hv hbound

private theorem bitMonomial_toFinset [DecidableEq α] (l : List α) (x : α → Bool) :
    bitMonomial l x = ∏ i ∈ l.toFinset, ((x i).toNat : ℤ) := by
  by_cases h : ∀ i ∈ l, x i = true
  · rw [Finset.prod_eq_one (fun i hi => by simp [h i (List.mem_toFinset.mp hi)])]
    apply List.prod_eq_one
    intro b hb
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
    simp [h i hi]
  push Not at h
  obtain ⟨i, hi, hx⟩ := h
  rw [Finset.prod_eq_zero (List.mem_toFinset.mpr hi) (by simp [hx])]
  exact List.prod_eq_zero (List.mem_map.mpr ⟨i, hi, by simp [hx]⟩)

/-- Collect like terms and reduce powers of bits. The divisibility formulation
also covers cancellations and coefficients that vanish identically. -/
theorem expansion [Fintype α] (hF : DegreeProfile p T L F) :
    ∃ b : Finset α → ℤ,
      (∀ x, F x = ∑ R : Finset α, b R * ∏ i ∈ R, ((x i).toNat : ℤ)) ∧
      ∀ R s, T + s * L < R.card → (p : ℤ) ^ (s + 1) ∣ b R := by
  classical
  induction hF with
  | term c l v hc hl =>
    refine ⟨fun R => if R = l.toFinset then c else 0, ?_, ?_⟩
    · intro x
      rw [sum_eq_single_of_mem l.toFinset (mem_univ _) (fun R _ hR => by simp [hR])]
      simp only [ite_true, bitMonomial_toFinset]
    intro R s hR
    by_cases he : R = l.toFinset
    · subst R
      have hsv : s < v := by
        by_contra! h
        have := Nat.mul_le_mul_right L h
        have := l.toFinset_card_le
        omega
      simpa only [ite_true] using (pow_dvd_pow (p : ℤ) (show s + 1 ≤ v from hsv)).trans hc
    · simp [he]
  | add _ _ ih jh =>
    obtain ⟨b, hb, hbd⟩ := ih
    obtain ⟨c, hc, hcd⟩ := jh
    refine ⟨fun R => b R + c R, ?_, fun R s hR => dvd_add (hbd R s hR) (hcd R s hR)⟩
    intro x
    simp only [hb, hc, add_mul, sum_add_distrib]

variable {β : Type*}

private theorem splitMonomial (l : List (α ⊕ β)) :
    ∃ (k : List α) (d : (β → Bool) → ℤ), k.length ≤ l.length ∧
      (k.length < l.length ∨ ∀ w, d w = 1) ∧
      ∀ z w, bitMonomial l (Sum.elim z w) = d w * bitMonomial k z := by
  induction l with
  | nil => exact ⟨[], fun _ => 1, le_rfl, Or.inr (fun _ => rfl), by simp [bitMonomial]⟩
  | cons i l ih =>
    obtain ⟨k, d, hk, hd, he⟩ := ih
    cases i with
    | inl i =>
      refine ⟨i :: k, d, Nat.succ_le_succ hk, hd.imp_left Nat.succ_lt_succ, ?_⟩
      intro z w
      simp only [bitMonomial, List.map_cons, List.prod_cons, Sum.elim_inl] at he ⊢
      rw [he, mul_left_comm]
    | inr i =>
      refine ⟨k, fun w => (w i).toNat * d w, by simp; omega, Or.inl (Nat.lt_succ_of_le hk), ?_⟩
      intro z w
      simp only [bitMonomial, List.map_cons, List.prod_cons, Sum.elim_inr] at he ⊢
      rw [he, mul_assoc]

/-- The unknown-input part saves one degree. This holds for every pair of
assignments of the unknown bits, not just comparison with the zero assignment. -/
theorem change_constants {H : (α ⊕ β → Bool) → ℤ} (hH : DegreeProfile p T L H)
    (w w' : β → Bool) : DegreeProfile p (T - 1) L
      (fun z => H (Sum.elim z w) - H (Sum.elim z w')) := by
  induction hH with
  | term c l v hc hl =>
    obtain ⟨k, d, _, hd, he⟩ := splitMonomial l
    rcases hd with hk | hd
    · simp only [he, ← mul_assoc, ← sub_mul, ← mul_sub]
      exact term (c * (d w - d w')) k v (dvd_mul_of_dvd_left hc _) (by omega)
    · simpa only [he, hd, sub_self] using constant (α := α) (p := p) (T := T - 1) (L := L) 0
  | add _ _ ih jh =>
    simp only [add_sub_add_comm]
    exact ih.add jh

end DegreeProfile

/-- Layers are listed from the output side downwards, excluding the output.
The empty list denotes the formal inputs from layers one and two. -/
def upperT (p : ℕ) : List ℕ+ → ℕ
  | [] => 1
  | a :: es => upperT p es * (p ^ (a : ℕ) - 1)

def upperL (p : ℕ) : List ℕ+ → ℕ
  | [] => 0
  | a :: es => upperT p es * (p ^ (a : ℕ)).totient

theorem upperT_pos (hp : p.Prime) (es : List ℕ+) : 0 < upperT p es := by
  induction es with
  | nil => exact Nat.zero_lt_one
  | cons a es ih =>
    have hq := Nat.one_lt_pow a.pos.ne' hp.one_lt
    exact Nat.mul_pos ih (show 0 < p ^ (a : ℕ) - 1 by omega)

theorem upperL_le_upperT (hp : p.Prime) (es : List ℕ+) : upperL p es ≤ upperT p es := by
  cases es with
  | nil => exact Nat.zero_le _
  | cons a es =>
    have h := Nat.totient_lt _ (Nat.one_lt_pow a.pos.ne' hp.one_lt)
    exact Nat.mul_le_mul_left _ (show (p ^ (a : ℕ)).totient ≤ p ^ (a : ℕ) - 1 by omega)

/-- Semantic generation of signals. A gate can use any finite set of pin
indices. Sharing requires no change to the grammar, since signals are functions. -/
inductive UpperSignal (p : ℕ) (α : Type*) : List ℕ+ → ((α → Bool) → Bool) → Prop where
  | input (i : α) : UpperSignal p α [] (fun x => x i)
  | constant (es : List ℕ+) (b : Bool) : UpperSignal p α es (fun _ => b)
  | compl {es f} (h : UpperSignal p α es f) : UpperSignal p α es (fun x => !(f x))
  | skip (a : ℕ+) {es f} (h : UpperSignal p α es f) : UpperSignal p α (a :: es) f
  | gate (a : ℕ+) {es : List ℕ+} {ι : Type} (g : ZMod (p ^ (a : ℕ)) → Bool)
      (w : ι → ℤ) (S : Finset ι) (c : ℤ) (f : ι → (α → Bool) → Bool)
      (hf : ∀ i ∈ S, UpperSignal p α es (f i)) :
      UpperSignal p α (a :: es) (fun x => g ((c : ZMod (p ^ (a : ℕ))) +
        ∑ i ∈ S, (w i : ZMod (p ^ (a : ℕ))) * (f i x).toNat))

theorem UpperSignal.profile (hp : p.Prime) {es : List ℕ+} {f : (α → Bool) → Bool}
    (hf : UpperSignal p α es f) :
    DegreeProfile p (upperT p es) (upperL p es) (fun x => ((f x).toNat : ℤ)) := by
  induction hf with
  | input i => exact DegreeProfile.input i
  | constant es b => exact DegreeProfile.constant _
  | @compl es f _ ih =>
    have he : (fun x => ((!(f x)).toNat : ℤ)) = fun x => 1 + (-1 : ℤ) * (f x).toNat := by
      funext x
      cases f x <;> simp
    rw [he]
    exact (DegreeProfile.constant 1).add (ih.scale (-1))
  | @skip a es f _ ih =>
    have hq := Nat.one_lt_pow a.pos.ne' hp.one_lt
    exact ih.mono (Nat.le_mul_of_pos_right _ (show 0 < p ^ (a : ℕ) - 1 by omega))
      ((upperL_le_upperT hp es).trans (Nat.le_mul_of_pos_right _ (Nat.totient_pos.mpr (pow_pos hp.pos _))))
  | @gate a es ι g w S c f _ ih =>
    exact DegreeProfile.modular hp a.pos (upperL_le_upperT hp es) (fun z => (g z).toNat) w S c f ih

/-- Lemma 3, before collecting like terms: the output is the signed affine
sum entering the final modular test, not the bit returned by that test. -/
theorem upper_affine_profile (hp : p.Prime) {es : List ℕ+} (w : ι → ℤ) (S : Finset ι)
    (c : ℤ) (f : ι → (α → Bool) → Bool) (hf : ∀ i ∈ S, UpperSignal p α es (f i)) :
    DegreeProfile p (upperT p es) (upperL p es) (fun x => c + ∑ i ∈ S, w i * (f i x).toNat) :=
  (DegreeProfile.constant c).add (DegreeProfile.sum S (fun i x => w i * (f i x).toNat)
    (fun i hi => ((hf i hi).profile hp).scale (w i)))

/-- Lemma 3 in multilinear form, with the degree condition for every digit. -/
theorem upper_affine_expansion [Fintype α] (hp : p.Prime) {es : List ℕ+} (w : ι → ℤ)
    (S : Finset ι) (c : ℤ) (f : ι → (α → Bool) → Bool) (hf : ∀ i ∈ S, UpperSignal p α es (f i)) :
    ∃ b : Finset α → ℤ,
      (∀ x, c + ∑ i ∈ S, w i * (f i x).toNat =
        ∑ R : Finset α, b R * ∏ i ∈ R, ((x i).toNat : ℤ)) ∧
      ∀ R s, upperT p es + s * upperL p es < R.card → (p : ℤ) ^ (s + 1) ∣ b R :=
  (upper_affine_profile hp w S c f hf).expansion

/-- In a row description only `α` must be finite: the unknown bits indexed
by `β` disappear after differencing, and every retained monomial saves a degree. -/
theorem upper_affine_change {β : Type*} [Fintype α] (hp : p.Prime) {es : List ℕ+}
    (w : ι → ℤ) (S : Finset ι) (c : ℤ) (f : ι → (α ⊕ β → Bool) → Bool)
    (hf : ∀ i ∈ S, UpperSignal p (α ⊕ β) es (f i)) (u u' : β → Bool) :
    ∃ b : Finset α → ℤ,
      (∀ z, (c + ∑ i ∈ S, w i * (f i (Sum.elim z u)).toNat) -
        (c + ∑ i ∈ S, w i * (f i (Sum.elim z u')).toNat) =
        ∑ R : Finset α, b R * ∏ i ∈ R, ((z i).toNat : ℤ)) ∧
      ∀ R s, upperT p es + s * upperL p es - 1 < R.card → (p : ℤ) ^ (s + 1) ∣ b R := by
  obtain ⟨b, he, hd⟩ := ((upper_affine_profile hp w S c f hf).change_constants u u').expansion
  refine ⟨b, he, fun R s hR => hd R s ?_⟩
  have := upperT_pos hp es
  omega

end PrimeLookup
