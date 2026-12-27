module

public import WRank

@[expose] public section

/-! Low-degree syzygy rigidity over an arbitrary field.

We work coefficientwise. Each output exponent determines its outer multidegree
and hence the order to use in that component. Rather than materializing a
family of projections, we eliminate the highest weight across all components;
a Koszul move stays in a single multidegree. At a tie we count all remaining
input monomials of that weight, so we need no auxiliary monomial order. -/

namespace WeakRank
open MvPolynomial Finset
noncomputable section

variable {K : Type*} [Field K] {m r d : ℕ}

namespace Rigid

abbrev Exp (m r : ℕ) := Var m r →₀ ℕ
abbrev Grade (m : ℕ) := (Fin m →₀ ℕ) × (Fin m →₀ ℕ)

def piece (a : Ix m) (k : Fin r) : Exp m r :=
  Finsupp.single (.inl (a.1,k)) 1 + Finsupp.single (.inr (k,a.2)) 1

@[simp] theorem degree_piece (a : Ix m) (k : Fin r) : (piece a k).degree = 2 := by
  simp [piece]

theorem gram_eq (K : Type*) [Field K] (r : ℕ) (a : Ix m) :
    gram K r a.1 a.2 = ∑ k : Fin r, monomial (piece a k) 1 := by
  simp [gram, x, y, X, piece]

def outer : Exp m r →+ Grade m := Finsupp.weight fun v : Var m r =>
  match v with
  | .inl (i,_) => (Finsupp.single i 1, 0)
  | .inr (_,j) => (0, Finsupp.single j 1)

def mark (a : Ix m) : Grade m := (Finsupp.single a.1 1, Finsupp.single a.2 1)

@[simp] theorem outer_piece (a : Ix m) (k : Fin r) : outer (piece a k) = mark a := by
  simp [piece, outer, Finsupp.weight_single, mark, Prod.mk_add_mk]

theorem degree_outer (e : Exp m r) : (outer e).1.degree + (outer e).2.degree = e.degree := by
  induction e using Finsupp.induction with
  | zero => simp
  | single_add v c e _ _ ih =>
    rw [map_add, Prod.fst_add, Prod.snd_add, map_add, map_add, map_add]
    have h : (outer (Finsupp.single v c)).1.degree + (outer (Finsupp.single v c)).2.degree =
        (Finsupp.single v c).degree := by
      rcases v with ⟨i,k⟩ | ⟨k,j⟩ <;> simp [outer, Finsupp.weight_single]
    omega

private theorem support_count (v : Fin m →₀ ℕ) : v.support.card ≤ v.degree := by
  rw [Finsupp.degree_apply]
  calc
    _ = ∑ _i ∈ v.support, 1 := by simp
    _ ≤ _ := sum_le_sum fun _ h => Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp h)

def number (v : Fin m →₀ ℕ) (i : Fin m) : ℕ :=
  if h : i ∈ v.support then (Fintype.equivFin v.support ⟨i,h⟩).val else 0

private theorem number_lt {v : Fin m →₀ ℕ} {i : Fin m} (h : i ∈ v.support) :
    number v i < v.degree := by
  rw [number, dite_eq_left h]
  have e : Fintype.card v.support ≤ v.degree := by rw [Fintype.card_coe]; exact support_count v
  exact lt_of_lt_of_le (Fin.isLt _) e

private theorem number_inj {v : Fin m →₀ ℕ} {i j : Fin m} (hi : i ∈ v.support)
    (hj : j ∈ v.support) (h : number v i = number v j) : i = j := by
  rw [number, number, dite_eq_left hi, dite_eq_left hj] at h
  exact congrArg Subtype.val ((Fintype.equivFin v.support).injective (Fin.ext h))

def live (D : Grade m) (a : Ix m) := a.1 ∈ D.1.support ∧ a.2 ∈ D.2.support

theorem live_mark (D : Grade m) (a : Ix m) : live (D + mark a) a := by
  simp [live, mark]

/-- Row and column numbers start at zero. -/
def slot (D : Grade m) (a : Ix m) := number D.1 a.1 + number D.2 a.2

theorem slot_lt (hd : d < r) {e : Exp m r} (he : e.degree = d) (a : Ix m) :
    slot (outer e + mark a) a < r := by
  have h := live_mark (outer e) a
  have hi := number_lt h.1
  have hj := number_lt h.2
  have hdeg : (outer e + mark a).1.degree + (outer e + mark a).2.degree = d+2 := by
    simp only [mark, Prod.fst_add, Prod.snd_add, map_add, Finsupp.degree_single]
    have := degree_outer e; omega
  unfold slot; omega

/-- Weights are compared only in a fixed degree. Adding a common constant
to all variable weights would not affect any comparison. -/
def wt (D : Grade m) : Var m r → ℕ
  | .inl (i,k) => r^2 - k.val^2 + 2 * number D.1 i * k.val
  | .inr (k,j) => 2 * number D.2 j * k.val

def weight (D : Grade m) : Exp m r →+ ℕ := Finsupp.weight (wt D)

def peak (D : Grade m) (a : Ix m) (r : ℕ) := r^2 + (slot D a)^2

theorem piece_weight (D : Grade m) (a : Ix m) (k : Fin r) :
    weight D (piece a k) + k.val^2 = r^2 + 2 * slot D a * k.val := by
  have h : k.val^2 ≤ r^2 := by gcongr; exact k.isLt.le
  simp only [weight, piece, map_add, Finsupp.weight_single, one_smul, wt, slot]
  linear_combination Nat.sub_add_cancel h

theorem maximizer (D : Grade m) (a : Ix m) (k : Fin r) :
    (weight D (piece a k) = peak D a r ∧ k.val = slot D a) ∨
      weight D (piece a k) < peak D a r := by
  have e := piece_weight D a k
  unfold peak
  rcases lt_trichotomy k.val (slot D a) with h | h | h
  · right
    obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_lt h
    rw [hu] at e ⊢; nlinarith
  · left; exact ⟨by rw [h] at e; nlinarith, h⟩
  · right
    obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_lt h
    rw [hu] at e; nlinarith

/-- The weight of the leading product of `X^e` with the indicated generator. -/
def score (a : Ix m) (e : Exp m r) :=
  weight (outer e + mark a) e + peak (outer e + mark a) a r

def value (M : Exp m r) := weight (outer M) M

theorem leading (a : Ix m) (e : Exp m r) (k : Fin r) :
    (value (e + piece a k) = score a e ∧ k.val = slot (outer (e + piece a k)) a) ∨
      value (e + piece a k) < score a e := by
  simp only [value, score, map_add, outer_piece]
  rcases maximizer (outer e + mark a) a k with ⟨h, hk⟩ | h
  · exact .inl ⟨congrArg (_ + ·) h, hk⟩
  · exact .inr (by omega)

/-- The peak pieces of two different live pairs share no variable. -/
theorem coprime {D : Grade m} {a b : Ix m} {k l : Fin r} (ha : live D a) (hb : live D b)
    (hk : k.val = slot D a) (hl : l.val = slot D b) (hne : a ≠ b) (v : Var m r) :
    piece a k v = 0 ∨ piece b l v = 0 := by
  have hx : (a.1,k) ≠ (b.1,l) := by
    rintro h
    obtain ⟨e,f⟩ := Prod.mk.inj h
    apply hne; refine Prod.ext e (number_inj ha.2 hb.2 ?_)
    unfold slot at hk hl; rw [e,f] at hk; omega
  have hy : (k,a.2) ≠ (l,b.2) := by
    rintro h
    obtain ⟨f,e⟩ := Prod.mk.inj h
    apply hne; refine Prod.ext (number_inj ha.1 hb.1 ?_) e
    unfold slot at hk hl; rw [e,f] at hk; omega
  cases v with
  | inl p =>
    by_cases h : (a.1,k) = p
    · subst p; right; simp [piece, hx.symm]
    · left; simp [piece, h]
  | inr p =>
    by_cases h : (k,a.2) = p
    · subst p; right; simp [piece, hy.symm]
    · left; simp [piece, h]

/-- The residual monomial at a collision. -/
theorem factor {a b : Ix m} {k l : Fin r} {e f M : Exp m r}
    (h₁ : e + piece a k = M) (h₂ : f + piece b l = M)
    (hk : k.val = slot (outer M) a) (hl : l.val = slot (outer M) b) (hne : a ≠ b) :
    ∃ t : Exp m r, e = t + piece b l ∧ f = t + piece a k := by
  have ha : live (outer M) a := by rw [← h₁, map_add, outer_piece]; exact live_mark ..
  have hb : live (outer M) b := by rw [← h₂, map_add, outer_piece]; exact live_mark ..
  have le : piece b l ≤ e := by
    intro v
    have ev := DFunLike.congr_fun (h₁.trans h₂.symm) v
    simp only [Finsupp.add_apply] at ev
    rcases coprime ha hb hk hl hne v with h | h <;> omega
  obtain ⟨t, ht⟩ := exists_add_of_le le
  refine ⟨t, ht.trans (add_comm _ _), ?_⟩
  refine add_right_cancel (show f + piece b l = t + piece a k + piece b l from ?_)
  rw [h₂, ← h₁, ht]; ac_rfl

variable {q : Ix m → Poly K m r} {a b : Ix m} {e f M t : Exp m r} {k l : Fin r}

def bounded (q : Ix m → Poly K m r) (N : ℕ) :=
  ∀ a e, (q a).coeff e ≠ 0 → score a e ≤ N

def relation (q : Ix m → Poly K m r) := ∑ a, q a * gram K r a.1 a.2

/-- A contribution at the maximum weight has to come from the peak of its
own generator in the same component. -/
theorem forced (h : bounded q (value M))
    (hn : (q a * monomial (piece a k) 1).coeff M ≠ 0) :
    ∃ e, (q a).coeff e ≠ 0 ∧ e + piece a k = M ∧ score a e = value M ∧
      k.val = slot (outer M) a := by
  rw [coeff_mul_monomial'] at hn
  split at hn
  next le =>
    rw [mul_one] at hn
    have he := tsub_add_cancel_of_le le
    have lim := h _ _ hn
    have p := leading a (M - piece a k) k
    rw [he] at p
    exact ⟨_, hn, he, by omega, by omega⟩
  next => exact (hn rfl).elim

theorem partner (h : bounded q (value M)) (hz : relation q = 0)
    (he : (q a).coeff e ≠ 0) (hM : e + piece a k = M) (hk : k.val = slot (outer M) a) :
    ∃ b f l, a ≠ b ∧ (q b).coeff f ≠ 0 ∧ f + piece b l = M ∧
      score b f = value M ∧ l.val = slot (outer M) b := by
  have main : (q a * gram K r a.1 a.2).coeff M ≠ 0 := by
    rw [gram_eq K r a, mul_sum, coeff_sum, sum_eq_single_of_mem k (mem_univ _)]
    · rw [← hM, coeff_mul_monomial, mul_one]; exact he
    · intro l _ hl
      by_contra ne
      obtain ⟨_, _, _, _, hl'⟩ := forced h ne
      exact hl (Fin.ext (hl'.trans hk.symm))
  have ex : ∃ b, a ≠ b ∧ (q b * gram K r b.1 b.2).coeff M ≠ 0 := by
    by_contra! henn
    apply main
    have z := congrArg (fun p : Poly K m r => p.coeff M) hz
    dsimp only [relation] at z
    rw [coeff_sum, sum_eq_single_of_mem a (mem_univ _) (fun b _ hb => henn b hb.symm)] at z
    simpa using z
  obtain ⟨b,hb,hne⟩ := ex
  rw [gram_eq K r b, mul_sum, coeff_sum] at hne
  obtain ⟨l,_,hl⟩ := exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨f,hf,eq,sc,hl'⟩ := forced h hl
  exact ⟨b,f,l,hb,hf,eq,sc,hl'⟩

/-- The coefficient placed in a single coordinate by a Koszul move. -/
def shift (t : Exp m r) (c : K) (b : Ix m) := monomial t c * gram K r b.1 b.2

theorem shift_coeff (t : Exp m r) (c : K) (b : Ix m) (e : Exp m r) :
    (shift t c b).coeff e = ∑ k : Fin r, if t + piece b k = e then c else 0 := by
  rw [shift, gram_eq K r b, mul_sum, coeff_sum]
  simp only [monomial_mul_monomial, mul_one, coeff_monomial]

theorem shift_main (t : Exp m r) (c : K) (b : Ix m) (l : Fin r) :
    (shift t c b).coeff (t + piece b l) = c := by
  rw [shift_coeff, sum_eq_single_of_mem l (mem_univ _)]
  · simp
  intro k _ h
  refine ite_eq_right fun eq => h ?_
  have p := add_left_cancel eq
  have e := DFunLike.congr_fun p (.inl (b.1,k))
  simp [piece, Finsupp.single_apply] at e
  exact e.symm

theorem shift_lower {c : K} {u : Exp m r} (ne : (shift t c b).coeff u ≠ 0)
    (hl : l.val = slot (outer (t + piece b l) + mark a) b) (hu : u ≠ t + piece b l) :
    score a u < score a (t + piece b l) := by
  rw [shift_coeff] at ne
  obtain ⟨j,_,hj⟩ := exists_ne_zero_of_sum_ne_zero ne
  split at hj
  next eq =>
    subst u
    let D := outer (t + piece b l) + mark a
    have e : outer (t + piece b j) + mark a = D := by simp [D]
    have main : weight D (piece b l) = peak D b r := by
      have p := piece_weight D b l
      change l.val = slot D b at hl
      rw [hl] at p; unfold peak; nlinarith
    have low : weight D (piece b j) < peak D b r := by
      rcases maximizer D b j with ⟨_,h⟩ | h
      · exact (hu (by rw [show j = l from Fin.ext (h.trans hl.symm)])).elim
      · exact h
    unfold score
    rw [e]
    change weight D (t + piece b j) + peak D a r < weight D (t + piece b l) + peak D a r
    rw [map_add, map_add, main]; omega
  next => exact (hj rfl).elim

theorem shift_hom {c : K} (ht : t.degree + 2 = d) (b : Ix m) :
    (shift t c b).IsHomogeneous d := by
  rw [shift, gram_eq K r b, ← ht]
  apply IsHomogeneous.mul (isHomogeneous_monomial c rfl)
  exact IsHomogeneous.sum _ _ _ fun k _ => isHomogeneous_monomial _ (degree_piece b k)

def move (a b : Ix m) (t : Exp m r) (c : K) (i : Ix m) : Poly K m r :=
  (if i = a then shift t c b else 0) - (if i = b then shift t c a else 0)

theorem move_relation (a b : Ix m) (t : Exp m r) (c : K) : relation (move a b t c) = 0 := by
  simp only [relation, move, sub_mul, ite_mul, zero_mul, sum_sub_distrib, sum_ite_eq',
    mem_univ, ↓reduceIte, shift]
  ring

theorem move_koszul (hne : a ≠ b) (ht : t.degree + 2 = d) (c : K) :
    Koszul r d (move a b t c) := by
  let p := monomial t c
  let row := fun (i j : Ix m) => if i = a ∧ j = b then p else 0
  refine ⟨fun i j => row i j - row j i, ?_, ?_, ?_, ?_, ?_⟩
  · have hom (i j : Ix m) : (row i j).IsHomogeneous (d-2) := by
      unfold row; split
      · exact isHomogeneous_monomial c (by omega)
      · exact isHomogeneous_zero _ _ _
    exact fun i j => (hom i j).sub (hom j i)
  · intro _ _ h; omega
  · intro i j; exact (neg_sub (row j i) (row i j)).symm
  · intro i; exact sub_self _
  · intro i
    simp only [row, sub_mul, sum_sub_distrib, ite_mul, zero_mul]
    by_cases hi : i = a
    · subst i; simp [move, hne, p, shift]
    by_cases hj : i = b
    · subst i; simp [move, hne.symm, p, shift]
    simp [move, hi, hj]

theorem restore {u : Ix m → Poly K m r} (hu : Koszul r d u)
    (hres : Koszul r d (q - u)) : Koszul r d q := by
  obtain ⟨c,hc,hc0,hcs,hcd,ec⟩ := hu
  obtain ⟨f,hf,hf0,hfs,hfd,ef⟩ := hres
  refine ⟨fun i j => f i j + c i j, fun i j => (hf i j).add (hc i j),
    fun i j h => by simp only [hf0 i j h, hc0 i j h, add_zero], ?_, ?_, ?_⟩
  · intro i j; dsimp only; rw [hfs i j, hcs i j, neg_add]
  · intro i; simp only [hfd, hcd, add_zero]
  · intro i
    simp only [add_mul, sum_add_distrib, ← ef i, ← ec i, Pi.sub_apply, sub_add_cancel]

/-- One cancellation. Above or at the cut weight the new support is
contained in the old support minus the chosen term. In particular a change
to the second coordinate cannot introduce a fresh tie. -/
theorem eliminate {N : ℕ} (hd : d < r) (hq : ∀ a, (q a).IsHomogeneous d)
    (hz : relation q = 0) (h : bounded q N) (he : (q a).coeff e ≠ 0) (hn : score a e = N) :
    ∃ q' : Ix m → Poly K m r, (∀ i, (q' i).IsHomogeneous d) ∧ relation q' = 0 ∧
      (Koszul r d q' → Koszul r d q) ∧
      ∀ i u, (q' i).coeff u ≠ 0 → N ≤ score i u → (q i).coeff u ≠ 0 ∧ (i,u) ≠ (a,e) := by
  have deg : e.degree = d := by
    by_contra g
    exact he ((hq a).coeff_eq_zero g)
  let k : Fin r := ⟨slot (outer e + mark a) a, slot_lt hd deg a⟩
  let M := e + piece a k
  have hk : k.val = slot (outer M) a := by simp [M,k]
  have val : value M = N := by
    have eq : weight (outer M) (piece a k) = peak (outer M) a r := by
      have w := piece_weight (outer M) a k
      rw [hk] at w; unfold peak; nlinarith
    rw [← hn, value]
    change weight (outer M) (e + piece a k) = _
    rw [map_add, eq]
    simp [score, M]
  obtain ⟨b,f,l,hab,hf,eq,hfN,hl⟩ := partner (M := M) (by rwa [val]) hz he rfl hk
  obtain ⟨t,et,ft⟩ := factor (M := M) (e := e) rfl eq hk hl hab
  have ht : t.degree + 2 = d := by rw [et, map_add, degree_piece] at deg; exact deg
  let c := (q a).coeff e
  let v := move a b t c
  refine ⟨q - v, ?_, ?_, restore (move_koszul hab ht c), ?_⟩
  · intro i
    rw [Pi.sub_apply]
    apply (hq i).sub
    unfold v move
    apply IsHomogeneous.sub
    · split
      · exact shift_hom ht b
      · exact isHomogeneous_zero _ _ _
    · split
      · exact shift_hom ht a
      · exact isHomogeneous_zero _ _ _
  · simp only [relation, Pi.sub_apply, sub_mul, sum_sub_distrib]
    exact (show relation q - relation v = 0 by rw [hz, show relation v = 0 from move_relation .., sub_zero])
  · intro i u hu hi
    by_cases ia : i = a
    · subst i
      simp only [Pi.sub_apply, v, move, ↓reduceIte, ite_eq_right hab, sub_zero] at hu
      have ue : u ≠ e := by
        intro ue
        rw [ue] at hu
        have hmain : (shift t c b).coeff e = c := by rw [et, shift_main]
        exact hu (by simp [hmain, c])
      have z : (shift t c b).coeff u = 0 := by
        by_contra nz
        have hl' : l.val = slot (outer (t + piece b l) + mark a) b := by
          rw [← et]; simpa only [M, map_add, outer_piece] using hl
        have low := shift_lower nz hl' (by rwa [← et])
        rw [← et] at low; omega
      exact ⟨by simpa [z] using hu, fun h' => ue (Prod.mk.inj h').2⟩
    refine ⟨?_, fun h' => ia (Prod.mk.inj h').1⟩
    by_cases ib : i = b
    · subst i
      by_cases uf : u = f
      · rwa [uf]
      have z : (shift t c a).coeff u = 0 := by
        by_contra nz
        have hk' : k.val = slot (outer (t + piece a k) + mark b) a := by
          rw [← ft]; rw [← eq, map_add, outer_piece] at hk; exact hk
        have low := shift_lower nz hk' (by rwa [← ft])
        rw [← ft] at low; omega
      simpa [v, move, hab.symm, z] using hu
    simpa [v, move, ia, ib] using hu

def terms (q : Ix m → Poly K m r) : Finset (Ix m × Exp m r) :=
  univ.biUnion fun a => (q a).support.image fun e => (a,e)

theorem in_terms (ne : (q a).coeff e ≠ 0) : (a,e) ∈ terms q :=
  mem_biUnion.mpr ⟨a, mem_univ _, mem_image.mpr ⟨e, MvPolynomial.mem_support_iff.mpr ne, rfl⟩⟩

theorem below (hd : d < r) (N : ℕ) (q : Ix m → Poly K m r)
    (hq : ∀ a, (q a).IsHomogeneous d) (hz : relation q = 0)
    (lim : ∀ a e, (q a).coeff e ≠ 0 → score a e < N) : Koszul r d q := by
  induction N generalizing q with
  | zero =>
    refine ⟨fun _ _ => 0, fun _ _ => isHomogeneous_zero _ _ _, by simp, by simp, by simp, ?_⟩
    intro i
    have h : q i = 0 := by
      by_contra ne
      obtain ⟨e,he⟩ := exists_coeff_ne_zero ne
      exact (Nat.not_lt_zero _) (lim i e he)
    simp [h]
  | succ N ih =>
    suffices aux : ∀ P : Finset (Ix m × Exp m r), ∀ p : Ix m → Poly K m r,
        (∀ a, (p a).IsHomogeneous d) → relation p = 0 → bounded p N →
        (∀ a e, (p a).coeff e ≠ 0 → score a e = N → (a,e) ∈ P) → Koszul r d p by
      exact aux (terms q) q hq hz (fun a e ne => Nat.le_of_lt_succ (lim a e ne))
        fun _ _ ne _ => in_terms ne
    intro P
    induction P using Finset.strongInductionOn with
    | _ P descend =>
      intro p hp hrel b top
      by_cases h : ∀ a e, (p a).coeff e ≠ 0 → score a e < N
      · exact ih p hp hrel h
      push Not at h
      obtain ⟨a,e,he,ge⟩ := h
      have hn := le_antisymm (b a e he) ge
      obtain ⟨p',hp',hr',back,shr⟩ := eliminate hd hp hrel b he hn
      refine back (descend (P.erase (a,e)) (erase_ssubset (top a e he hn)) p' hp' hr' ?_ ?_)
      · intro i u hu
        rcases lt_or_ge (score i u) N with hlt | hge
        · exact hlt.le
        exact b i u (shr i u hu hge).1
      · intro i u hu huN
        obtain ⟨hnz,hne⟩ := shr i u hu huN.ge
        exact mem_erase.mpr ⟨hne, top i u hnz huN⟩

end Rigid

/-- Theorem 2 (syzygy rigidity), with an explicit zero diagonal also in characteristic two. -/
theorem rigidity {d : ℕ} (hd : d < r) (q : Ix m → Poly K m r)
    (hq : ∀ a, (q a).IsHomogeneous d)
    (hz : ∑ a : Ix m, q a * gram K r a.1 a.2 = 0) : Koszul r d q := by
  let w := fun z : Ix m × Rigid.Exp m r => Rigid.score z.1 z.2
  refine Rigid.below hd ((Rigid.terms q).sup w + 1) q hq hz ?_
  intro a e he
  have mem : (a,e) ∈ Rigid.terms q := Rigid.in_terms (q := q) (a := a) (e := e) he
  have le : w (a,e) ≤ (Rigid.terms q).sup w := Finset.le_sup (f := w) mem
  exact Nat.lt_succ_of_le le

#check rigidity
#print axioms rigidity

end
end WeakRank
