module
public import Defs
public import FO4
public import TransferGraph
public import Mathlib.Data.Fintype.Perm

/-!
# Converse (YES-Direction) Transfer for the Bijective `m`-Pebble Game (`m ≥ 4`)

This file proves the converse transfer theorem `yes_transfer`: for every `m ≥ 4`,
if Duplicator wins the uncolored bijective `m`-pebble game on
`(transferGraph G₀ L P hL hP, transferGraph G₁ L P hL hP)`, then Duplicator wins
the colored bijective `m`-pebble game on `(G₀.toSimpleGraph, G₁.toSimpleGraph)`.
-/

@[expose] public section

namespace WlTransfer

/-! ### Section 1: General Degree-2 Path and Deterministic Chain Lemmas -/

section Deg2Chains

variable {V : Type*}

/-- There exists a path of length `t` from `x` to `y` whose internal vertices all have degree `2`. -/
def Deg2Path [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) (x y : V) : Prop :=
  ∃ p : G.Walk x y, p.IsPath ∧ p.length = t ∧ ∀ v ∈ p.support.tail.dropLast, G.degree v = 2

private lemma mem_tail_dropLast_of_mem_ne' {α : Type*} :
    ∀ (l : List α) {u v w : α},
      l.head? = some u → l.getLast? = some v → w ∈ l → w ≠ u → w ≠ v →
      w ∈ l.tail.dropLast
  | [], _, _, _, hhead, _, _, _, _ => by simp at hhead
  | [a], u, _, w, hhead, _, hmem, hwu, _ => by
      simp at hhead hmem
      exact absurd (hmem.trans hhead) hwu
  | a :: b :: rest, u, v, w, hhead, hlast, hmem, hwu, hwv => by
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      have hw' : w ∈ b :: rest := by
        rcases List.mem_cons.mp hmem with rfl | h
        · exact absurd rfl hwu
        · exact h
      have hlast' : (b :: rest).getLast (List.cons_ne_nil b rest) = v := by
        have : (a :: b :: rest).getLast? = some ((b :: rest).getLast (List.cons_ne_nil b rest)) := by
          rw [List.getLast?_eq_some_getLast (List.cons_ne_nil a (b :: rest))]
          rfl
        rw [this] at hlast
        exact Option.some.inj hlast
      have hsplit : (b :: rest).dropLast ++ [(b :: rest).getLast (List.cons_ne_nil b rest)] =
          b :: rest := List.dropLast_append_getLast (List.cons_ne_nil b rest)
      rw [← hsplit, List.mem_append, List.mem_singleton, hlast'] at hw'
      rcases hw' with h | h
      · simpa using h
      · exact absurd h hwv

private lemma isPath_internal_ne_endpoints' {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hp : p.IsPath) {w : V} (hw : w ∈ p.support.tail.dropLast) :
    w ≠ u ∧ w ≠ v := by
  have hnodup : p.support.Nodup := hp.support_nodup
  cases p with
  | nil => simp at hw
  | @cons _ b _ h q =>
      simp only [SimpleGraph.Walk.support_cons, List.tail_cons] at hw hnodup
      have hw_q : w ∈ q.support := List.mem_of_mem_dropLast hw
      have hwu : w ≠ u := fun h => by
        subst h
        exact (List.nodup_cons.mp hnodup).1 hw_q
      have hqnodup : q.support.Nodup := (List.nodup_cons.mp hnodup).2
      have hsplit : q.support.dropLast ++ [q.support.getLast (SimpleGraph.Walk.support_ne_nil q)] =
          q.support := List.dropLast_append_getLast (SimpleGraph.Walk.support_ne_nil q)
      rw [← hsplit, SimpleGraph.Walk.getLast_support] at hqnodup
      have hwv : w ≠ v := fun h => by
        subst h
        have hdisj := (List.nodup_append.mp hqnodup).2.2
        exact hdisj w hw w (List.mem_singleton_self w) rfl
      exact ⟨hwu, hwv⟩

/-- Any degree-2-internal walk between distinct vertices can be bypassed to a `Deg2Path`
of positive length at most the original length. -/
lemma deg2Path_of_walk [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {x y : V} (hne : x ≠ y) {s : ℕ}
    (q : G.Walk x y) (hqlen : q.length = s)
    (hqdeg : ∀ v ∈ q.support.tail.dropLast, G.degree v = 2) :
    ∃ s', 1 ≤ s' ∧ s' ≤ s ∧ Deg2Path G s' x y := by
  let p := q.bypass
  have hppath : p.IsPath := q.bypass_isPath
  have hple : p.length ≤ s := hqlen ▸ q.length_bypass_le_length
  have hppos : 1 ≤ p.length := by
    by_contra h0
    have hp0 : p.length = 0 := by omega
    exact hne (SimpleGraph.Walk.eq_of_length_eq_zero hp0)
  have hpdeg : ∀ v ∈ p.support.tail.dropLast, G.degree v = 2 := by
    intro v hv
    have ⟨hvx, hvy⟩ := isPath_internal_ne_endpoints' p hppath hv
    have hv_in_p : v ∈ p.support := List.mem_of_mem_tail (List.mem_of_mem_dropLast hv)
    have hv_in_q : v ∈ q.support := q.support_bypass_subset_support hv_in_p
    have hhead : q.support.head? = some x := by cases q <;> rfl
    have hlast : q.support.getLast? = some y := by
      rw [List.getLast?_eq_some_getLast (SimpleGraph.Walk.support_ne_nil q),
        SimpleGraph.Walk.getLast_support]
    exact hqdeg v (mem_tail_dropLast_of_mem_ne' q.support hhead hlast hv_in_q hvx hvy)
  exact ⟨p.length, hppos, hple, ⟨p, hppath, rfl, hpdeg⟩⟩

/-- Characterization of `FO4.link` purely in terms of `Deg2Path`. -/
lemma eval_link_iff_deg2Path [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (t : ℕ) (ht : 1 ≤ t) (x y : Fin 4) (hxy : x ≠ y) (env : Fin 4 → V) :
    (FO4.link t x y).eval G env ↔
      env x ≠ env y ∧
      Deg2Path G t (env x) (env y) ∧
      ∀ s : ℕ, 1 ≤ s → s < t → ¬ Deg2Path G s (env x) (env y) := by
  rw [FO4.eval_link G t ht x y hxy env]
  constructor
  · rintro ⟨hne, hp, hmin⟩
    refine ⟨hne, hp, fun s hs1 hst ⟨q, _, hqlen, hqdeg⟩ => hmin s hs1 hst ⟨q, hqlen, hqdeg⟩⟩
  · rintro ⟨hne, hp, hmin⟩
    refine ⟨hne, hp, fun s hs1 hst ⟨q, hqlen, hqdeg⟩ => ?_⟩
    obtain ⟨s', hs'1, hs'le, hp'⟩ := deg2Path_of_walk hne q hqlen hqdeg
    exact hmin s' hs'1 (by omega) hp'

/-- If `v` has degree `2` and two distinct neighbors `a ≠ b`, then every neighbor of `v`
is either `a` or `b`. -/
lemma adj_eq_or_eq_of_degree_eq_two [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {v a b w : V} (hdeg : G.degree v = 2) (ha : G.Adj v a) (hb : G.Adj v b)
    (hab : a ≠ b) (hw : G.Adj v w) : w = a ∨ w = b := by
  have hsub : ({a, b} : Finset V) ⊆ G.neighborFinset v := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rw [G.mem_neighborFinset]
    rcases hz with rfl | rfl
    · exact ha
    · exact hb
  have hcard : (G.neighborFinset v).card ≤ ({a, b} : Finset V).card := by
    rw [G.card_neighborFinset_eq_degree, hdeg, Finset.card_pair hab]
  have heq : ({a, b} : Finset V) = G.neighborFinset v :=
    Finset.eq_of_subset_of_card_le hsub hcard
  have hwmem : w ∈ ({a, b} : Finset V) := by
    rw [heq, G.mem_neighborFinset]; exact hw
  simpa using hwmem

/-- Every internal vertex `p.getVert i` (`0 < i < p.length`) lies in `p.support.tail.dropLast`. -/
lemma getVert_mem_support_tail_dropLast {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) {i : ℕ} (hi0 : 0 < i) (hi1 : i < p.length) :
    p.getVert i ∈ p.support.tail.dropLast := by
  have hlen_supp : p.support.length = p.length + 1 := SimpleGraph.Walk.length_support p
  have hlen_tail : p.support.tail.length = p.length := by rw [List.length_tail, hlen_supp]; omega
  have hlen_dl : p.support.tail.dropLast.length = p.length - 1 := by
    rw [List.length_dropLast, hlen_tail]
  have hget : p.getVert i = p.support.tail.dropLast[i - 1]'(by omega) := by
    rw [SimpleGraph.Walk.getVert_eq_support_getElem p (by omega),
        List.getElem_dropLast (i := i - 1) (h := by omega),
        List.getElem_tail]
    congr 1; omega
  rw [hget]
  exact List.getElem_mem (by omega)

/-- Distinct indices in a path give distinct vertices. -/
lemma isPath_getVert_ne {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hp : p.IsPath) {i j : ℕ}
    (hi : i ≤ p.length) (hj : j ≤ p.length) (hne : i ≠ j) :
    p.getVert i ≠ p.getVert j := by
  intro heq
  rw [SimpleGraph.Walk.getVert_eq_support_getElem p hi,
      SimpleGraph.Walk.getVert_eq_support_getElem p hj] at heq
  have hnodup := List.nodup_iff_injective_getElem.mp hp.support_nodup
  have hlen := SimpleGraph.Walk.length_support p
  have hidx := hnodup (a₁ := ⟨i, by omega⟩) (a₂ := ⟨j, by omega⟩) heq
  exact hne (congrArg Fin.val hidx)

/-- Build a walk along a chain `c : Fin (k + 1) → V` starting from index `m ≤ k`. -/
def chainWalkFrom {G : SimpleGraph V} {k : ℕ} (c : Fin (k + 1) → V)
    (hadj : ∀ i : Fin k, G.Adj (c i.castSucc) (c i.succ)) :
    ∀ (m : ℕ) (hm : m ≤ k), G.Walk (c ⟨m, by omega⟩) (c ⟨k, by omega⟩)
  | m, hm =>
      if hlt : m < k then
        SimpleGraph.Walk.cons (hadj ⟨m, hlt⟩) (chainWalkFrom c hadj (m + 1) (by omega))
      else
        have heq : m = k := by omega
        SimpleGraph.Walk.copy SimpleGraph.Walk.nil (by congr 1; exact Fin.ext heq.symm) rfl
termination_by m => k - m

lemma chainWalkFrom_length {G : SimpleGraph V} {k : ℕ} (c : Fin (k + 1) → V)
    (hadj : ∀ i : Fin k, G.Adj (c i.castSucc) (c i.succ)) :
    ∀ (m : ℕ) (hm : m ≤ k), (chainWalkFrom c hadj m hm).length = k - m
  | m, hm => by
      unfold chainWalkFrom
      split_ifs with hlt
      · simp only [SimpleGraph.Walk.length_cons]
        have ih := chainWalkFrom_length c hadj (m + 1) (by omega)
        omega
      · simp; omega
termination_by m => k - m

lemma chainWalkFrom_mem_support {G : SimpleGraph V} {k : ℕ} (c : Fin (k + 1) → V)
    (hadj : ∀ i : Fin k, G.Adj (c i.castSucc) (c i.succ)) :
    ∀ (m : ℕ) (hm : m ≤ k) {v : V},
      v ∈ (chainWalkFrom c hadj m hm).support →
      ∃ i : Fin (k + 1), m ≤ i.val ∧ v = c i
  | m, hm, v, hv => by
      unfold chainWalkFrom at hv
      split_ifs at hv with hlt
      · simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hv
        rcases hv with rfl | hv'
        · exact ⟨⟨m, by omega⟩, le_rfl, rfl⟩
        · obtain ⟨i, hi, rfl⟩ := chainWalkFrom_mem_support c hadj (m + 1) (by omega) hv'
          exact ⟨i, by omega, rfl⟩
      · have hmk : m = k := by omega
        subst hmk
        simp only [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_nil,
          List.mem_singleton] at hv
        exact ⟨⟨m, by omega⟩, le_rfl, hv⟩
termination_by m => k - m

lemma chainWalkFrom_nodup {G : SimpleGraph V} {k : ℕ} (c : Fin (k + 1) → V)
    (hadj : ∀ i : Fin k, G.Adj (c i.castSucc) (c i.succ))
    (hinj : Function.Injective c) :
    ∀ (m : ℕ) (hm : m ≤ k), (chainWalkFrom c hadj m hm).support.Nodup
  | m, hm => by
      unfold chainWalkFrom
      split_ifs with hlt
      · simp only [SimpleGraph.Walk.support_cons, List.nodup_cons]
        refine ⟨?_, chainWalkFrom_nodup c hadj hinj (m + 1) (by omega)⟩
        intro hmem
        obtain ⟨i, hi, heq⟩ := chainWalkFrom_mem_support c hadj (m + 1) (by omega) hmem
        have hval := congrArg Fin.val (hinj heq)
        dsimp at hval
        omega
      · simp
termination_by m => k - m

/-- Any injective degree-2 chain `c : Fin (k + 1) → V` yields a `Deg2Path` of length `k`. -/
lemma deg2Path_of_chain [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (c : Fin (k + 1) → V)
    (hadj : ∀ i : Fin k, G.Adj (c i.castSucc) (c i.succ))
    (hinj : Function.Injective c)
    (hdeg2 : ∀ i : Fin (k + 1), 0 < i.val → i.val < k → G.degree (c i) = 2) :
    Deg2Path G k (c ⟨0, by omega⟩) (c ⟨k, by omega⟩) := by
  let p := chainWalkFrom c hadj 0 (Nat.zero_le k)
  have hplen : p.length = k := by simpa [p] using chainWalkFrom_length c hadj 0 (Nat.zero_le k)
  have hp : p.IsPath := SimpleGraph.Walk.IsPath.mk' (chainWalkFrom_nodup c hadj hinj 0 (Nat.zero_le k))
  refine ⟨p, hp, hplen, ?_⟩
  intro v hv
  have hv_ne := isPath_internal_ne_endpoints' p hp hv
  have hv_mem : v ∈ p.support := List.mem_of_mem_tail (List.mem_of_mem_dropLast hv)
  obtain ⟨⟨j, hj⟩, _, rfl⟩ := chainWalkFrom_mem_support c hadj 0 (Nat.zero_le k) hv_mem
  have hj0 : 0 < j := by
    by_contra h0
    have heq : (⟨j, hj⟩ : Fin (k + 1)) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
    exact hv_ne.1 (congrArg c heq)
  have hjk : j < k := by
    by_contra hk'
    have heq : (⟨j, hj⟩ : Fin (k + 1)) = ⟨k, by omega⟩ := Fin.ext (by dsimp; omega)
    exact hv_ne.2 (congrArg c heq)
  exact hdeg2 ⟨j, hj⟩ hj0 hjk

/-- Uniqueness of deterministic degree-2 chains: any `Deg2Path` from `x = c 0` to a
non-degree-2 vertex `y` starting with `p.getVert 1 = c 1` must follow `c` all the way to `c k`
with length `k`. -/
lemma chain_unique [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hk : 1 ≤ k) (c : Fin (k + 1) → V)
    (hadj : ∀ i : Fin k, G.Adj (c i.castSucc) (c i.succ))
    (hinj : Function.Injective c)
    (hdeg2 : ∀ i : Fin (k + 1), 0 < i.val → i.val < k → G.degree (c i) = 2)
    (hend : G.degree (c ⟨k, by omega⟩) ≠ 2)
    {t : ℕ} {x y : V} (hx : x = c ⟨0, by omega⟩) (hy : G.degree y ≠ 2)
    (p : G.Walk x y) (hp : p.IsPath) (hlen : p.length = t) (ht : 1 ≤ t)
    (hfirst : p.getVert 1 = c ⟨1, by omega⟩)
    (hpdeg : ∀ v ∈ p.support.tail.dropLast, G.degree v = 2) :
    t = k ∧ y = c ⟨k, by omega⟩ := by
  have hwalk : ∀ m (hm : m ≤ k), m ≤ p.length ∧ p.getVert m = c ⟨m, by omega⟩ := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
        intro hm
        cases m with
        | zero => exact ⟨Nat.zero_le _, (SimpleGraph.Walk.getVert_zero p).trans hx⟩
        | succ m' =>
            cases m' with
            | zero => exact ⟨by omega, hfirst⟩
            | succ r =>
                obtain ⟨hr1_le, hr1_eq⟩ := ih (r + 1) (by omega) (by omega)
                obtain ⟨_, hr_eq⟩ := ih r (by omega) (by omega)
                have hr1_lt : r + 1 < p.length := by
                  by_contra hge
                  have heq : r + 1 = p.length := by omega
                  have hy_eq : y = c ⟨r + 1, by omega⟩ := by
                    calc y = p.getVert p.length := (SimpleGraph.Walk.getVert_length p).symm
                      _ = p.getVert (r + 1) := congrArg p.getVert heq.symm
                      _ = c ⟨r + 1, by omega⟩ := hr1_eq
                  rw [hy_eq] at hy
                  exact hy (hdeg2 ⟨r + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega))
                have hadj_next : G.Adj (p.getVert (r + 1)) (p.getVert (r + 2)) :=
                  SimpleGraph.Walk.adj_getVert_succ p hr1_lt
                rw [hr1_eq] at hadj_next
                have ha : G.Adj (c ⟨r + 1, by omega⟩) (c ⟨r, by omega⟩) :=
                  (hadj ⟨r, by omega⟩).symm
                have hb : G.Adj (c ⟨r + 1, by omega⟩) (c ⟨r + 2, by omega⟩) :=
                  hadj ⟨r + 1, by omega⟩
                have hab : c ⟨r, by omega⟩ ≠ c ⟨r + 2, by omega⟩ := by
                  intro h; have := congrArg Fin.val (hinj h); dsimp at this; omega
                have hdeg_r1 : G.degree (c ⟨r + 1, by omega⟩) = 2 :=
                  hdeg2 ⟨r + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
                rcases adj_eq_or_eq_of_degree_eq_two hdeg_r1 ha hb hab hadj_next with hback | hfwd
                · exfalso
                  have hne := isPath_getVert_ne p hp (i := r) (j := r + 2)
                    (by omega) (by omega) (by omega)
                  exact hne (hr_eq.trans hback.symm)
                · exact ⟨by omega, hfwd⟩
  obtain ⟨hk_le, hk_eq⟩ := hwalk k le_rfl
  have hk_eq_len : p.length = k := by
    by_contra hne
    have hk_lt : k < p.length := by omega
    have hmem : p.getVert k ∈ p.support.tail.dropLast :=
      getVert_mem_support_tail_dropLast p (by omega) hk_lt
    have hdegk := hpdeg _ hmem
    rw [hk_eq] at hdegk
    exact hend hdegk
  have hy_eq : y = c ⟨k, by omega⟩ := by
    calc y = p.getVert p.length := (SimpleGraph.Walk.getVert_length p).symm
      _ = p.getVert k := congrArg p.getVert hk_eq_len
      _ = c ⟨k, by omega⟩ := hk_eq
  exact ⟨hlen.symm.trans hk_eq_len, hy_eq⟩

/-- Reverse a chain `c : Fin (k + 1) → V` to walk in the opposite direction. -/
def revChain {k : ℕ} (c : Fin (k + 1) → V) : Fin (k + 1) → V :=
  fun i => c ⟨k - i.val, by omega⟩

lemma revChain_adj {G : SimpleGraph V} {k : ℕ} (c : Fin (k + 1) → V)
    (hadj : ∀ i : Fin k, G.Adj (c i.castSucc) (c i.succ)) :
    ∀ i : Fin k, G.Adj (revChain c i.castSucc) (revChain c i.succ) := by
  intro ⟨i, hi⟩
  dsimp [revChain]
  have h1 : (⟨k - i, by omega⟩ : Fin (k + 1)) = (⟨k - 1 - i, by omega⟩ : Fin k).succ := by
    apply Fin.ext; dsimp; omega
  have h2 : (⟨k - (i + 1), by omega⟩ : Fin (k + 1)) = (⟨k - 1 - i, by omega⟩ : Fin k).castSucc := by
    apply Fin.ext; dsimp; omega
  rw [h1, h2]
  exact (hadj ⟨k - 1 - i, by omega⟩).symm

lemma revChain_inj {k : ℕ} (c : Fin (k + 1) → V) (hinj : Function.Injective c) :
    Function.Injective (revChain c) := by
  intro i j h
  have hfin := hinj h
  have hval := congrArg Fin.val hfin
  dsimp at hval
  exact Fin.ext (by omega)

lemma revChain_deg2 [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (c : Fin (k + 1) → V)
    (hdeg2 : ∀ i : Fin (k + 1), 0 < i.val → i.val < k → G.degree (c i) = 2) :
    ∀ i : Fin (k + 1), 0 < i.val → i.val < k → G.degree (revChain c i) = 2 := by
  intro ⟨i, hi⟩ hi0 hik
  dsimp at hi0 hik
  exact hdeg2 ⟨k - i, by omega⟩ (by dsimp; omega) (by dsimp; omega)

/-- Reverse of a `Deg2Path` is a `Deg2Path` of the same length. -/
lemma deg2Path_symm [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} {x y : V}
    (h : Deg2Path G t x y) : Deg2Path G t y x := by
  rcases h with ⟨p, hp, hlen, hdeg⟩
  refine ⟨p.reverse, hp.reverse, by simpa using hlen, ?_⟩
  intro v hv
  have hv_ne := isPath_internal_ne_endpoints' p.reverse hp.reverse hv
  have hv_mem : v ∈ p.reverse.support := List.mem_of_mem_tail (List.mem_of_mem_dropLast hv)
  rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hv_mem
  have hhead : p.support.head? = some x := by cases p <;> rfl
  have hlast : p.support.getLast? = some y := by
    rw [List.getLast?_eq_some_getLast (SimpleGraph.Walk.support_ne_nil p),
      SimpleGraph.Walk.getLast_support]
  exact hdeg v (mem_tail_dropLast_of_mem_ne' p.support hhead hlast hv_mem hv_ne.2 hv_ne.1)

/-- Single-edge chain uniqueness: if `p` is a `Deg2Path` from `x` to `y` (`deg y ≠ 2`)
whose first step `w = p.getVert 1` has `deg w ≠ 2`, then `p.length = 1` and `y = w`. -/
lemma deg2Path_len_one_of_first_deg_ne_two [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {x y : V} {t : ℕ} (p : G.Walk x y) (hlen : p.length = t) (ht : 1 ≤ t)
    (hw : G.degree (p.getVert 1) ≠ 2)
    (hpdeg : ∀ v ∈ p.support.tail.dropLast, G.degree v = 2) :
    t = 1 ∧ y = p.getVert 1 := by
  have h1 : p.length = 1 := by
    by_contra hne
    have hlt : 1 < p.length := by omega
    exact hw (hpdeg _ (getVert_mem_support_tail_dropLast p (by omega) hlt))
  have hy : y = p.getVert 1 := by
    calc y = p.getVert p.length := (SimpleGraph.Walk.getVert_length p).symm
      _ = p.getVert 1 := congrArg p.getVert h1
  exact ⟨hlen.symm.trans h1, hy⟩

end Deg2Chains

/-! ### Section 2: Concrete Chain Definitions and Injectivity -/

section ChainDefs

variable {S : ColoredMatrixSchema} {L P : ℕ}

/-- Header-to-headerLeaf chain of length `18`. -/
def headerLeafChain : Fin 19 → TransferVertex S L P := fun i =>
  if _h0 : i.val = 0 then .header
  else if h18 : i.val < 18 then .headerLeafLink ⟨i.val - 1, by omega⟩
  else .headerLeaf

lemma headerLeafChain_inj : Function.Injective (headerLeafChain (S := S) (L := L) (P := P)) := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ h
  dsimp [headerLeafChain] at h
  apply Fin.ext; dsimp
  split_ifs at h <;> first | omega | cases h | (injection h with ht; have := congrArg Fin.val ht; dsimp at this; omega)

/-- Header-to-masterRoot chain of length `20`. -/
def headerMasterChain : Fin 21 → TransferVertex S L P := fun i =>
  if _h0 : i.val = 0 then .header
  else if h20 : i.val < 20 then .headerMasterLink ⟨i.val - 1, by omega⟩
  else .masterNode .root

lemma headerMasterChain_inj : Function.Injective (headerMasterChain (S := S) (L := L) (P := P)) := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ h
  dsimp [headerMasterChain] at h
  apply Fin.ext; dsimp
  split_ifs at h <;> first | omega | cases h | (injection h with ht; have := congrArg Fin.val ht; dsimp at this; omega)

/-- Master-tree edge chain from `u.parent hu` to `u` of length `parentLinkLen u`. -/
def masterEdgeChain (u : BinNode (masterTree S)) (hu : u ≠ .root) :
    Fin (parentLinkLen u + 1) → TransferVertex S L P := fun i =>
  if _h0 : i.val = 0 then .masterNode (u.parent hu)
  else if hlt : i.val < parentLinkLen u then .masterEdge u hu ⟨i.val - 1, by omega⟩
  else .masterNode u

lemma masterEdgeChain_inj (u : BinNode (masterTree S)) (hu : u ≠ .root) :
    Function.Injective (masterEdgeChain (S := S) (L := L) (P := P) u hu) := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ h
  dsimp [masterEdgeChain] at h
  apply Fin.ext; dsimp
  split_ifs at h
  all_goals first
    | omega
    | cases h
    | (injection h with hpar; exfalso; have hdep := BinNode.depth_parent u hu; rw [hpar] at hdep; omega)
    | (injection h with hpar; exfalso; have hdep := BinNode.depth_parent u hu; rw [← hpar] at hdep; omega)
    | (injection h with _ ht; have := congrArg Fin.val ht; dsimp at this; omega)

/-- BitLink chain from `anchor i` to `bitRep i u` of length `12`. -/
noncomputable def bitLinkChain (i : S.BitClass) (u : Fin (S.bitSize i)) :
    Fin 13 → TransferVertex S L P := fun k =>
  if _h0 : k.val = 0 then .masterNode (anchorNode S i)
  else if h12 : k.val < 12 then .bitLink i u ⟨k.val - 1, by omega⟩
  else .portNode i u .root

lemma bitLinkChain_inj (i : S.BitClass) (u : Fin (S.bitSize i)) :
    Function.Injective (bitLinkChain (L := L) (P := P) i u) := by
  intro ⟨a, ha⟩ ⟨b, hb⟩ h
  dsimp [bitLinkChain] at h
  apply Fin.ext; dsimp
  split_ifs at h <;> first | omega | cases h | (injection h with _ _ ht; have := congrArg Fin.val ht; dsimp at this; omega)

/-- Port-tree edge chain from `portNode i u (p.parent hp)` to `portNode i u p`
of length `parentLinkLen p`. -/
def portEdgeChain (i : S.BitClass) (u : Fin (S.bitSize i))
    (p : BinNode (portTree S i)) (hp : p ≠ .root) :
    Fin (parentLinkLen p + 1) → TransferVertex S L P := fun k =>
  if _h0 : k.val = 0 then .portNode i u (p.parent hp)
  else if hlt : k.val < parentLinkLen p then .portEdge i u p hp ⟨k.val - 1, by omega⟩
  else .portNode i u p

lemma portEdgeChain_inj (i : S.BitClass) (u : Fin (S.bitSize i))
    (p : BinNode (portTree S i)) (hp : p ≠ .root) :
    Function.Injective (portEdgeChain (L := L) (P := P) i u p hp) := by
  intro ⟨a, ha⟩ ⟨b, hb⟩ h
  dsimp [portEdgeChain] at h
  apply Fin.ext; dsimp
  split_ifs at h
  all_goals first
    | omega
    | cases h
    | (injection h with _ _ hpar; exfalso; have hdep := BinNode.depth_parent p hp; rw [hpar] at hdep; omega)
    | (injection h with _ _ hpar; exfalso; have hdep := BinNode.depth_parent p hp; rw [← hpar] at hdep; omega)
    | (injection h with _ _ _ ht; have := congrArg Fin.val ht; dsimp at this; omega)

/-- Live arm chain from `tripleCenter j v` to `port (S.incBits j r) u j _` of length `L`. -/
def liveArmChain (j : S.TripleClass) (v : Fin 4) (r : Fin 3)
    (u : Fin (S.bitSize (S.incBits j r))) :
    Fin (L + 1) → TransferVertex S L P := fun k =>
  if _h0 : k.val = 0 then .tripleCenter j v
  else if hlt : k.val < L then .arm j v r ⟨k.val - 1, by omega⟩
  else TransferVertex.port S L P (S.incBits j r) u j (S.incTriples_mem_of_incBits j r)

lemma liveArmChain_inj (j : S.TripleClass) (v : Fin 4) (r : Fin 3)
    (u : Fin (S.bitSize (S.incBits j r))) :
    Function.Injective (liveArmChain (L := L) (P := P) j v r u) := by
  intro ⟨a, ha⟩ ⟨b, hb⟩ h
  dsimp [liveArmChain, TransferVertex.port] at h
  apply Fin.ext; dsimp
  split_ifs at h <;> first | omega | cases h | (injection h with _ _ _ ht; have := congrArg Fin.val ht; dsimp at this; omega)

/-- Dead arm chain from `tripleCenter j v` to `arm j v r ⟨L - 2, _⟩` of length `L - 1`. -/
def deadArmChain (j : S.TripleClass) (v : Fin 4) (r : Fin 3) :
    Fin L → TransferVertex S L P := fun k =>
  if _h0 : k.val = 0 then .tripleCenter j v
  else .arm j v r ⟨k.val - 1, by omega⟩

lemma deadArmChain_inj (j : S.TripleClass) (v : Fin 4) (r : Fin 3) :
    Function.Injective (deadArmChain (S := S) (L := L) (P := P) j v r) := by
  intro ⟨a, ha⟩ ⟨b, hb⟩ h
  dsimp [deadArmChain] at h
  apply Fin.ext; dsimp
  split_ifs at h <;> first | omega | cases h | (injection h with _ _ _ ht; have := congrArg Fin.val ht; dsimp at this; omega)

end ChainDefs

/-! ### Section 3: Concrete Chain Properties and Link Characterizations on `transferGraph` -/

section ConcreteChains

variable {S : ColoredMatrixSchema} (G : ColoredMatrixGraph S)
  (L P : ℕ) (hL : Odd L ∧ (L = 3 ∨ 23 ≤ L)) (hP : 3 ≤ P)

local notation "GT" => transferGraph G L P hL hP

lemma headerLeafChain_adj : ∀ i : Fin 18,
    (GT).Adj (headerLeafChain (S := S) (L := L) (P := P) i.castSucc)
      (headerLeafChain (S := S) (L := L) (P := P) i.succ) := by
  intro ⟨i, hi⟩
  dsimp [headerLeafChain]
  split_ifs <;> try omega
  · rw [adj_header_iff]; left; congr 1; apply Fin.ext; dsimp; omega
  · rw [adj_headerLeafLink_iff]; right
    have hlt : i - 1 + 1 < 17 := by omega
    simp only [hlt, dite_true]; congr 1; apply Fin.ext; dsimp; omega
  · rw [adj_headerLeafLink_iff]; right
    have hnot : ¬ (i - 1 + 1 < 17) := by omega
    simp [hnot]

lemma headerLeafChain_deg2 : ∀ i : Fin 19, 0 < i.val → i.val < 18 →
    (GT).degree (headerLeafChain (S := S) (L := L) (P := P) i) = 2 := by
  intro ⟨i, hi⟩ hi0 hi18
  dsimp at hi0 hi18
  rw [show headerLeafChain (S := S) (L := L) (P := P) ⟨i, hi⟩ = .headerLeafLink ⟨i - 1, by omega⟩ by
    dsimp [headerLeafChain]; simp [show ¬ (i = 0) by omega, hi18]]
  exact degree_headerLeafLink G L P hL hP _

lemma headerMasterChain_adj : ∀ i : Fin 20,
    (GT).Adj (headerMasterChain (S := S) (L := L) (P := P) i.castSucc)
      (headerMasterChain (S := S) (L := L) (P := P) i.succ) := by
  intro ⟨i, hi⟩
  dsimp [headerMasterChain]
  split_ifs <;> try omega
  · rw [adj_header_iff]; right; left; congr 1; apply Fin.ext; dsimp; omega
  · rw [adj_headerMasterLink_iff]; right
    have hlt : i - 1 + 1 < 19 := by omega
    simp only [hlt, dite_true]; congr 1; apply Fin.ext; dsimp; omega
  · rw [adj_headerMasterLink_iff]; right
    have hnot : ¬ (i - 1 + 1 < 19) := by omega
    simp [hnot]

lemma headerMasterChain_deg2 : ∀ i : Fin 21, 0 < i.val → i.val < 20 →
    (GT).degree (headerMasterChain (S := S) (L := L) (P := P) i) = 2 := by
  intro ⟨i, hi⟩ hi0 hi20
  dsimp at hi0 hi20
  rw [show headerMasterChain (S := S) (L := L) (P := P) ⟨i, hi⟩ = .headerMasterLink ⟨i - 1, by omega⟩ by
    dsimp [headerMasterChain]; simp [show ¬ (i = 0) by omega, hi20]]
  exact degree_headerMasterLink G L P hL hP _

lemma masterEdgeChain_adj (u : BinNode (masterTree S)) (hu : u ≠ .root) :
    ∀ i : Fin (parentLinkLen u),
      (GT).Adj (masterEdgeChain (S := S) (L := L) (P := P) u hu i.castSucc)
        (masterEdgeChain (S := S) (L := L) (P := P) u hu i.succ) := by
  intro ⟨i, hi⟩
  have hge := parentLinkLen_ge_four u
  dsimp [masterEdgeChain]
  split_ifs <;> try omega
  · apply SimpleGraph.adj_symm
    rw [adj_masterEdge_iff]; left; simp [show i = 0 by omega]
  · rw [adj_masterEdge_iff]; right
    have hlt : i - 1 + 1 < parentLinkLen u - 1 := by omega
    simp only [hlt, dite_true]; congr 1; apply Fin.ext; dsimp; omega
  · rw [adj_masterEdge_iff]; right
    have hnot : ¬ (i - 1 + 1 < parentLinkLen u - 1) := by omega
    simp [hnot]

lemma masterEdgeChain_deg2 (u : BinNode (masterTree S)) (hu : u ≠ .root) :
    ∀ i : Fin (parentLinkLen u + 1), 0 < i.val → i.val < parentLinkLen u →
      (GT).degree (masterEdgeChain (S := S) (L := L) (P := P) u hu i) = 2 := by
  intro ⟨i, hi⟩ hi0 hilt
  dsimp at hi0 hilt
  rw [show masterEdgeChain (S := S) (L := L) (P := P) u hu ⟨i, hi⟩ =
      .masterEdge u hu ⟨i - 1, by omega⟩ by
    dsimp [masterEdgeChain]; simp [show ¬ (i = 0) by omega, hilt]]
  exact degree_masterEdge G L P hL hP u hu _

lemma bitLinkChain_adj (i : S.BitClass) (u : Fin (S.bitSize i)) :
    ∀ k : Fin 12,
      (GT).Adj (bitLinkChain (L := L) (P := P) i u k.castSucc)
        (bitLinkChain (L := L) (P := P) i u k.succ) := by
  intro ⟨k, hk⟩
  dsimp [bitLinkChain]
  split_ifs <;> try omega
  · apply SimpleGraph.adj_symm
    rw [adj_bitLink_iff]; left; simp [show k = 0 by omega]
  · rw [adj_bitLink_iff]; right
    have hlt : k - 1 + 1 < 11 := by omega
    simp only [hlt, dite_true]; congr 1; apply Fin.ext; dsimp; omega
  · rw [adj_bitLink_iff]; right
    have hnot : ¬ (k - 1 + 1 < 11) := by omega
    simp [hnot]

lemma bitLinkChain_deg2 (i : S.BitClass) (u : Fin (S.bitSize i)) :
    ∀ k : Fin 13, 0 < k.val → k.val < 12 →
      (GT).degree (bitLinkChain (L := L) (P := P) i u k) = 2 := by
  intro ⟨k, hk⟩ hk0 hk12
  dsimp at hk0 hk12
  rw [show bitLinkChain (L := L) (P := P) i u ⟨k, hk⟩ = .bitLink i u ⟨k - 1, by omega⟩ by
    dsimp [bitLinkChain]; simp [show ¬ (k = 0) by omega, hk12]]
  exact degree_bitLink G L P hL hP i u _

lemma portEdgeChain_adj (i : S.BitClass) (u : Fin (S.bitSize i))
    (p : BinNode (portTree S i)) (hp : p ≠ .root) :
    ∀ k : Fin (parentLinkLen p),
      (GT).Adj (portEdgeChain (L := L) (P := P) i u p hp k.castSucc)
        (portEdgeChain (L := L) (P := P) i u p hp k.succ) := by
  intro ⟨k, hk⟩
  have hge := parentLinkLen_ge_four p
  dsimp [portEdgeChain]
  split_ifs <;> try omega
  · apply SimpleGraph.adj_symm
    rw [adj_portEdge_iff]; left; simp [show k = 0 by omega]
  · rw [adj_portEdge_iff]; right
    have hlt : k - 1 + 1 < parentLinkLen p - 1 := by omega
    simp only [hlt, dite_true]; congr 1; apply Fin.ext; dsimp; omega
  · rw [adj_portEdge_iff]; right
    have hnot : ¬ (k - 1 + 1 < parentLinkLen p - 1) := by omega
    simp [hnot]

lemma portEdgeChain_deg2 (i : S.BitClass) (u : Fin (S.bitSize i))
    (p : BinNode (portTree S i)) (hp : p ≠ .root) :
    ∀ k : Fin (parentLinkLen p + 1), 0 < k.val → k.val < parentLinkLen p →
      (GT).degree (portEdgeChain (L := L) (P := P) i u p hp k) = 2 := by
  intro ⟨k, hk⟩ hk0 hklt
  dsimp at hk0 hklt
  rw [show portEdgeChain (L := L) (P := P) i u p hp ⟨k, hk⟩ =
      .portEdge i u p hp ⟨k - 1, by omega⟩ by
    dsimp [portEdgeChain]; simp [show ¬ (k = 0) by omega, hklt]]
  exact degree_portEdge G L P hL hP i u p hp _

lemma liveArmChain_adj (j : S.TripleClass) (v : Fin 4) (r : Fin 3)
    (u : Fin (S.bitSize (S.incBits j r))) (hu : G.adj (S.incBits j r) u j v) :
    ∀ k : Fin L,
      (GT).Adj (liveArmChain (L := L) (P := P) j v r u k.castSucc)
        (liveArmChain (L := L) (P := P) j v r u k.succ) := by
  intro ⟨k, hk⟩
  have hL2 := L_sub_one_ge_two hL
  dsimp [liveArmChain]
  split_ifs <;> try omega
  · rw [adj_tripleCenter_iff]; exact ⟨r, by congr 1; apply Fin.ext; dsimp; omega⟩
  · rw [adj_arm_iff]; right; left
    exact ⟨by dsimp; omega, by congr 1; apply Fin.ext; dsimp; omega⟩
  · rw [adj_arm_iff]; right; right
    exact ⟨by dsimp; omega, u, hu, rfl⟩

lemma liveArmChain_deg2 (j : S.TripleClass) (v : Fin 4) (r : Fin 3)
    (u : Fin (S.bitSize (S.incBits j r))) (hu : G.adj (S.incBits j r) u j v) :
    ∀ k : Fin (L + 1), 0 < k.val → k.val < L →
      (GT).degree (liveArmChain (L := L) (P := P) j v r u k) = 2 := by
  intro ⟨k, hk⟩ hk0 hkL
  dsimp at hk0 hkL
  rw [show liveArmChain (L := L) (P := P) j v r u ⟨k, hk⟩ = .arm j v r ⟨k - 1, by omega⟩ by
    dsimp [liveArmChain]; simp [show ¬ (k = 0) by omega, hkL]]
  by_cases hlt : k - 1 + 1 < L - 1
  · exact degree_armInterior G L P hL hP j v r _ (by dsimp; omega)
  · exact degree_armTip_live G L P hL hP j v r _ (by dsimp; omega) u hu

lemma deadArmChain_adj (j : S.TripleClass) (v : Fin 4) (r : Fin 3) :
    ∀ k : Fin (L - 1),
      (GT).Adj (deadArmChain (S := S) (L := L) (P := P) j v r ⟨k.val, by omega⟩)
        (deadArmChain (S := S) (L := L) (P := P) j v r ⟨k.val + 1, by omega⟩) := by
  intro ⟨k, hk⟩
  have hL2 := L_sub_one_ge_two hL
  dsimp [deadArmChain]
  split_ifs <;> try omega
  · rw [adj_tripleCenter_iff]; exact ⟨r, by congr 1; apply Fin.ext; dsimp; omega⟩
  · rw [adj_arm_iff]; right; left
    exact ⟨by dsimp; omega, by congr 1; apply Fin.ext; dsimp; omega⟩

lemma deadArmChain_deg2 (j : S.TripleClass) (v : Fin 4) (r : Fin 3) :
    ∀ k : Fin L, 0 < k.val → k.val < L - 1 →
      (GT).degree (deadArmChain (S := S) (L := L) (P := P) j v r k) = 2 := by
  intro ⟨k, hk⟩ hk0 hkL
  dsimp at hk0 hkL
  rw [show deadArmChain (S := S) (L := L) (P := P) j v r ⟨k, hk⟩ = .arm j v r ⟨k - 1, by omega⟩ by
    dsimp [deadArmChain]; simp [show ¬ (k = 0) by omega]]
  exact degree_armInterior G L P hL hP j v r _ (by dsimp; omega)

/-- Any `Deg2Path` starting at a heap vertex has length at most `2`. -/
lemma heap_deg2Path_length_le_two (p₀ : Fin P) {y : TransferVertex S L P} {t : ℕ}
    (h : Deg2Path (GT) t (.heap p₀) y) : t ≤ 2 := by
  by_contra hgt
  rcases h with ⟨q, _, hqlen, hqdeg⟩
  have h1_mem : q.getVert 1 ∈ q.support.tail.dropLast :=
    getVert_mem_support_tail_dropLast q (by omega) (by omega)
  have h2_mem : q.getVert 2 ∈ q.support.tail.dropLast :=
    getVert_mem_support_tail_dropLast q (by omega) (by omega)
  have hdeg1 : (GT).degree (q.getVert 1) = 2 := hqdeg _ h1_mem
  have hdeg2 : (GT).degree (q.getVert 2) = 2 := hqdeg _ h2_mem
  have hadj01 : (GT).Adj (.heap p₀) (q.getVert 1) := by
    simpa [SimpleGraph.Walk.getVert_zero] using SimpleGraph.Walk.adj_getVert_succ q (i := 0) (by omega)
  have hadj12 : (GT).Adj (q.getVert 1) (q.getVert 2) :=
    SimpleGraph.Walk.adj_getVert_succ q (i := 1) (by omega)
  have hq1_heap : ∃ p₁ : Fin P, q.getVert 1 = .heap p₁ := by
    rw [adj_heap_iff] at hadj01
    rcases hadj01 with h1 | ⟨_, h1'⟩ | ⟨_, h2'⟩
    · split_ifs at h1
      · rw [h1, degree_header] at hdeg1; omega
      · exact ⟨_, h1⟩
    · exact ⟨_, h1'⟩
    · exact ⟨_, h2'⟩
  obtain ⟨p₁, hp₁⟩ := hq1_heap
  have hq2_heap : ∃ p₂ : Fin P, q.getVert 2 = .heap p₂ := by
    rw [hp₁, adj_heap_iff] at hadj12
    rcases hadj12 with h1 | ⟨_, h1'⟩ | ⟨_, h2'⟩
    · split_ifs at h1
      · rw [h1, degree_header] at hdeg2; omega
      · exact ⟨_, h1⟩
    · exact ⟨_, h1'⟩
    · exact ⟨_, h2'⟩
  obtain ⟨p₂, hp₂⟩ := hq2_heap
  rw [hp₁] at hdeg1
  rw [hp₂] at hdeg2
  have hp_eq : p₁ = p₂ := (no_18link_in_heap_or_arms G L P hL hP).1 p₁ p₂ hdeg1 hdeg2
  subst hp_eq
  exact (GT).ne_of_adj hadj12 (hp₁.trans hp₂.symm)

/-- Classification of all `Deg2Path`s of length `t ≥ 1` from `.header` to a non-deg-2 vertex `y`. -/
lemma deg2Path_from_header {t : ℕ} (ht : 1 ≤ t) {y : TransferVertex S L P}
    (hy : (GT).degree y ≠ 2) (h : Deg2Path (GT) t .header y) :
    (t = 18 ∧ y = .headerLeaf) ∨
    (t = 20 ∧ y = .masterNode .root) ∨
    (t = 1 ∧ y = .heap ⟨0, by omega⟩) := by
  rcases h with ⟨q, hq, hqlen, hqdeg⟩
  have hadj : (GT).Adj .header (q.getVert 1) := by
    simpa [SimpleGraph.Walk.getVert_zero] using SimpleGraph.Walk.adj_getVert_succ q (i := 0) (by omega)
  rw [adj_header_iff] at hadj
  rcases hadj with h1 | h2 | h3
  · left
    exact chain_unique (by omega) (headerLeafChain (S := S) (L := L) (P := P))
      (headerLeafChain_adj G L P hL hP) headerLeafChain_inj
      (headerLeafChain_deg2 G L P hL hP)
      (by rw [show headerLeafChain (S := S) (L := L) (P := P) ⟨18, by omega⟩ = .headerLeaf from rfl,
            degree_headerLeaf]; omega)
      rfl hy q hq hqlen ht h1 hqdeg
  · right; left
    exact chain_unique (by omega) (headerMasterChain (S := S) (L := L) (P := P))
      (headerMasterChain_adj G L P hL hP) headerMasterChain_inj
      (headerMasterChain_deg2 G L P hL hP)
      (by rw [show headerMasterChain (S := S) (L := L) (P := P) ⟨20, by omega⟩ = .masterNode .root from rfl,
            degree_masterNode]; omega)
      rfl hy q hq hqlen ht h2 hqdeg
  · right; right
    have hdeg_heap0 : (GT).degree (.heap (S := S) (L := L) ⟨0, by omega⟩) ≠ 2 := by
      intro h2'
      rw [degree_heap_eq_two_iff] at h2'
      dsimp at h2'
      omega
    have hres := deg2Path_len_one_of_first_deg_ne_two q hqlen ht (h3 ▸ hdeg_heap0) hqdeg
    exact ⟨hres.1, hres.2.trans h3⟩

/-- Classification of all `Deg2Path`s of length `t ≥ 1` from `.masterNode p` to a non-deg-2 `y`. -/
lemma deg2Path_from_masterNode (p : BinNode (masterTree S)) {t : ℕ} (ht : 1 ≤ t)
    {y : TransferVertex S L P} (hy : (GT).degree y ≠ 2)
    (h : Deg2Path (GT) t (.masterNode p) y) :
    (p = .root ∧ t = 20 ∧ y = .header) ∨
    (∃ hp : p ≠ .root, t = parentLinkLen p ∧ y = .masterNode (p.parent hp)) ∨
    (∃ hp : p.isLeaf = false,
      (t = parentLinkLen (p.leftChild hp) ∧ y = .masterNode (p.leftChild hp)) ∨
      (t = parentLinkLen (p.rightChild hp) ∧ y = .masterNode (p.rightChild hp))) ∨
    (∃ i : S.BitClass, anchorNode S i = p ∧
      ((∃ h1 : S.bitSize i = 1, t = 1 ∧ y = .anchorFiller i h1) ∨
       (∃ u : Fin (S.bitSize i), t = 12 ∧ y = TransferVertex.bitRep S L P i u))) := by
  rcases h with ⟨q, hq, hqlen, hqdeg⟩
  have hadj : (GT).Adj (.masterNode p) (q.getVert 1) := by
    simpa [SimpleGraph.Walk.getVert_zero] using SimpleGraph.Walk.adj_getVert_succ q (i := 0) (by omega)
  rw [adj_masterNode_iff] at hadj
  rcases hadj with hpar | ⟨hp, hlc | hrc⟩ | ⟨i, hi, ⟨h1, hf⟩ | ⟨u, hbl⟩⟩
  · by_cases hpr : p = .root
    · subst hpr
      simp only [dite_true] at hpar
      left
      have hres := chain_unique (by omega) (revChain (headerMasterChain (S := S) (L := L) (P := P)))
        (revChain_adj _ (headerMasterChain_adj G L P hL hP))
        (revChain_inj _ headerMasterChain_inj)
        (revChain_deg2 _ (headerMasterChain_deg2 G L P hL hP))
        (by rw [show revChain (headerMasterChain (S := S) (L := L) (P := P)) ⟨20, by omega⟩ = .header from rfl,
              degree_header]; omega)
        rfl hy q hq hqlen ht (by simpa [revChain, headerMasterChain] using hpar) hqdeg
      exact ⟨rfl, hres.1, hres.2⟩
    · simp only [hpr, dite_false] at hpar
      right; left
      have hge := parentLinkLen_ge_four p
      have h0 : ¬ (parentLinkLen p = 0) := by omega
      have h1 : ¬ (parentLinkLen p - 1 = 0) := by omega
      have hlt1 : parentLinkLen p - 1 < parentLinkLen p := by omega
      have hres := chain_unique (by omega)
        (revChain (masterEdgeChain (S := S) (L := L) (P := P) p hpr))
        (revChain_adj _ (masterEdgeChain_adj G L P hL hP p hpr))
        (revChain_inj _ (masterEdgeChain_inj p hpr))
        (revChain_deg2 _ (masterEdgeChain_deg2 G L P hL hP p hpr))
        (by rw [show revChain (masterEdgeChain (S := S) (L := L) (P := P) p hpr)
              ⟨parentLinkLen p, by omega⟩ = .masterNode (p.parent hpr) by
              dsimp [revChain, masterEdgeChain]; simp,
            degree_masterNode]; omega)
        (by dsimp [revChain, masterEdgeChain]; simp [h0])
        hy q hq hqlen ht
        (by simp only [revChain, masterEdgeChain, h1, hlt1, dite_false, dite_true]; exact hpar)
        hqdeg
      exact ⟨hpr, hres.1, by simpa [revChain, masterEdgeChain] using hres.2⟩
  · right; right; left
    have hge := parentLinkLen_ge_four (p.leftChild hp)
    have h0 : ¬ (parentLinkLen (p.leftChild hp) = 0) := by omega
    have hlt1 : 1 < parentLinkLen (p.leftChild hp) := by omega
    have hres := chain_unique (by omega)
      (masterEdgeChain (S := S) (L := L) (P := P) (p.leftChild hp) (BinNode.leftChild_ne_root p hp))
      (masterEdgeChain_adj G L P hL hP _ _)
      (masterEdgeChain_inj _ _)
      (masterEdgeChain_deg2 G L P hL hP _ _)
      (by rw [show masterEdgeChain (S := S) (L := L) (P := P) (p.leftChild hp)
            (BinNode.leftChild_ne_root p hp) ⟨parentLinkLen (p.leftChild hp), by omega⟩ =
            .masterNode (p.leftChild hp) by
            dsimp [masterEdgeChain]; simp [h0],
          degree_masterNode]; omega)
      (by dsimp [masterEdgeChain]; rw [BinNode.parent_leftChild])
      hy q hq hqlen ht
      (by simpa [masterEdgeChain, hlt1] using hlc)
      hqdeg
    exact ⟨hp, Or.inl ⟨hres.1, by simpa [masterEdgeChain, h0] using hres.2⟩⟩
  · right; right; left
    have hge := parentLinkLen_ge_four (p.rightChild hp)
    have h0 : ¬ (parentLinkLen (p.rightChild hp) = 0) := by omega
    have hlt1 : 1 < parentLinkLen (p.rightChild hp) := by omega
    have hres := chain_unique (by omega)
      (masterEdgeChain (S := S) (L := L) (P := P) (p.rightChild hp) (BinNode.rightChild_ne_root p hp))
      (masterEdgeChain_adj G L P hL hP _ _)
      (masterEdgeChain_inj _ _)
      (masterEdgeChain_deg2 G L P hL hP _ _)
      (by rw [show masterEdgeChain (S := S) (L := L) (P := P) (p.rightChild hp)
            (BinNode.rightChild_ne_root p hp) ⟨parentLinkLen (p.rightChild hp), by omega⟩ =
            .masterNode (p.rightChild hp) by
            dsimp [masterEdgeChain]; simp [h0],
          degree_masterNode]; omega)
      (by dsimp [masterEdgeChain]; rw [BinNode.parent_rightChild])
      hy q hq hqlen ht
      (by simpa [masterEdgeChain, hlt1] using hrc)
      hqdeg
    exact ⟨hp, Or.inr ⟨hres.1, by simpa [masterEdgeChain, h0] using hres.2⟩⟩
  · right; right; right
    have hdeg1 : (GT).degree (.anchorFiller (L := L) (P := P) i h1) ≠ 2 := by
      rw [degree_anchorFiller]; omega
    have hres := deg2Path_len_one_of_first_deg_ne_two q hqlen ht (hf ▸ hdeg1) hqdeg
    exact ⟨i, hi, Or.inl ⟨h1, hres.1, hres.2.trans hf⟩⟩
  · right; right; right
    have hres := chain_unique (by omega)
      (bitLinkChain (L := L) (P := P) i u)
      (bitLinkChain_adj G L P hL hP i u)
      (bitLinkChain_inj i u)
      (bitLinkChain_deg2 G L P hL hP i u)
      (by rw [show bitLinkChain (L := L) (P := P) i u ⟨12, by omega⟩ = .portNode i u .root from rfl,
            degree_portNode]; omega)
      (by dsimp [bitLinkChain]; rw [hi])
      hy q hq hqlen ht
      (by simpa [bitLinkChain] using hbl)
      hqdeg
    exact ⟨i, hi, Or.inr ⟨u, hres.1, by simpa [bitLinkChain, TransferVertex.bitRep] using hres.2⟩⟩

/-- Classification of all `Deg2Path`s of length `t ≥ 1` from `.portNode i u p` to a non-deg-2 `y`. -/
lemma deg2Path_from_portNode (i : S.BitClass) (u : Fin (S.bitSize i))
    (p : BinNode (portTree S i)) {t : ℕ} (ht : 1 ≤ t)
    {y : TransferVertex S L P} (hy : (GT).degree y ≠ 2)
    (h : Deg2Path (GT) t (.portNode i u p) y) :
    (p = .root ∧ t = 12 ∧ y = TransferVertex.anchor S L P i) ∨
    (∃ hp : p ≠ .root, t = parentLinkLen p ∧ y = .portNode i u (p.parent hp)) ∨
    (∃ hp : p.isLeaf = false,
      (t = parentLinkLen (p.leftChild hp) ∧ y = .portNode i u (p.leftChild hp)) ∨
      (t = parentLinkLen (p.rightChild hp) ∧ y = .portNode i u (p.rightChild hp))) ∨
    (p = .root ∧ ∃ (h0 : (S.incTriples i).length = 0) (b : Fin 2), t = 1 ∧ y = .bitLeaf i u h0 b) ∨
    (∃ (j : S.TripleClass) (v : Fin 4) (r : Fin 3) (hi : S.incBits j r = i),
      p = portLeafNode S i j (hi ▸ S.incTriples_mem_of_incBits j r) ∧
      G.adj i u j v ∧ t = L ∧ y = .tripleCenter j v) := by
  rcases h with ⟨q, hq, hqlen, hqdeg⟩
  have hadj : (GT).Adj (.portNode i u p) (q.getVert 1) := by
    simpa [SimpleGraph.Walk.getVert_zero] using SimpleGraph.Walk.adj_getVert_succ q (i := 0) (by omega)
  rw [adj_portNode_iff] at hadj
  rcases hadj with hpar | ⟨hp, hlc | hrc⟩ | ⟨hpr, h0, b, hbl⟩ | hcross
  · by_cases hpr : p = .root
    · subst hpr
      simp only [dite_true] at hpar
      left
      have hres := chain_unique (by omega)
        (revChain (bitLinkChain (L := L) (P := P) i u))
        (revChain_adj _ (bitLinkChain_adj G L P hL hP i u))
        (revChain_inj _ (bitLinkChain_inj i u))
        (revChain_deg2 _ (bitLinkChain_deg2 G L P hL hP i u))
        (by rw [show revChain (bitLinkChain (L := L) (P := P) i u) ⟨12, by omega⟩ =
              .masterNode (anchorNode S i) from rfl,
            degree_masterNode]; omega)
        rfl hy q hq hqlen ht (by simpa [revChain, bitLinkChain] using hpar) hqdeg
      exact ⟨rfl, hres.1, by simpa [revChain, bitLinkChain, TransferVertex.anchor] using hres.2⟩
    · simp only [hpr, dite_false] at hpar
      right; left
      have hge := parentLinkLen_ge_four p
      have h0 : ¬ (parentLinkLen p = 0) := by omega
      have h1 : ¬ (parentLinkLen p - 1 = 0) := by omega
      have hlt1 : parentLinkLen p - 1 < parentLinkLen p := by omega
      have hres := chain_unique (by omega)
        (revChain (portEdgeChain (L := L) (P := P) i u p hpr))
        (revChain_adj _ (portEdgeChain_adj G L P hL hP i u p hpr))
        (revChain_inj _ (portEdgeChain_inj i u p hpr))
        (revChain_deg2 _ (portEdgeChain_deg2 G L P hL hP i u p hpr))
        (by rw [show revChain (portEdgeChain (L := L) (P := P) i u p hpr)
              ⟨parentLinkLen p, by omega⟩ = .portNode i u (p.parent hpr) by
              dsimp [revChain, portEdgeChain]; simp,
            degree_portNode]; omega)
        (by dsimp [revChain, portEdgeChain]; simp [h0])
        hy q hq hqlen ht
        (by simp only [revChain, portEdgeChain, h1, hlt1, dite_false, dite_true]; exact hpar)
        hqdeg
      exact ⟨hpr, hres.1, by simpa [revChain, portEdgeChain] using hres.2⟩
  · right; right; left
    have hge := parentLinkLen_ge_four (p.leftChild hp)
    have h0 : ¬ (parentLinkLen (p.leftChild hp) = 0) := by omega
    have hlt1 : 1 < parentLinkLen (p.leftChild hp) := by omega
    have hres := chain_unique (by omega)
      (portEdgeChain (L := L) (P := P) i u (p.leftChild hp) (BinNode.leftChild_ne_root p hp))
      (portEdgeChain_adj G L P hL hP i u _ _)
      (portEdgeChain_inj i u _ _)
      (portEdgeChain_deg2 G L P hL hP i u _ _)
      (by rw [show portEdgeChain (L := L) (P := P) i u (p.leftChild hp)
            (BinNode.leftChild_ne_root p hp) ⟨parentLinkLen (p.leftChild hp), by omega⟩ =
            .portNode i u (p.leftChild hp) by
            dsimp [portEdgeChain]; simp [h0],
          degree_portNode]; omega)
      (by dsimp [portEdgeChain]; rw [BinNode.parent_leftChild])
      hy q hq hqlen ht
      (by simpa [portEdgeChain, hlt1] using hlc)
      hqdeg
    exact ⟨hp, Or.inl ⟨hres.1, by simpa [portEdgeChain, h0] using hres.2⟩⟩
  · right; right; left
    have hge := parentLinkLen_ge_four (p.rightChild hp)
    have h0 : ¬ (parentLinkLen (p.rightChild hp) = 0) := by omega
    have hlt1 : 1 < parentLinkLen (p.rightChild hp) := by omega
    have hres := chain_unique (by omega)
      (portEdgeChain (L := L) (P := P) i u (p.rightChild hp) (BinNode.rightChild_ne_root p hp))
      (portEdgeChain_adj G L P hL hP i u _ _)
      (portEdgeChain_inj i u _ _)
      (portEdgeChain_deg2 G L P hL hP i u _ _)
      (by rw [show portEdgeChain (L := L) (P := P) i u (p.rightChild hp)
            (BinNode.rightChild_ne_root p hp) ⟨parentLinkLen (p.rightChild hp), by omega⟩ =
            .portNode i u (p.rightChild hp) by
            dsimp [portEdgeChain]; simp [h0],
          degree_portNode]; omega)
      (by dsimp [portEdgeChain]; rw [BinNode.parent_rightChild])
      hy q hq hqlen ht
      (by simpa [portEdgeChain, hlt1] using hrc)
      hqdeg
    exact ⟨hp, Or.inr ⟨hres.1, by simpa [portEdgeChain, h0] using hres.2⟩⟩
  · right; right; right; left
    have hdeg1 : (GT).degree (.bitLeaf (L := L) (P := P) i u h0 b) ≠ 2 := by
      rw [degree_bitLeaf]; omega
    have hres := deg2Path_len_one_of_first_deg_ne_two q hqlen ht (hbl ▸ hdeg1) hqdeg
    exact ⟨hpr, h0, b, hres.1, hres.2.trans hbl⟩
  · right; right; right; right
    cases hq1 : q.getVert 1 with
    | arm j v r tip =>
        rw [hq1] at hcross
        rcases hcross with ⟨htip, hi, hp_eq, hadj_g⟩
        subst hi
        have hL2 := L_sub_one_ge_two hL
        have hLpos : 1 ≤ L := by omega
        have hL0 : ¬ (L = 0) := by omega
        have h1 : ¬ (L - 1 = 0) := by omega
        have hlt1 : L - 1 < L := by omega
        have hres := chain_unique hLpos
          (revChain (liveArmChain (L := L) (P := P) j v r u))
          (revChain_adj _ (liveArmChain_adj G L P hL hP j v r u hadj_g))
          (revChain_inj _ (liveArmChain_inj j v r u))
          (revChain_deg2 _ (liveArmChain_deg2 G L P hL hP j v r u hadj_g))
          (by rw [show revChain (liveArmChain (L := L) (P := P) j v r u) ⟨L, by omega⟩ =
                .tripleCenter j v by dsimp [revChain, liveArmChain]; simp,
              degree_tripleCenter]; omega)
          (by dsimp [revChain, liveArmChain, TransferVertex.port]; simp [hL0, hp_eq])
          hy q hq hqlen ht
          (by
            simp only [hq1, revChain, liveArmChain, h1, hlt1, dite_false, dite_true]
            congr 1; apply Fin.ext; dsimp; omega)
          hqdeg
        exact ⟨j, v, r, rfl, hp_eq, hadj_g, hres.1, by simpa [revChain, liveArmChain] using hres.2⟩
    | _ => rw [hq1] at hcross; simp [crossEdge] at hcross

/-- Classification of all `Deg2Path`s of length `t ≥ 1` from `.tripleCenter j v` to a non-deg-2 `y`. -/
lemma deg2Path_from_tripleCenter (j : S.TripleClass) (v : Fin 4) {t : ℕ} (ht : 1 ≤ t)
    {y : TransferVertex S L P} (hy : (GT).degree y ≠ 2)
    (h : Deg2Path (GT) t (.tripleCenter j v) y) :
    ∃ r : Fin 3,
      (∃ u : Fin (S.bitSize (S.incBits j r)), G.adj (S.incBits j r) u j v ∧
        t = L ∧ y = TransferVertex.port S L P (S.incBits j r) u j (S.incTriples_mem_of_incBits j r)) ∨
      ((∀ u : Fin (S.bitSize (S.incBits j r)), ¬ G.adj (S.incBits j r) u j v) ∧
        t = L - 1 ∧ y = .arm j v r ⟨L - 2, by have := L_sub_one_ge_two hL; omega⟩) := by
  rcases h with ⟨q, hq, hqlen, hqdeg⟩
  have hL2 := L_sub_one_ge_two hL
  have hadj : (GT).Adj (.tripleCenter j v) (q.getVert 1) := by
    simpa [SimpleGraph.Walk.getVert_zero] using SimpleGraph.Walk.adj_getVert_succ q (i := 0) (by omega)
  rw [adj_tripleCenter_iff] at hadj
  obtain ⟨r, hr⟩ := hadj
  refine ⟨r, ?_⟩
  by_cases hlive : ∃ u : Fin (S.bitSize (S.incBits j r)), G.adj (S.incBits j r) u j v
  · obtain ⟨u, hu⟩ := hlive
    left
    have hL0 : ¬ (L = 0) := by omega
    have hres := chain_unique (by omega)
      (liveArmChain (L := L) (P := P) j v r u)
      (liveArmChain_adj G L P hL hP j v r u hu)
      (liveArmChain_inj j v r u)
      (liveArmChain_deg2 G L P hL hP j v r u hu)
      (by rw [show liveArmChain (L := L) (P := P) j v r u ⟨L, by omega⟩ =
            TransferVertex.port S L P (S.incBits j r) u j (S.incTriples_mem_of_incBits j r) by
            dsimp [liveArmChain]; simp [hL0],
          degree_port]; omega)
      rfl hy q hq hqlen ht
      (by
        simp only [liveArmChain]
        have h1 : (1 : ℕ) < L := by omega
        simpa [h1] using hr)
      hqdeg
    exact ⟨u, hu, hres.1, by simpa [liveArmChain, hL0] using hres.2⟩
  · push Not at hlive
    right
    let dc : Fin ((L - 1) + 1) → TransferVertex S L P :=
      fun idx => deadArmChain (S := S) (L := L) (P := P) j v r ⟨idx.val, by omega⟩
    have hres := chain_unique (k := L - 1) (by omega) dc
      (fun k => deadArmChain_adj G L P hL hP j v r k)
      (fun a b heq => by
        have := deadArmChain_inj (S := S) (L := L) (P := P) j v r heq
        exact Fin.ext (by simpa using congrArg Fin.val this))
      (fun idx hi0 hik => deadArmChain_deg2 G L P hL hP j v r ⟨idx.val, by omega⟩ hi0 hik)
      (by
        rw [show dc ⟨L - 1, by omega⟩ = .arm j v r ⟨L - 2, by omega⟩ by
          dsimp [dc, deadArmChain]
          have h0 : ¬ (L - 1 = 0) := by omega
          simp only [h0, dite_false]
          congr 1]
        rw [degree_armTip_dead G L P hL hP j v r _ (by dsimp; omega) hlive]
        omega)
      rfl hy q hq hqlen ht (by simpa [dc, deadArmChain] using hr) hqdeg
    refine ⟨hlive, hres.1, ?_⟩
    rw [hres.2]
    dsimp [dc, deadArmChain]
    have h0 : ¬ (L - 1 = 0) := by omega
    simp only [h0, dite_false]
    congr 1

/-- Exact characterization of `.header`: it is the unique degree-3 vertex with an 18-link
to a degree-1 vertex. -/
lemma eq_header_iff_deg3_and_link18 (x : TransferVertex S L P) :
    ((GT).degree x = 3 ∧ ∃ y, (GT).degree y = 1 ∧
      x ≠ y ∧ Deg2Path (GT) 18 x y ∧ ∀ s, 1 ≤ s → s < 18 → ¬ Deg2Path (GT) s x y) ↔
    x = .header := by
  constructor
  · rintro ⟨hdeg3, y, hdeg1, _, hpath, _⟩
    have hy2 : (GT).degree y ≠ 2 := by omega
    cases x with
    | header => rfl
    | headerLeaf => rw [degree_headerLeaf] at hdeg3; omega
    | headerLeafLink t => rw [degree_headerLeafLink] at hdeg3; omega
    | headerMasterLink t => rw [degree_headerMasterLink] at hdeg3; omega
    | heap p =>
        have hle := heap_deg2Path_length_le_two G L P hL hP p hpath
        omega
    | masterNode p =>
        rcases deg2Path_from_masterNode G L P hL hP p (by omega) hy2 hpath with
          ⟨_, h18, _⟩ | ⟨hp, h18, _⟩ | ⟨hp, ⟨h18, _⟩ | ⟨h18, _⟩⟩ | ⟨i, _, ⟨_, h18, _⟩ | ⟨_, h18, _⟩⟩
        · omega
        · have := parentLinkLen_le_ten p; omega
        · have := parentLinkLen_le_ten (p.leftChild hp); omega
        · have := parentLinkLen_le_ten (p.rightChild hp); omega
        · omega
        · omega
    | masterEdge _ _ _ => rw [degree_masterEdge] at hdeg3; omega
    | anchorFiller _ _ => rw [degree_anchorFiller] at hdeg3; omega
    | bitLink _ _ _ => rw [degree_bitLink] at hdeg3; omega
    | portNode i u p =>
        rcases deg2Path_from_portNode G L P hL hP i u p (by omega) hy2 hpath with
          ⟨_, h18, _⟩ | ⟨hp, h18, _⟩ | ⟨hp, ⟨h18, _⟩ | ⟨h18, _⟩⟩ | ⟨_, _, _, h18, _⟩ | ⟨_, _, _, _, _, _, h18, _⟩
        · omega
        · have := parentLinkLen_le_ten p; omega
        · have := parentLinkLen_le_ten (p.leftChild hp); omega
        · have := parentLinkLen_le_ten (p.rightChild hp); omega
        · omega
        · exact absurd h18.symm (no_18link_in_heap_or_arms G L P hL hP).2.2
    | portEdge _ _ _ _ _ => rw [degree_portEdge] at hdeg3; omega
    | bitLeaf _ _ _ _ => rw [degree_bitLeaf] at hdeg3; omega
    | tripleCenter j v =>
        obtain ⟨r, ⟨_, _, h18, _⟩ | ⟨_, h18, _⟩⟩ :=
          deg2Path_from_tripleCenter G L P hL hP j v (by omega) hy2 hpath
        · exact absurd h18.symm (no_18link_in_heap_or_arms G L P hL hP).2.2
        · exact absurd h18.symm (no_18link_in_heap_or_arms G L P hL hP).2.1
    | arm j v r t =>
        by_cases hlt : t.val + 1 < L - 1
        · rw [degree_armInterior G L P hL hP j v r t hlt] at hdeg3; omega
        · by_cases hlive : ∃ u, G.adj (S.incBits j r) u j v
          · obtain ⟨u, hu⟩ := hlive
            rw [degree_armTip_live G L P hL hP j v r t (by omega) u hu] at hdeg3; omega
          · push Not at hlive
            rw [degree_armTip_dead G L P hL hP j v r t (by omega) hlive] at hdeg3; omega
  · rintro rfl
    refine ⟨degree_header G L P hL hP, .headerLeaf, degree_headerLeaf G L P hL hP, by simp, ?_, ?_⟩
    · exact deg2Path_of_chain (headerLeafChain (S := S) (L := L) (P := P))
        (headerLeafChain_adj G L P hL hP) headerLeafChain_inj
        (headerLeafChain_deg2 G L P hL hP)
    · intro s hs1 hs18 hs
      have hy2 : (GT).degree .headerLeaf ≠ 2 := by rw [degree_headerLeaf]; omega
      rcases deg2Path_from_header G L P hL hP hs1 hy2 hs with
        ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, h3⟩
      · omega
      · cases h2
      · cases h3

end ConcreteChains

section LinkLenHelpers

/-- Helper: `childLinkLen` values for opposite-parity depths are distinct. -/
lemma childLinkLen_ne_of_parity_ne {d₁ d₂ : ℕ} (hpar : d₁ % 2 ≠ d₂ % 2) (b₁ b₂ : Bool) :
    childLinkLen d₁ b₁ ≠ childLinkLen d₂ b₂ := by
  unfold childLinkLen
  split_ifs <;> omega

/-- Helper: `childLinkLen` values for left vs. right at the same depth are distinct. -/
lemma childLinkLen_left_ne_right (d : ℕ) :
    childLinkLen d false ≠ childLinkLen d true := by
  simp only [childLinkLen, Bool.false_eq_true, ↓reduceIte]
  split_ifs <;> omega

/-- Helper: `parentLinkLen (u.parent hu) ≠ parentLinkLen u` whenever `u.parent hu ≠ .root`. -/
lemma parentLinkLen_parent_ne {t : BinTree} (u : BinNode t) (hu : u ≠ .root)
    (hpu : u.parent hu ≠ .root) :
    parentLinkLen (u.parent hu) ≠ parentLinkLen u := by
  unfold parentLinkLen
  have h1 := BinNode.depth_parent u hu
  have h2 := BinNode.depth_pos_of_ne_root (u.parent hu) hpu
  apply childLinkLen_ne_of_parity_ne
  omega

/-- Helper: `parentLinkLen` of `p.leftChild` vs `p.rightChild` are distinct. -/
lemma parentLinkLen_leftChild_ne_rightChild {t : BinTree} (p : BinNode t) (hp : p.isLeaf = false) :
    parentLinkLen (p.leftChild hp) ≠ parentLinkLen (p.rightChild hp) := by
  unfold parentLinkLen
  have h1 := BinNode.depth_parent (p.leftChild hp) (BinNode.leftChild_ne_root p hp)
  have h2 := BinNode.depth_parent (p.rightChild hp) (BinNode.rightChild_ne_root p hp)
  rw [BinNode.parent_leftChild] at h1
  rw [BinNode.parent_rightChild] at h2
  rw [BinNode.lastDir_leftChild, BinNode.lastDir_rightChild]
  have hd1 : (p.leftChild hp).depth - 1 = p.depth := by omega
  have hd2 : (p.rightChild hp).depth - 1 = p.depth := by omega
  rw [hd1, hd2]
  exact childLinkLen_left_ne_right p.depth

end LinkLenHelpers

/-! ### Section 4: FO4 Recognition Formulas and Exact Evaluations -/

section FO4Formulas

variable {S : ColoredMatrixSchema} (G : ColoredMatrixGraph S)
  (L P : ℕ) (hL : Odd L ∧ (L = 3 ∨ 23 ≤ L)) (hP : 3 ≤ P)

local notation "GT" => transferGraph G L P hL hP

private lemma fin4_ne_add1 (x : Fin 4) : x ≠ x + 1 := by revert x; decide
private lemma fin4_ne_add2 (x : Fin 4) : x ≠ x + 2 := by revert x; decide
private lemma fin4_add1_ne_add2 (x : Fin 4) : x + 1 ≠ x + 2 := by revert x; decide

/-- `FO4` formula recognizing `.header` at variable `x`. -/
def isHeaderFO (x : Fin 4) : FO4 :=
  .and (FO4.degEq3 x) (.ex (x + 1) (.and (FO4.degEq1 (x + 1)) (FO4.link 18 x (x + 1))))

lemma eval_isHeaderFO (x : Fin 4) (env : Fin 4 → TransferVertex S L P) :
    (isHeaderFO x).eval (GT) env ↔ env x = .header := by
  have hne : x ≠ x + 1 := fin4_ne_add1 x
  have hdeg_upd : ∀ v : TransferVertex S L P,
      (GT).degree (Function.update env (x + 1) v (x + 1)) = (GT).degree v := fun v => by
    rw [Function.update_self]
  simp only [isHeaderFO, FO4.eval_and, FO4.eval_ex,
    FO4.eval_degEq3 (GT) (transferGraph_degree_le_three G L P hL hP),
    FO4.eval_degEq1 (GT),
    eval_link_iff_deg2Path (GT) 18 (by omega) x (x + 1) hne,
    hdeg_upd, Function.update_self, Function.update_of_ne hne]
  exact eq_header_iff_deg3_and_link18 G L P hL hP (env x)

/-- `FO4` formula recognizing `.masterNode .root` at variable `x`. -/
def isMasterRootFO (x : Fin 4) : FO4 :=
  .and (FO4.degEq3 x) (.ex (x + 1) (.and (isHeaderFO (x + 1)) (FO4.link 20 (x + 1) x)))

lemma eval_isMasterRootFO (x : Fin 4) (env : Fin 4 → TransferVertex S L P) :
    (isMasterRootFO x).eval (GT) env ↔ env x = .masterNode .root := by
  have hne : x + 1 ≠ x := (fin4_ne_add1 x).symm
  simp only [isMasterRootFO, FO4.eval_and, FO4.eval_ex,
    FO4.eval_degEq3 (GT) (transferGraph_degree_le_three G L P hL hP),
    eval_isHeaderFO G L P hL hP,
    eval_link_iff_deg2Path (GT) 20 (by omega) (x + 1) x hne,
    Function.update_self, Function.update_of_ne hne.symm]
  constructor
  · rintro ⟨hdeg3, _, rfl, _, hpath, _⟩
    have hy2 : (GT).degree (env x) ≠ 2 := by omega
    rcases deg2Path_from_header G L P hL hP (by omega) hy2 hpath with
      ⟨h, _⟩ | ⟨_, heq⟩ | ⟨h, _⟩
    · omega
    · exact heq
    · omega
  · rintro heq
    rw [heq]
    refine ⟨degree_masterNode G L P hL hP .root, .header, rfl, by simp, ?_, ?_⟩
    · exact deg2Path_of_chain (headerMasterChain (S := S) (L := L) (P := P))
        (headerMasterChain_adj G L P hL hP) headerMasterChain_inj
        (headerMasterChain_deg2 G L P hL hP)
    · intro s hs1 hs20 hs
      have hy2 : (GT).degree (.masterNode (S := S) (L := L) (P := P) .root) ≠ 2 := by
        rw [degree_masterNode]; omega
      rcases deg2Path_from_header G L P hL hP hs1 hy2 hs with
        ⟨_, h1⟩ | ⟨h2, _⟩ | ⟨_, h3⟩
      · cases h1
      · omega
      · cases h3

/-- `FO4` formula recognizing `.masterNode u` at variable `x`. -/
def isMasterNodeFO {S : ColoredMatrixSchema} (u : BinNode (masterTree S)) (x : Fin 4) : FO4 :=
  if hu : u = .root then
    isMasterRootFO x
  else
    .and (FO4.degEq3 x)
      (.ex (x + 1) (.and (isMasterNodeFO (u.parent hu) (x + 1))
        (FO4.link (parentLinkLen u) (x + 1) x)))
termination_by u.depth
decreasing_by
  have := BinNode.depth_parent u hu
  omega

lemma eval_isMasterNodeFO (u : BinNode (masterTree S)) (x : Fin 4)
    (env : Fin 4 → TransferVertex S L P) :
    (isMasterNodeFO u x).eval (GT) env ↔ env x = .masterNode u := by
  unfold isMasterNodeFO
  split_ifs with hu
  · subst hu; exact eval_isMasterRootFO G L P hL hP x env
  · have hne : x + 1 ≠ x := (fin4_ne_add1 x).symm
    have hge := parentLinkLen_ge_four u
    have hle := parentLinkLen_le_ten u
    simp only [FO4.eval_and, FO4.eval_ex,
      FO4.eval_degEq3 (GT) (transferGraph_degree_le_three G L P hL hP),
      eval_isMasterNodeFO (u.parent hu) (x + 1),
      eval_link_iff_deg2Path (GT) (parentLinkLen u) (by omega) (x + 1) x hne,
      Function.update_self, Function.update_of_ne hne.symm]
    let p := u.parent hu
    have hp_leaf : p.isLeaf = false := BinNode.isLeaf_parent u hu
    constructor
    · rintro ⟨hdeg3, _, rfl, _, hpath, _⟩
      have hy2 : (GT).degree (env x) ≠ 2 := by omega
      rcases deg2Path_from_masterNode G L P hL hP p (by omega) hy2 hpath with
        ⟨_, hlen, _⟩ | ⟨hp_ne, hlen, _⟩ | ⟨hp_l, ⟨hlen, heq⟩ | ⟨hlen, heq⟩⟩ |
        ⟨i, hi, ⟨_, hlen, _⟩ | ⟨_, hlen, _⟩⟩
      · omega
      · exact absurd hlen.symm (parentLinkLen_parent_ne u hu hp_ne)
      · rcases BinNode.eq_leftChild_or_rightChild u hu with huc | huc
        · rw [huc]; exact heq
        · exfalso
          have := parentLinkLen_leftChild_ne_rightChild p hp_l
          rw [huc] at hlen
          exact this hlen.symm
      · rcases BinNode.eq_leftChild_or_rightChild u hu with huc | huc
        · exfalso
          have := parentLinkLen_leftChild_ne_rightChild p hp_l
          rw [huc] at hlen
          exact this hlen
        · rw [huc]; exact heq
      · omega
      · omega
    · rintro heq
      rw [heq]
      have hne_pu : (TransferVertex.masterNode (L := L) (P := P) p) ≠ .masterNode u := by
        intro h; injection h with h1
        have hdep : p.depth + 1 = u.depth := BinNode.depth_parent u hu
        rw [h1] at hdep; omega
      refine ⟨degree_masterNode G L P hL hP u, .masterNode p, rfl, hne_pu, ?_, ?_⟩
      · have hchain := deg2Path_of_chain (masterEdgeChain (S := S) (L := L) (P := P) u hu)
          (masterEdgeChain_adj G L P hL hP u hu) (masterEdgeChain_inj u hu)
          (masterEdgeChain_deg2 G L P hL hP u hu)
        have h0 : ¬ (parentLinkLen u = 0) := by omega
        simpa [masterEdgeChain, h0, p] using hchain
      · intro s hs1 hslt hs
        have hy2 : (GT).degree (.masterNode (L := L) (P := P) u) ≠ 2 := by
          rw [degree_masterNode]; omega
        rcases deg2Path_from_masterNode G L P hL hP p hs1 hy2 hs with
          ⟨_, _, h1⟩ | ⟨hp_ne, _, h2⟩ | ⟨hp_l, ⟨hlen, h3⟩ | ⟨hlen, h3⟩⟩ |
          ⟨i, _, ⟨_, _, h4⟩ | ⟨_, _, h5⟩⟩
        · cases h1
        · injection h2 with hpar
          have hdep1 : p.depth + 1 = u.depth := BinNode.depth_parent u hu
          have hdep2 := BinNode.depth_parent p hp_ne
          rw [← hpar] at hdep2; omega
        · injection h3 with h3'
          rw [h3'] at hslt; omega
        · injection h3 with h3'
          rw [h3'] at hslt; omega
        · cases h4
        · cases h5
termination_by u.depth
decreasing_by
  have := BinNode.depth_parent u hu
  omega

/-- `FO4` formula recognizing `TransferVertex.anchor S L P i` at variable `x`. -/
noncomputable def isAnchorFO {S : ColoredMatrixSchema} (i : S.BitClass) (x : Fin 4) : FO4 :=
  isMasterNodeFO (anchorNode S i) x

lemma eval_isAnchorFO (i : S.BitClass) (x : Fin 4) (env : Fin 4 → TransferVertex S L P) :
    (isAnchorFO i x).eval (GT) env ↔ env x = TransferVertex.anchor S L P i :=
  eval_isMasterNodeFO G L P hL hP (anchorNode S i) x env

/-- `FO4` formula recognizing `TransferVertex.bitRep S L P i u` (for some `u`) at variable `x`. -/
noncomputable def isBitRepFO {S : ColoredMatrixSchema} (i : S.BitClass) (x : Fin 4) : FO4 :=
  .and (FO4.degEq3 x)
    (.ex (x + 1) (.and (isAnchorFO i (x + 1)) (FO4.link 12 (x + 1) x)))

lemma eval_isBitRepFO (i : S.BitClass) (x : Fin 4) (env : Fin 4 → TransferVertex S L P) :
    (isBitRepFO i x).eval (GT) env ↔
      ∃ u : Fin (S.bitSize i), env x = TransferVertex.bitRep S L P i u := by
  have hne : x + 1 ≠ x := (fin4_ne_add1 x).symm
  simp only [isBitRepFO, FO4.eval_and, FO4.eval_ex,
    FO4.eval_degEq3 (GT) (transferGraph_degree_le_three G L P hL hP),
    eval_isAnchorFO G L P hL hP,
    eval_link_iff_deg2Path (GT) 12 (by omega) (x + 1) x hne,
    Function.update_self, Function.update_of_ne hne.symm]
  constructor
  · rintro ⟨hdeg3, _, rfl, _, hpath, _⟩
    have hy2 : (GT).degree (env x) ≠ 2 := by omega
    rcases deg2Path_from_masterNode G L P hL hP (anchorNode S i) (by omega) hy2 hpath with
      ⟨_, hlen, _⟩ | ⟨hp, hlen, _⟩ | ⟨hp, ⟨hlen, _⟩ | ⟨hlen, _⟩⟩ |
      ⟨i', hi', ⟨_, hlen, _⟩ | ⟨u, _, heq⟩⟩
    · omega
    · have := parentLinkLen_le_ten (anchorNode S i); omega
    · have := parentLinkLen_le_ten ((anchorNode S i).leftChild hp); omega
    · have := parentLinkLen_le_ten ((anchorNode S i).rightChild hp); omega
    · omega
    · have hi_eq : i' = i := anchorNode_injective S hi'
      subst hi_eq
      exact ⟨u, heq⟩
  · rintro ⟨u, heq⟩
    rw [heq]
    refine ⟨degree_bitRep G L P hL hP i u, TransferVertex.anchor S L P i, rfl,
      by simp [TransferVertex.anchor, TransferVertex.bitRep], ?_, ?_⟩
    · exact deg2Path_of_chain (bitLinkChain (L := L) (P := P) i u)
        (bitLinkChain_adj G L P hL hP i u) (bitLinkChain_inj i u)
        (bitLinkChain_deg2 G L P hL hP i u)
    · intro s hs1 hs12 hs
      have hy2 : (GT).degree (TransferVertex.bitRep S L P i u) ≠ 2 := by
        rw [degree_bitRep]; omega
      rcases deg2Path_from_masterNode G L P hL hP (anchorNode S i) hs1 hy2 hs with
        ⟨_, _, h1⟩ | ⟨_, _, h2⟩ | ⟨_, ⟨_, h3⟩ | ⟨_, h3⟩⟩ |
        ⟨_, _, ⟨_, _, h4⟩ | ⟨_, hlen, _⟩⟩
      · cases h1
      · cases h2
      · cases h3
      · cases h3
      · cases h4
      · omega

/-- Binary `FO4` formula recognizing the relation `(bitRep i u, portNode i u p)`. -/
noncomputable def isPortNodeRelFO {S : ColoredMatrixSchema} (i : S.BitClass)
    (p : BinNode (portTree S i)) (x y : Fin 4) : FO4 :=
  if hp : p = .root then
    .and (isBitRepFO i x) (.eq x y)
  else
    FO4.compBin
      (isPortNodeRelFO i (p.parent hp))
      (fun a b => .and (FO4.degEq3 b) (FO4.link (parentLinkLen p) a b))
      x y
termination_by p.depth
decreasing_by
  have := BinNode.depth_parent p hp
  omega

lemma eval_isPortNodeRelFO (i : S.BitClass) (p : BinNode (portTree S i))
    (x y : Fin 4) (_hxy : x ≠ y) (env : Fin 4 → TransferVertex S L P) :
    (isPortNodeRelFO i p x y).eval (GT) env ↔
      ∃ u : Fin (S.bitSize i),
        env x = TransferVertex.bitRep S L P i u ∧ env y = .portNode i u p := by
  unfold isPortNodeRelFO
  split_ifs with hp
  · subst hp
    simp only [FO4.eval_and, FO4.eval_eq, eval_isBitRepFO G L P hL hP]
    constructor
    · rintro ⟨⟨u, hu⟩, hxy_eq⟩
      exact ⟨u, hu, hxy_eq.symm.trans hu⟩
    · rintro ⟨u, hu, hv⟩
      exact ⟨⟨u, hu⟩, hu.trans hv.symm⟩
  · have hge := parentLinkLen_ge_four p
    have hle := parentLinkLen_le_ten p
    let q := p.parent hp
    rw [FO4.eval_compBin_rel (GT)
      (isPortNodeRelFO i q)
      (fun a b => .and (FO4.degEq3 b) (FO4.link (parentLinkLen p) a b))
      (fun vx vz => ∃ u : Fin (S.bitSize i),
        vx = TransferVertex.bitRep S L P i u ∧ vz = .portNode i u q)
      (fun vz vy => (GT).degree vy = 3 ∧ vz ≠ vy ∧ Deg2Path (GT) (parentLinkLen p) vz vy ∧
        ∀ s, 1 ≤ s → s < parentLinkLen p → ¬ Deg2Path (GT) s vz vy)
      (fun a b hab env' => eval_isPortNodeRelFO i q a b hab env')
      (fun a b hab env' => by
        simp only [FO4.eval_and,
          FO4.eval_degEq3 (GT) (transferGraph_degree_le_three G L P hL hP),
          eval_link_iff_deg2Path (GT) (parentLinkLen p) (by omega) a b hab])
      x y env]
    constructor
    · rintro ⟨z, ⟨u, hx, rfl⟩, hdeg3, _, hpath, _⟩
      have hy2 : (GT).degree (env y) ≠ 2 := by omega
      rcases deg2Path_from_portNode G L P hL hP i u q (by omega) hy2 hpath with
        ⟨_, hlen, _⟩ | ⟨hq_ne, hlen, _⟩ | ⟨hq_l, ⟨hlen, heq⟩ | ⟨hlen, heq⟩⟩ |
        ⟨_, _, _, hlen, _⟩ | ⟨_, _, _, _, _, _, hlen, _⟩
      · omega
      · exact absurd hlen.symm (parentLinkLen_parent_ne p hp hq_ne)
      · rcases BinNode.eq_leftChild_or_rightChild p hp with hpc | hpc
        · exact ⟨u, hx, by rw [hpc]; exact heq⟩
        · exfalso
          have := parentLinkLen_leftChild_ne_rightChild q hq_l
          rw [hpc] at hlen
          exact this hlen.symm
      · rcases BinNode.eq_leftChild_or_rightChild p hp with hpc | hpc
        · exfalso
          have := parentLinkLen_leftChild_ne_rightChild q hq_l
          rw [hpc] at hlen
          exact this hlen
        · exact ⟨u, hx, by rw [hpc]; exact heq⟩
      · omega
      · have hodd := hL.1
        have hev := parentLinkLen_even p
        obtain ⟨k, hk⟩ := hodd
        omega
    · rintro ⟨u, hx, hy⟩
      refine ⟨.portNode i u q, ⟨u, hx, rfl⟩, ?_, ?_, ?_, ?_⟩
      · rw [hy]; exact degree_portNode G L P hL hP i u p
      · rw [hy]
        intro h; injection h with _ _ h1
        have hdep : q.depth + 1 = p.depth := BinNode.depth_parent p hp
        rw [h1] at hdep; omega
      · rw [hy]
        have hchain := deg2Path_of_chain (portEdgeChain (L := L) (P := P) i u p hp)
          (portEdgeChain_adj G L P hL hP i u p hp) (portEdgeChain_inj i u p hp)
          (portEdgeChain_deg2 G L P hL hP i u p hp)
        have h0 : ¬ (parentLinkLen p = 0) := by omega
        simpa [portEdgeChain, h0, q] using hchain
      · intro s hs1 hslt hs
        rw [hy] at hs
        have hy2 : (GT).degree (.portNode (L := L) (P := P) i u p) ≠ 2 := by
          rw [degree_portNode]; omega
        rcases deg2Path_from_portNode G L P hL hP i u q hs1 hy2 hs with
          ⟨_, _, h1⟩ | ⟨hq_ne, _, h2⟩ | ⟨_, ⟨hlen, h3⟩ | ⟨hlen, h3⟩⟩ |
          ⟨_, _, _, _, h4⟩ | ⟨_, _, _, _, _, _, _, h5⟩
        · cases h1
        · injection h2 with _ _ hpar
          have hdep1 : q.depth + 1 = p.depth := BinNode.depth_parent p hp
          have hdep2 := BinNode.depth_parent q hq_ne
          rw [← hpar] at hdep2; omega
        · injection h3 with _ _ h3'
          rw [h3'] at hslt; omega
        · injection h3 with _ _ h3'
          rw [h3'] at hslt; omega
        · cases h4
        · cases h5
termination_by p.depth
decreasing_by
  have := BinNode.depth_parent p hp
  omega

/-- Binary `FO4` formula recognizing the relation `(bitRep i u, port i u j hj)`. -/
noncomputable def isPortRelFO {S : ColoredMatrixSchema} (i : S.BitClass)
    (j : S.TripleClass) (hj : j ∈ S.incTriples i) (x y : Fin 4) : FO4 :=
  isPortNodeRelFO i (portLeafNode S i j hj) x y

lemma eval_isPortRelFO (i : S.BitClass) (j : S.TripleClass) (hj : j ∈ S.incTriples i)
    (x y : Fin 4) (hxy : x ≠ y) (env : Fin 4 → TransferVertex S L P) :
    (isPortRelFO i j hj x y).eval (GT) env ↔
      ∃ u : Fin (S.bitSize i),
        env x = TransferVertex.bitRep S L P i u ∧
        env y = TransferVertex.port S L P i u j hj :=
  eval_isPortNodeRelFO G L P hL hP i (portLeafNode S i j hj) x y hxy env

/-- Helper: exact characterization of an `L`-link from `port i u j hj` to a degree-3 vertex `y`. -/
lemma linkL_from_port_iff (i : S.BitClass) (u : Fin (S.bitSize i))
    (j : S.TripleClass) (hj : j ∈ S.incTriples i) (y : TransferVertex S L P) :
    ((GT).degree y = 3 ∧
      TransferVertex.port S L P i u j hj ≠ y ∧
      Deg2Path (GT) L (TransferVertex.port S L P i u j hj) y ∧
      ∀ s, 1 ≤ s → s < L → ¬ Deg2Path (GT) s (TransferVertex.port S L P i u j hj) y) ↔
    ∃ v : Fin 4, y = .tripleCenter j v ∧ G.adj i u j v := by
  have hL2 := L_sub_one_ge_two hL
  obtain ⟨kL, hkL⟩ := hL.1
  constructor
  · rintro ⟨hdeg3, _, hpath, _⟩
    have hy2 : (GT).degree y ≠ 2 := by omega
    rcases deg2Path_from_portNode G L P hL hP i u (portLeafNode S i j hj) (by omega) hy2 hpath with
      ⟨_, hlen, _⟩ | ⟨hp, hlen, _⟩ | ⟨hp, ⟨hlen, _⟩ | ⟨hlen, _⟩⟩ |
      ⟨_, _, _, hlen, _⟩ | ⟨j', v, r, hi, hp_eq, hadj_g, _, hy_eq⟩
    · omega
    · have := parentLinkLen_even (portLeafNode S i j hj); omega
    · have := parentLinkLen_even ((portLeafNode S i j hj).leftChild hp); omega
    · have := parentLinkLen_even ((portLeafNode S i j hj).rightChild hp); omega
    · omega
    · have hj'eq : j = j' := portLeafNode_injective S i hj (hi ▸ S.incTriples_mem_of_incBits j' r) hp_eq
      subst hj'eq
      exact ⟨v, hy_eq, hadj_g⟩
  · rintro ⟨v, rfl, hadj_g⟩
    obtain ⟨r, hr⟩ := (S.hIncConsistent i j).mp hj
    subst hr
    refine ⟨degree_tripleCenter G L P hL hP j v, by simp [TransferVertex.port], ?_, ?_⟩
    · have hchain := deg2Path_of_chain (liveArmChain (L := L) (P := P) j v r u)
        (liveArmChain_adj G L P hL hP j v r u hadj_g) (liveArmChain_inj j v r u)
        (liveArmChain_deg2 G L P hL hP j v r u hadj_g)
      have h0 : ¬ (L = 0) := by omega
      have hsym := deg2Path_symm hchain
      simpa [liveArmChain, h0] using hsym
    · intro s hs1 hsL hs
      have hy2 : (GT).degree (.tripleCenter (S := S) (L := L) (P := P) j v) ≠ 2 := by
        rw [degree_tripleCenter]; omega
      rcases deg2Path_from_portNode G L P hL hP (S.incBits j r) u
          (portLeafNode S (S.incBits j r) j hj) hs1 hy2 hs with
        ⟨_, _, h1⟩ | ⟨_, _, h2⟩ | ⟨_, ⟨_, h3⟩ | ⟨_, h3⟩⟩ |
        ⟨_, _, _, _, h4⟩ | ⟨_, _, _, _, _, _, hlen, _⟩
      · cases h1
      · cases h2
      · cases h3
      · cases h3
      · cases h4
      · omega

/-- `FO4` formula recognizing `.tripleCenter j v` (for some `v : Fin 4`) at variable `x`. -/
noncomputable def isTripleRepFO {S : ColoredMatrixSchema} (L : ℕ)
    (j : S.TripleClass) (x : Fin 4) : FO4 :=
  let i₀ := S.incBits j 0
  let hj₀ := S.incTriples_mem_of_incBits j 0
  let u := x + 1
  let p := x + 2
  .and (FO4.degEq3 x)
    (.ex u (.and (isBitRepFO i₀ u)
      (.ex p (.and (isPortRelFO i₀ j hj₀ u p) (FO4.link L p x)))))

lemma eval_isTripleRepFO (j : S.TripleClass) (x : Fin 4) (env : Fin 4 → TransferVertex S L P) :
    (isTripleRepFO L j x).eval (GT) env ↔ ∃ v : Fin 4, env x = .tripleCenter j v := by
  have hL2 := L_sub_one_ge_two hL
  have hne1 : x ≠ x + 1 := fin4_ne_add1 x
  have hne2 : x ≠ x + 2 := fin4_ne_add2 x
  have hne12 : x + 1 ≠ x + 2 := fin4_add1_ne_add2 x
  simp only [isTripleRepFO, FO4.eval_and, FO4.eval_ex,
    FO4.eval_degEq3 (GT) (transferGraph_degree_le_three G L P hL hP),
    eval_isBitRepFO G L P hL hP,
    eval_isPortRelFO G L P hL hP (S.incBits j 0) j (S.incTriples_mem_of_incBits j 0) (x + 1) (x + 2) hne12,
    eval_link_iff_deg2Path (GT) L (by omega) (x + 2) x hne2.symm,
    Function.update_self, Function.update_of_ne hne12, Function.update_of_ne hne2,
    Function.update_of_ne hne1]
  constructor
  · rintro ⟨hdeg3, _, ⟨u, rfl⟩, _, ⟨u', _, rfl⟩, hne_py, hpath, hmin⟩
    have hlink := (linkL_from_port_iff G L P hL hP (S.incBits j 0) u' j
      (S.incTriples_mem_of_incBits j 0) (env x)).mp ⟨hdeg3, hne_py, hpath, hmin⟩
    rcases hlink with ⟨v, hv, _⟩
    exact ⟨v, hv⟩
  · rintro ⟨v, hv⟩
    obtain ⟨u, hu, _⟩ := G.existsUnique_bit0_adj j v
    have hlink := (linkL_from_port_iff G L P hL hP (S.incBits j 0) u j
      (S.incTriples_mem_of_incBits j 0) (env x)).mpr ⟨v, hv, hu⟩
    refine ⟨hlink.1, TransferVertex.bitRep S L P (S.incBits j 0) u, ⟨u, rfl⟩,
      TransferVertex.port S L P (S.incBits j 0) u j (S.incTriples_mem_of_incBits j 0),
      ⟨u, rfl, rfl⟩, hlink.2⟩

/-- Binary `FO4` formula recognizing original adjacency between bit class `i` and triple class `j`. -/
noncomputable def origAdjFO {S : ColoredMatrixSchema} (L : ℕ)
    (i : S.BitClass) (j : S.TripleClass) (hj : j ∈ S.incTriples i)
    (x y : Fin 4) : FO4 :=
  let p := FO4.thirdVar x y
  .bigAnd [
    isBitRepFO i x,
    isTripleRepFO L j y,
    .ex p (.and (isPortRelFO i j hj x p) (FO4.link L p y))
  ]

lemma eval_origAdjFO (i : S.BitClass) (j : S.TripleClass) (hj : j ∈ S.incTriples i)
    (x y : Fin 4) (env : Fin 4 → TransferVertex S L P) :
    (origAdjFO L i j hj x y).eval (GT) env ↔
      ∃ (u : Fin (S.bitSize i)) (v : Fin 4),
        env x = TransferVertex.bitRep S L P i u ∧
        env y = .tripleCenter j v ∧
        G.adj i u j v := by
  have hL2 := L_sub_one_ge_two hL
  have hpx : x ≠ FO4.thirdVar x y := (FO4.thirdVar_ne_left x y).symm
  have hpy : FO4.thirdVar x y ≠ y := FO4.thirdVar_ne_right x y
  simp only [origAdjFO, FO4.eval_bigAnd, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, FO4.eval_ex, FO4.eval_and,
    eval_isBitRepFO G L P hL hP,
    eval_isTripleRepFO G L P hL hP,
    eval_isPortRelFO G L P hL hP i j hj x (FO4.thirdVar x y) hpx,
    eval_link_iff_deg2Path (GT) L (by omega) (FO4.thirdVar x y) y hpy,
    Function.update_self, Function.update_of_ne hpx, Function.update_of_ne hpy.symm]
  constructor
  · rintro ⟨⟨u, hx⟩, ⟨v, hy⟩, _, ⟨u', hx', rfl⟩, hne_py, hpath, hmin⟩
    have hu_eq : u' = u := by
      have h := hx'.symm.trans hx
      dsimp [TransferVertex.bitRep] at h
      injection h with _ h2 _
    subst hu_eq
    have hdeg3 : (GT).degree (env y) = 3 := by rw [hy]; exact degree_tripleCenter G L P hL hP j v
    have hlink := (linkL_from_port_iff G L P hL hP i u' j hj (env y)).mp
      ⟨hdeg3, hne_py, hpath, hmin⟩
    rcases hlink with ⟨v', hy', hadj_g⟩
    have hv_eq : v' = v := by
      have h := hy'.symm.trans hy
      injection h with _ h2
    subst hv_eq
    exact ⟨u', v', hx, hy, hadj_g⟩
  · rintro ⟨u, v, hx, hy, hadj_g⟩
    have hlink := (linkL_from_port_iff G L P hL hP i u j hj (env y)).mpr ⟨v, hy, hadj_g⟩
    exact ⟨⟨u, hx⟩, ⟨v, hy⟩, TransferVertex.port S L P i u j hj, ⟨u, hx, rfl⟩, hlink.2⟩

end FO4Formulas

/-! ### Section 5: Strategy Projection and `yes_transfer` -/

section YesTransfer

/-- Canonical embedding of original vertices into `TransferVertex S L P`. -/
def rep {S : ColoredMatrixSchema} (L P : ℕ) : OrigVertex S → TransferVertex S L P
  | .bit i u => TransferVertex.bitRep S L P i u
  | .triple j v => .tripleCenter j v

lemma rep_injective {S : ColoredMatrixSchema} (L P : ℕ) :
    Function.Injective (rep (S := S) L P) := by
  intro x y h
  cases x <;> cases y <;> simp only [rep, TransferVertex.bitRep] at h
  · injection h with h1 h2 _
    subst h1
    have := eq_of_heq h2
    subst this
    rfl
  · cases h
  · cases h
  · injection h with h1 h2
    subst h1; subst h2; rfl

/-- Lift a colored pebble position on `OrigVertex S` to an uncolored pebble position on
`TransferVertex S L P` via `rep L P`. -/
def liftPos {S : ColoredMatrixSchema} (L P : ℕ) {m : ℕ}
    (opos : Fin m → Option (OrigVertex S × OrigVertex S)) :
    Fin m → Option (TransferVertex S L P × TransferVertex S L P) :=
  fun s => (opos s).map fun p => (rep L P p.1, rep L P p.2)

lemma liftPos_empty {S : ColoredMatrixSchema} (L P : ℕ) (m : ℕ) :
    liftPos (S := S) L P (emptyPos m) = emptyPos m := by
  funext s; rfl

lemma liftPos_update {S : ColoredMatrixSchema} (L P : ℕ) {m : ℕ}
    (opos : Fin m → Option (OrigVertex S × OrigVertex S))
    (s : Fin m) (x y : OrigVertex S) :
    liftPos L P (Function.update opos s (some (x, y))) =
      Function.update (liftPos L P opos) s (some (rep L P x, rep L P y)) := by
  funext t
  by_cases h : t = s
  · subst h; simp [liftPos]
  · simp [liftPos, h]

/-- Pigeonhole principle on finite types: any sequence `f : ℕ → α` into a `Fintype α`
assumes some value infinitely often. -/
private lemma exists_frequently_eq {α : Type*} [Fintype α] (f : ℕ → α) :
    ∃ a : α, ∀ n : ℕ, ∃ k : ℕ, n ≤ k ∧ f k = a := by
  by_contra hall
  push Not at hall
  choose bound hbound using hall
  let N : ℕ := Finset.univ.sup bound
  have hle : bound (f N) ≤ N := Finset.le_sup (f := bound) (Finset.mem_univ (f N))
  exact hbound (f N) N hle rfl

/-- For finite graphs, an infinite-round winning position in `DuplicatorWinsUncolored`
admits a single bijection `F : V₀ ≃ V₁` valid for all future rounds simultaneously. -/
private lemma duplicatorWinsUncolored_step_equiv {V₀ V₁ : Type*}
    [Fintype V₀] [DecidableEq V₀] [Fintype V₁] [DecidableEq V₁]
    {G₀ : SimpleGraph V₀} {G₁ : SimpleGraph V₁} {m : ℕ}
    {pos : Fin m → Option (V₀ × V₁)}
    (hwin : DuplicatorWinsUncolored G₀ G₁ m pos) (s : Fin m) :
    ∃ F : V₀ ≃ V₁, ∀ x : V₀,
      DuplicatorWinsUncolored G₀ G₁ m (Function.update pos s (some (x, F x))) := by
  have hchoose : ∀ n : ℕ, ∃ F : V₀ ≃ V₁,
      ∀ x : V₀, DuplicatorWinsNUncolored G₀ G₁ m n (Function.update pos s (some (x, F x))) :=
    fun n => (hwin (n + 1)).2 s
  choose Fseq hFseq using hchoose
  obtain ⟨F, hF⟩ := exists_frequently_eq Fseq
  refine ⟨F, fun x n => ?_⟩
  obtain ⟨k, hnk, hFk⟩ := hF n
  rw [← hFk]
  exact DuplicatorWinsN_mono hnk (hFseq k x)

/-- If `pos` is winning in the uncolored bijective `m`-pebble game (`m ≥ 4`) and pairs
`(rep L P x, y)` at slot `s`, then `y = rep L P x'` for some `x'` of the same color as `x`. -/
private lemma paired_with_rep_same_color {S : ColoredMatrixSchema}
    (G₀ G₁ : ColoredMatrixGraph S)
    (L P : ℕ) (hL : Odd L ∧ (L = 3 ∨ 23 ≤ L)) (hP : 3 ≤ P)
    {m : ℕ} (hm : 4 ≤ m)
    (tpos : Fin m → Option (TransferVertex S L P × TransferVertex S L P))
    (hwin : DuplicatorWinsUncolored (transferGraph G₀ L P hL hP) (transferGraph G₁ L P hL hP) m tpos)
    (s : Fin m) (x : OrigVertex S) (y : TransferVertex S L P)
    (hs : tpos s = some (rep L P x, y)) :
    ∃ x' : OrigVertex S, y = rep L P x' ∧ x.color = x'.color := by
  cases x with
  | bit i u =>
      have hpres := fo4_preserved_unary hm tpos hwin s (rep L P (.bit i u)) y hs
        (isBitRepFO i 0) (fun env env' h0 => by
          rw [eval_isBitRepFO G₁ L P hL hP, eval_isBitRepFO G₁ L P hL hP, h0])
      have h0 : (isBitRepFO i 0).eval (transferGraph G₀ L P hL hP) (fun _ => rep L P (.bit i u)) :=
        (eval_isBitRepFO G₀ L P hL hP i 0 _).mpr ⟨u, rfl⟩
      obtain ⟨u', hu'⟩ := (eval_isBitRepFO G₁ L P hL hP i 0 _).mp (hpres.mp h0)
      exact ⟨.bit i u', hu', rfl⟩
  | triple j v =>
      have hpres := fo4_preserved_unary hm tpos hwin s (rep L P (.triple j v)) y hs
        (isTripleRepFO L j 0) (fun env env' h0 => by
          rw [eval_isTripleRepFO G₁ L P hL hP, eval_isTripleRepFO G₁ L P hL hP, h0])
      have h0 : (isTripleRepFO L j 0).eval (transferGraph G₀ L P hL hP)
          (fun _ => rep L P (.triple j v)) :=
        (eval_isTripleRepFO G₀ L P hL hP j 0 _).mpr ⟨v, rfl⟩
      obtain ⟨v', hv'⟩ := (eval_isTripleRepFO G₁ L P hL hP j 0 _).mp (hpres.mp h0)
      exact ⟨.triple j v', hv', rfl⟩

/-- **YES-direction (converse) transfer theorem** for every `m ≥ 4`:
if Duplicator wins the uncolored bijective `m`-pebble game on the transfer graphs,
then Duplicator wins the colored bijective `m`-pebble game on the original colored matrix graphs. -/
theorem yes_transfer {S : ColoredMatrixSchema} (G₀ G₁ : ColoredMatrixGraph S)
    (L P : ℕ) (hL : Odd L ∧ (L = 3 ∨ 23 ≤ L)) (hP : 3 ≤ P)
    {m : ℕ} (hm : 4 ≤ m) :
    DuplicatorWinsUncolored (transferGraph G₀ L P hL hP) (transferGraph G₁ L P hL hP) m (emptyPos m) →
    DuplicatorWins G₀.toSimpleGraph G₁.toSimpleGraph OrigVertex.color OrigVertex.color m (emptyPos m) := by
  intro hwin0
  let T₀ := transferGraph G₀ L P hL hP
  let T₁ := transferGraph G₁ L P hL hP
  let Inv : (Fin m → Option (OrigVertex S × OrigVertex S)) → Prop :=
    fun opos => DuplicatorWinsUncolored T₀ T₁ m (liftPos L P opos)
  have hiso : ∀ opos, Inv opos →
      IsPartialIso G₀.toSimpleGraph G₁.toSimpleGraph OrigVertex.color OrigVertex.color opos := by
    intro opos hwin a b x y x' y' ha hb
    have ha' : liftPos L P opos a = some (rep L P x, rep L P x') := by simp [liftPos, ha]
    have hb' : liftPos L P opos b = some (rep L P y, rep L P y') := by simp [liftPos, hb]
    have heq_rep : rep L P x = rep L P y ↔ rep L P x' = rep L P y' :=
      ((hwin 0) a b (rep L P x) (rep L P y) (rep L P x') (rep L P y') ha' hb').1
    have heq : x = y ↔ x' = y' := by
      constructor
      · intro h; exact rep_injective L P (heq_rep.mp (congrArg (rep L P) h))
      · intro h; exact rep_injective L P (heq_rep.mpr (congrArg (rep L P) h))
    obtain ⟨x'', hx'', hcolx⟩ := paired_with_rep_same_color G₀ G₁ L P hL hP hm
      (liftPos L P opos) hwin a x (rep L P x') ha'
    have hx'_eq : x' = x'' := rep_injective L P hx''
    subst hx'_eq
    obtain ⟨y'', hy'', hcoly⟩ := paired_with_rep_same_color G₀ G₁ L P hL hP hm
      (liftPos L P opos) hwin b y (rep L P y') hb'
    have hy'_eq : y' = y'' := rep_injective L P hy''
    subst hy'_eq
    refine ⟨heq, ?_, hcolx⟩
    by_cases hab : a = b
    · subst hab
      rw [ha] at hb
      injection hb with hpair
      have hxy : x = y := (Prod.mk.inj hpair).1
      have hxy' : x' = y' := (Prod.mk.inj hpair).2
      subst hxy; subst hxy'
      simp
    · cases x with
      | bit i u =>
          cases x' with
          | triple _ _ => simp [OrigVertex.color] at hcolx
          | bit i' u' =>
              have hi : i = i' := Sum.inl.inj hcolx
              subst hi
              cases y with
              | bit _ _ =>
                  cases y' with
                  | bit _ _ => simp
                  | triple _ _ => simp [OrigVertex.color] at hcoly
              | triple j v =>
                  cases y' with
                  | bit _ _ => simp [OrigVertex.color] at hcoly
                  | triple j' v' =>
                      have hj : j = j' := Sum.inr.inj hcoly
                      subst hj
                      simp only [ColoredMatrixGraph.toSimpleGraph_adj_bit_triple]
                      by_cases hinc : j ∈ S.incTriples i
                      · have hpres := fo4_preserved_binary hm (liftPos L P opos) hwin a b hab
                          (rep L P (.bit i u)) (rep L P (.triple j v))
                          (rep L P (.bit i u')) (rep L P (.triple j v'))
                          ha' hb' (origAdjFO L i j hinc 0 1)
                          (fun env env' h0 h1 => by
                            rw [eval_origAdjFO G₀ L P hL hP, eval_origAdjFO G₀ L P hL hP, h0, h1])
                          (fun env env' h0 h1 => by
                            rw [eval_origAdjFO G₁ L P hL hP, eval_origAdjFO G₁ L P hL hP, h0, h1])
                          (fun k => if k = 0 then rep L P (.bit i u) else rep L P (.triple j v))
                          (fun k => if k = 0 then rep L P (.bit i u') else rep L P (.triple j v'))
                          (by simp) (by simp) (by simp) (by simp)
                        rw [eval_origAdjFO G₀ L P hL hP, eval_origAdjFO G₁ L P hL hP] at hpres
                        constructor
                        · intro hadj0
                          obtain ⟨u₁, v₁, hu₁, hv₁, hadj1⟩ := hpres.mp ⟨u, v, by simp [rep], by simp [rep], hadj0⟩
                          have hu_eq : u' = u₁ := by
                            simp only [↓reduceIte, rep, TransferVertex.bitRep] at hu₁
                            injection hu₁ with _ h2 _
                          have hv_eq : v' = v₁ := by
                            have h10 : ¬ ((1 : Fin 4) = 0) := by decide
                            simp only [h10, ↓reduceIte, rep] at hv₁
                            injection hv₁ with _ h2
                          rwa [hu_eq, hv_eq]
                        · intro hadj1
                          obtain ⟨u₁, v₁, hu₁, hv₁, hadj0⟩ := hpres.mpr ⟨u', v', by simp [rep], by simp [rep], hadj1⟩
                          have hu_eq : u = u₁ := by
                            simp only [↓reduceIte, rep, TransferVertex.bitRep] at hu₁
                            injection hu₁ with _ h2 _
                          have hv_eq : v = v₁ := by
                            have h10 : ¬ ((1 : Fin 4) = 0) := by decide
                            simp only [h10, ↓reduceIte, rep] at hv₁
                            injection hv₁ with _ h2
                          rwa [hu_eq, hv_eq]
                      · exact ⟨fun h => (hinc (G₀.adj_only_inc i u j v h)).elim,
                          fun h => (hinc (G₁.adj_only_inc i u' j v' h)).elim⟩
      | triple j v =>
          cases x' with
          | bit _ _ => simp [OrigVertex.color] at hcolx
          | triple j' v' =>
              have hj : j = j' := Sum.inr.inj hcolx
              subst hj
              cases y with
              | triple _ _ =>
                  cases y' with
                  | triple _ _ => simp
                  | bit _ _ => simp [OrigVertex.color] at hcoly
              | bit i u =>
                  cases y' with
                  | triple _ _ => simp [OrigVertex.color] at hcoly
                  | bit i' u' =>
                      have hi : i = i' := Sum.inl.inj hcoly
                      subst hi
                      simp only [ColoredMatrixGraph.toSimpleGraph_adj_triple_bit]
                      by_cases hinc : j ∈ S.incTriples i
                      · have hpres := fo4_preserved_binary hm (liftPos L P opos) hwin b a (Ne.symm hab)
                          (rep L P (.bit i u)) (rep L P (.triple j v))
                          (rep L P (.bit i u')) (rep L P (.triple j v'))
                          hb' ha' (origAdjFO L i j hinc 0 1)
                          (fun env env' h0 h1 => by
                            rw [eval_origAdjFO G₀ L P hL hP, eval_origAdjFO G₀ L P hL hP, h0, h1])
                          (fun env env' h0 h1 => by
                            rw [eval_origAdjFO G₁ L P hL hP, eval_origAdjFO G₁ L P hL hP, h0, h1])
                          (fun k => if k = 0 then rep L P (.bit i u) else rep L P (.triple j v))
                          (fun k => if k = 0 then rep L P (.bit i u') else rep L P (.triple j v'))
                          (by simp) (by simp) (by simp) (by simp)
                        rw [eval_origAdjFO G₀ L P hL hP, eval_origAdjFO G₁ L P hL hP] at hpres
                        constructor
                        · intro hadj0
                          obtain ⟨u₁, v₁, hu₁, hv₁, hadj1⟩ := hpres.mp ⟨u, v, by simp [rep], by simp [rep], hadj0⟩
                          have hu_eq : u' = u₁ := by
                            simp only [↓reduceIte, rep, TransferVertex.bitRep] at hu₁
                            injection hu₁ with _ h2 _
                          have hv_eq : v' = v₁ := by
                            have h10 : ¬ ((1 : Fin 4) = 0) := by decide
                            simp only [h10, ↓reduceIte, rep] at hv₁
                            injection hv₁ with _ h2
                          rwa [hu_eq, hv_eq]
                        · intro hadj1
                          obtain ⟨u₁, v₁, hu₁, hv₁, hadj0⟩ := hpres.mpr ⟨u', v', by simp [rep], by simp [rep], hadj1⟩
                          have hu_eq : u = u₁ := by
                            simp only [↓reduceIte, rep, TransferVertex.bitRep] at hu₁
                            injection hu₁ with _ h2 _
                          have hv_eq : v = v₁ := by
                            have h10 : ¬ ((1 : Fin 4) = 0) := by decide
                            simp only [h10, ↓reduceIte, rep] at hv₁
                            injection hv₁ with _ h2
                          rwa [hu_eq, hv_eq]
                      · exact ⟨fun h => (hinc (G₀.adj_only_inc i u j v h)).elim,
                          fun h => (hinc (G₁.adj_only_inc i u' j v' h)).elim⟩
  have hstep : ∀ opos, Inv opos → ∀ s : Fin m,
      ∃ f : OrigVertex S ≃ OrigVertex S,
        ∀ x : OrigVertex S, Inv (Function.update opos s (some (x, f x))) := by
    intro opos hwin s
    obtain ⟨F, hF⟩ := duplicatorWinsUncolored_step_equiv hwin s
    have hmap : ∀ v : OrigVertex S, ∃ v' : OrigVertex S, F (rep L P v) = rep L P v' := by
      intro v
      have hwin_v := hF (rep L P v)
      obtain ⟨v', hv', _⟩ := paired_with_rep_same_color G₀ G₁ L P hL hP hm
        (Function.update (liftPos L P opos) s (some (rep L P v, F (rep L P v))))
        hwin_v s v (F (rep L P v)) (by simp)
      exact ⟨v', hv'⟩
    choose fFun hfFun using hmap
    have hfInj : Function.Injective fFun := by
      intro v₁ v₂ h
      apply rep_injective L P
      apply F.injective
      rw [hfFun v₁, hfFun v₂, h]
    have hfBij : Function.Bijective fFun :=
      Finite.injective_iff_bijective.mp hfInj
    let f : OrigVertex S ≃ OrigVertex S := Equiv.ofBijective fFun hfBij
    refine ⟨f, fun x => ?_⟩
    dsimp only [Inv]
    rw [liftPos_update]
    have hfx : rep L P (f x) = F (rep L P x) := (hfFun x).symm
    rw [hfx]
    exact hF (rep L P x)
  exact DuplicatorWins_of_invariant Inv hiso hstep (by simpa [Inv, liftPos_empty] using hwin0)

end YesTransfer

end WlTransfer
