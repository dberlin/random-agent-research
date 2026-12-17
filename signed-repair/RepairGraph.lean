module
public import RepairBasis
@[expose] public section
noncomputable section
namespace SignedRepair
open Finset

abbrev Graph (n : ℕ) := Fin n → Fin n → Bool

/-- CLIQUE on the symmetric part of the input adjacency matrix. -/
def Clique {n : ℕ} (g : Graph n) (k : ℕ) := ∃ T : Finset (Fin n), k ≤ T.card ∧
  ∀ i ∈ T, ∀ j ∈ T, i ≠ j → g i j = true

namespace Graph
abbrev V (n k : ℕ) := Option (Fin n ⊕ Fin k)
/-- We keep labelled copies of helpers. Padding by copies rather than extra
    cliques amplifies the quadratic charge without solving any graph problem. -/
abbrev H (n k r : ℕ) := V n k × V n k × Fin (r+1)
abbrev Item (n k r : ℕ) := V n k ⊕ H n k r
variable {n k r : ℕ} (g : Graph n)

def edge : V n k → V n k → Bool
  | some (.inl i), some (.inl j) => g i j && g j i
  | some (.inr _), some (.inr _) => true
  | _, _ => false

theorem sym (i j : V n k) : edge g i j = edge g j i := by
  rcases i with _ | (_ | _) <;> rcases j with _ | (_ | _) <;> simp [edge, Bool.and_comm]

def order (n k : ℕ) : List (V n k) := none ::
  (List.finRange n).map (fun i => some (.inl i)) ++ (List.finRange k).map (fun i => some (.inr i))

theorem mem_order (i : V n k) : i ∈ order n k := by
  rcases i with _ | (i | i) <;> simp [order]

def extend (S : Finset (V n k)) : List (V n k) → Finset (V n k)
  | [] => S
  | i :: l => extend (if ∀ j ∈ S, edge g i j = false then insert i S else S) l

def Stable (S : Finset (V n k)) := ∀ i ∈ S, ∀ j ∈ S, i ≠ j → edge g i j = false

theorem greedy (l : List (V n k)) (S : Finset (V n k)) (hs : Stable g S) :
    S ⊆ extend g S l ∧ Stable g (extend g S l) ∧
    ∀ i ∈ l, i ∉ extend g S l → ∃ j ∈ extend g S l, edge g i j = true := by
  induction l generalizing S with
  | nil => exact ⟨Subset.rfl, hs, by simp⟩
  | cons i l ih =>
    rw [extend]
    split
    next he =>
      have ht : Stable g (insert i S) := by
        intro u hu v hv huv
        rcases mem_insert.mp hu with h | hu' <;> rcases mem_insert.mp hv with h' | hv'
        · exact (huv (h.trans h'.symm)).elim
        · subst u; exact he _ hv'
        · subst v; rw [sym]; exact he _ hu'
        · exact hs _ hu' _ hv' huv
      obtain ⟨h1,h2,h3⟩ := ih _ ht
      refine ⟨(subset_insert _ _).trans h1,h2,fun u hu hn => ?_⟩
      rcases List.mem_cons.mp hu with rfl | hu
      · exact (hn (h1 (mem_insert_self _ _))).elim
      · exact h3 _ hu hn
    next he =>
      obtain ⟨h1,h2,h3⟩ := ih _ hs
      refine ⟨h1,h2,fun u hu hn => ?_⟩
      rcases List.mem_cons.mp hu with hu | hu
      · subst u; push Not at he
        obtain ⟨v,hv,hiv⟩ := he
        exact ⟨v,h1 hv,by simpa using hiv⟩
      · exact h3 _ hu hn

def seed (p : H n k r) : Finset (V n k) :=
  if edge g p.1 p.2.1 then {p.1} else {p.1,p.2.1}

def members (p : H n k r) := extend g (seed g p) (order n k)

theorem spec (p : H n k r) : seed g p ⊆ members g p ∧ Stable g (members g p) ∧
    ∀ i, i ∉ members g p → ∃ j ∈ members g p, edge g i j = true := by
  have hs : Stable g (seed g p) := by
    unfold seed
    split
    · simp [Stable]
    next he =>
      intro i hi j hj hij
      simp only [mem_insert,mem_singleton] at hi hj
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> try contradiction
      · simpa using he
      · rw [sym]; simpa using he
  obtain ⟨h1,h2,h3⟩ := greedy g (order n k) _ hs
  exact ⟨h1,h2,fun i => h3 i (mem_order i)⟩

theorem hub (p : H n k r) : none ∈ members g p := by
  by_contra h
  obtain ⟨j,_,hj⟩ := (spec g p).2.2 none h
  simp [edge] at hj

theorem covered (i j : V n k) (he : edge g i j = false) (r : ℕ) :
    ∃ p : H n k r, i ∈ members g p ∧ j ∈ members g p := by
  let p : H n k r := (i,j,0)
  exact ⟨p,(spec g p).1 (by simp [seed,p,he]),(spec g p).1 (by simp [seed,p,he])⟩

def wt : Item n k r → ℕ
  | .inl _ => 1
  | .inr _ => k - 1

def charge : Item n k r → Item n k r → ℕ
  | .inl i, .inl j => if i = j ∨ edge g i j then 0 else 1
  | .inl i, .inr p | .inr p, .inl i => if i ∈ members g p then 0 else 1
  | .inr p, .inr q => if p = q then 0 else k-1

def game (k r : ℕ) : Game (Item n k r) where
  K := k
  w := wt
  q := charge g
  symm := by
    rintro (i|p) (j|q) <;> simp only [charge]
    · simp only [sym g i j, eq_comm (a := i) (b := j)]
    · simp only [eq_comm (a := p) (b := q)]
  diag := by rintro (i|p) <;> simp [charge]

def dummy (n k r : ℕ) (i : Fin k) : Item n k r := .inl (some (.inr i))
def D (n k r : ℕ) := univ.image (dummy n k r)
def hubItem (n k r : ℕ) : Item n k r := .inl none

theorem ordinary (hk : 2 ≤ k) (r : ℕ) (i : V n k) :
    (game g k r).Ordinary (hubItem n k r) (.inl i) := by
  obtain ⟨p,hi,_⟩ := covered g i none (by rcases i with _|(_|_) <;> rfl) r
  refine ⟨.inr p, ?_⟩
  simp [Game.Link, game, hubItem, charge, wt, hub g, hi]; omega

theorem cross (hk : 2 ≤ k) (i : V n k) (p : H n k r) (h : i ∉ members g p) :
    ∃ j ∈ members g p, i ≠ j ∧ charge (r := r) g (.inl i) (.inl j) = 0 ∧
      1 + (k-1) + 1 = k + 1 := by
  obtain ⟨j,hj,he⟩ := (spec g p).2.2 i h
  exact ⟨j,hj,by rintro rfl; contradiction,by simp [charge, he], by omega⟩

theorem frame (hk : 2 ≤ k) (r : ℕ) :
    (game g k r).Frame (hubItem n k r) (D n k r) := by
  constructor
  · rfl
  · rintro (i|p)
    · exact .inl (ordinary g hk r i)
    · right; simp [Game.Link,game,hubItem,wt,charge,hub g]; omega
  · intro i hi j hj _
    obtain ⟨u,_,rfl⟩ := mem_image.mp hi
    obtain ⟨v,_,rfl⟩ := mem_image.mp hj
    simp [game,charge,dummy,edge]
  · intro i hi
    obtain ⟨u,_,rfl⟩ := mem_image.mp hi
    exact ordinary g hk r _
  · have hin : Function.Injective (dummy n k r) := by intro i j h; simpa [dummy] using h
    rw [Game.W,D,sum_image hin.injOn]; simp [game,dummy,wt]
  · rintro (i|p) (j|q) hn hc
    · have he : edge g i j = false := by
        by_contra! h; simp [game,charge,show edge g i j = true by simpa using h] at hc
      obtain ⟨p,hi,hj⟩ := covered g i j he r
      refine ⟨.inr p, ?_⟩
      have hne : i ≠ j := by simpa using hn
      simp [game,charge,wt,hi,hj,he,hne]; omega
    · have hi : i ∉ members g q := by intro h; simp [game,charge,h] at hc
      obtain ⟨v,hv,hiv,he,_⟩ := cross g hk i q hi
      exact ⟨.inl v,by simp [hiv],by simp,he,by simp [game,charge,hv],by simp [game,wt,charge,hi]; omega⟩
    · have hj : j ∉ members g p := by intro h; simp [game,charge,h] at hc
      obtain ⟨v,hv,hjv,he,_⟩ := cross g hk j p hj
      exact ⟨.inl v,by simp,by simp [hjv],by simp [game,charge,hv],he,by simp [game,wt,charge,hj]; omega⟩
    · have hne : p ≠ q := by simpa using hn
      exact ⟨.inl none,by simp,by simp,by simp [game,charge,hub],by simp [game,charge,hub],
        by simp [game,charge,wt,hne]; omega⟩

theorem yes (h : Clique g (k+1)) (r : ℕ) : ∃ y, (game g k r).score y = -1 := by
  obtain ⟨S,hs,hg⟩ := h
  obtain ⟨T,ht,hc⟩ := exists_subset_card_eq hs
  let u (i : Fin n) : Item n k r := .inl (some (.inl i))
  have hin : Function.Injective u := by intro i j h; simpa [u] using h
  have hz : (game g k r).Free (T.image u) := by
    intro i hi j hj hn
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
    have hab : a ≠ b := fun e => hn (congrArg u e)
    simp [game,charge,u,edge,hg _ (ht ha) _ (ht hb) hab,hg _ (ht hb) _ (ht ha) hab.symm]
  refine ⟨(true,true,T.image u), ?_⟩
  rw [Game.score_top,Game.Q,pairs_zero _ _ hz,Game.W,sum_image hin.injOn]
  simp [game,u,wt,hc]

theorem pureBound (hk : 2 ≤ k) (h : ¬ Clique g (k+1)) (S : Finset (V n k))
    (hc : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → edge g i j = true) : S.card ≤ k := by
  by_cases org : ∃ i : Fin n, some (.inl i) ∈ S
  · obtain ⟨i,hi⟩ := org
    let u (j : Fin n) : V n k := some (.inl j)
    let T := univ.filter fun j => u j ∈ S
    have sub : S ⊆ T.image u := by
      rintro (_ | (j|j)) hj
      · exact absurd (hc _ hi _ hj (by simp)) (by simp [edge])
      · exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩,rfl⟩
      · exact absurd (hc _ hi _ hj (by simp)) (by simp [edge])
    by_contra! hc'
    apply h
    refine ⟨T,hc'.trans_le ((card_le_card sub).trans card_image_le), ?_⟩
    intro a ha b hb hn
    have he := hc (u a) (mem_filter.mp ha).2 (u b) (mem_filter.mp hb).2 (by simp [u,hn])
    exact (Bool.and_eq_true_iff.mp he).1
  · by_cases hn : none ∈ S
    · apply le_trans (card_le_one.mpr ?_) (show 1 ≤ k by omega)
      have ho (i : V n k) (hi : i ∈ S) : i = none := by
        by_contra hg; exact absurd (hc _ hn _ hi (Ne.symm hg)) (by simp [edge])
      exact fun i hi j hj => (ho i hi).trans (ho j hj).symm
    · have sub : S ⊆ univ.image (fun i : Fin k => (some (.inr i) : V n k)) := by
        rintro (_ | (i|i)) hi
        · contradiction
        · exact (org ⟨i,hi⟩).elim
        · exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
      exact (card_le_card sub).trans (card_image_le.trans (by simp))

theorem freeBound (hk : 2 ≤ k) (h : ¬ Clique g (k+1)) (S : Finset (Item n k r))
    (hf : (game g k r).Free S) : (game g k r).W S ≤ k := by
  have ord (i) (hi : i ∈ S.toLeft) (j) (hj : j ∈ S.toLeft) (hn : i ≠ j) : edge g i j = true := by
    have he := hf _ (mem_toLeft.mp hi) _ (mem_toLeft.mp hj) (by simp [hn])
    simpa [game,charge,hn] using he
  have hw : (game g k r).W S = S.toLeft.card + S.toRight.card * (k-1) := by
    unfold Game.W
    conv_lhs => arg 1; rw [← toLeft_disjSum_toRight (u := S)]
    rw [sum_disjSum]; simp [game,wt]
  rw [hw]
  by_cases he : S.toRight = ∅
  · simpa [he] using pureBound g hk h S.toLeft ord
  obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr he
  have right : S.toRight.card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    by_contra hn
    have he' := hf _ (mem_toRight.mp ha) _ (mem_toRight.mp hb) (by simp [hn])
    simp [game,charge,hn] at he'; omega
  have left : S.toLeft.card ≤ 1 := by
    have mem (i) (hi : i ∈ S.toLeft) : i ∈ members g p := by
      have he' := hf _ (mem_toLeft.mp hi) _ (mem_toRight.mp hp) (by simp)
      simpa [game,charge] using he'
    apply card_le_one.mpr
    intro i hi j hj
    by_contra hij
    have hm := (spec g p).2.1 i (mem i hi) j (mem j hj) hij
    rw [ord i hi j hj hij] at hm; contradiction
  have := Nat.mul_le_mul_right (k-1) right
  omega

/-- Deletion of an endpoint costing at most the incident charge never
    decreases W-Q. No integrality is imposed on the later competing table. -/
theorem bound (hk : 2 ≤ k) (h : ¬ Clique g (k+1)) (S : Finset (Item n k r)) :
    (game g k r).W S ≤ k + (game g k r).Q S := by
  let G := game g k r
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hf : G.Free S
    · exact (freeBound g hk h S hf).trans (Nat.le_add_right _ _)
    unfold Game.Free at hf
    push Not at hf
    obtain ⟨i,hi,j,hj,hn,hc⟩ := hf
    have step (a b : Item n k r) (ha : a ∈ S) (hb : b ∈ S) (hne : a ≠ b)
        (hw : G.w a ≤ G.q a b) : G.W S ≤ k + G.Q S := by
      have ht : G.W (S.erase a) ≤ k + G.Q (S.erase a) := ih _ (erase_ssubset ha)
      have hl := hw.trans (single_le_sum (f := G.q a) (fun _ _ => Nat.zero_le _)
        (mem_erase.mpr ⟨hne.symm,hb⟩))
      have he : G.W S = G.w a + G.W (S.erase a) := by
        unfold Game.W; exact (add_sum_erase _ _ ha).symm
      have hs := G.qins a (S.erase a) (notMem_erase _ _)
      rw [insert_erase ha] at hs
      omega
    rcases i with i|i <;> rcases j with j|j
    · apply step _ _ hi hj hn; change 1 ≤ G.q _ _; omega
    · apply step _ _ hi hj hn; change 1 ≤ G.q _ _; omega
    · apply step _ _ hj hi hn.symm; rw [G.symm]; change 1 ≤ G.q _ _; omega
    · apply step _ _ hi hj hn
      have ne : i ≠ j := by simpa using hn
      simp [G,game,wt,charge,ne]

theorem no (hk : 2 ≤ k) (h : ¬ Clique g (k+1)) (r : ℕ) (u : Row (Item n k r)) :
    0 ≤ (game g k r).score u := by
  rcases u with ⟨a,b,S⟩
  have hw : ((game g k r).W S : ℝ) ≤ (k : ℝ) + ((game g k r).Q S : ℝ) := by
    exact_mod_cast bound g hk h S
  cases a <;> cases b <;> simp [Game.score,x,lookup]
  · positivity
  · change 0 ≤ _ + (k : ℝ) + _
    linarith
end Graph
end SignedRepair
