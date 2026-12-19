module

public import Instrument

@[expose] public section
noncomputable section
open Neighbors Neighbors.Var Neighbors.Input Classical
namespace Wire.Base
variable (F : Base)

def freeze : Pin
  | raw _ => none
  | arm h => some h
  | mode => some false
  | mark i => some (decide (i % 2 = 1))

@[simp] theorem freeze_q (i) : freeze (q i) = some true := by simp [freeze,Nat.add_mod]
@[simp] theorem freeze_s (i) : freeze (sel i) = some false := by simp [freeze]

theorem hard (n : ℕ) (h : Refutes (F.full true) n) : Refutes F.source n := by
  refine Der.enlarge (h.pin freeze) ?_ le_rfl
  intro C hc
  obtain ⟨K,hk,rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨hk,hs⟩ := Finset.mem_filter.mp hk
  have dead (l : Lit) (hl : l ∈ K) (he : freeze l.1 = some l.2) : live freeze K ∈ F.source :=
    (hs l hl he).elim
  rcases Finset.mem_union.mp hk with g|g
  · rcases Finset.mem_union.mp g with g|g
    · rcases Finset.mem_union.mp g with g|g
      · rcases Finset.mem_insert.mp g with rfl|g
        · exact dead (b,true) (by simp [Neighbors.flip]) rfl
        · obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp g
          obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hl
          exact dead (q i,true) (by simp [Neighbors.flip]) (freeze_q _)
      · obtain ⟨i,hi,hg⟩ := Finset.mem_biUnion.mp g
        rcases Finset.mem_insert.mp hg with rfl|hg
        · refine Finset.mem_image.mpr ⟨i,hi,?_⟩
          ext l
          constructor
          · intro hl
            obtain ⟨j,_,he⟩ := F.data i hi l hl
            exact Finset.mem_filter.mpr ⟨by simp [inputs,hl],by simp [he,freeze]⟩
          · intro hl
            obtain ⟨hl,hh⟩ := Finset.mem_filter.mp hl
            simp only [inputs,Finset.mem_insert] at hl
            rcases hl with rfl|rfl|hh'
            · simp [Neighbors.flip] at hh
            · exact (show False from by simp [freeze] at hh).elim
            · exact hh'
        · obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hg
          exact dead (q i,true) (by simp) (freeze_q _)
    · obtain ⟨A,_,hj⟩ := Finset.mem_biUnion.mp g
      obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hj
      exact dead (sel (F.code A),false) (by simp [test,Neighbors.flip,flag]) (freeze_s _)
  rcases Finset.mem_union.mp g with g|g
  · simp only [inverter,Finset.mem_insert,Finset.mem_singleton] at g
    rcases g with rfl|rfl
    · exact dead (b,true) (by simp [negGate,b]) rfl
    · exact dead (w,false) (by simp [negGate]) rfl
  simp only [checks,Finset.mem_insert,Finset.mem_image] at g
  rcases g with rfl|rfl|rfl|⟨j,_,rfl⟩
  · exact dead (t,false) (by simp [lock]) rfl
  · exact dead (w,false) (by simp [forward]) rfl
  · exact dead (a,false) (by simp [challenge,back]) rfl
  · exact dead (a,false) (by simp [pinX,back]) rfl

def budget := weight F.core + F.core.card + F.X.card + 5

theorem unlock : Der (F.full false) {{(t,false)}} (weight F.core + F.core.card) := by
  let S := F.full false
  let units := fun C => ({Neighbors.flip (F.flag C)} : Clause)
  have p : Der S (F.core.image units) (weight F.core) := by
    apply Der.collect F.core units (fun C => C.card)
    intro C hc
    apply Der.strip
    · exact ⟨C,by simp [S,full,body,hc], Finset.subset_union_left⟩
    · intro l hl
      have hh : F.test C l ∈ F.tests := Finset.mem_biUnion.mpr ⟨C,hc,Finset.mem_image_of_mem _ hl⟩
      exact ⟨F.test C l,by simp [S,full,body,hh],by intro k hk; simpa [test,units,or_comm] using hk⟩
  refine .seq (addTo p) (Der.strip F.flags _ ?_ ?_) (Nat.add_le_add_left Finset.card_image_le _)
  · refine ⟨F.lock,Finset.mem_union_right _ (by simp [full,checks]),?_⟩
    intro l hl; simpa [lock,or_comm] using hl
  · intro l hl
    obtain ⟨C,hc,rfl⟩ := Finset.mem_image.mp hl
    exact ⟨units C,Finset.mem_union_left _ (Finset.mem_image_of_mem _ hc),by simp [units]⟩

theorem easy : Refutes (F.full false) F.budget := by
  let S := F.full false
  have c : Der S {back} F.X.card := by
    refine Der.enlarge (Der.strip F.dataBits back ?_ ?_) (Finset.Subset.refl S) Finset.card_image_le
    · exact known (show F.challenge ∈ S by simp [S,full,checks])
    · intro l hl
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hl
      have : pinX i ∈ F.X.image pinX := Finset.mem_image_of_mem _ hi
      exact known (show pinX i ∈ S by simp [S,full,checks,this])
  let T : Pool := {back} ∪ S
  have p : Der T {{(t,true),(a,true)}} 1 := by
    apply single (w,false)
    · exact ⟨forward,by simp [T,S,full,checks],by intro l hl; simp [forward] at hl; simp; tauto⟩
    · exact ⟨negGate false true,by simp [T,S,full,inverter],by intro l hl; simp [negGate] at hl; simp [Neighbors.flip,a]; tauto⟩
  have r : Der T {{(t,true),(a,false)}} 1 := by
    apply single (w,true)
    · exact ⟨back,by simp [T],by intro l hl; simp [back] at hl; simp; tauto⟩
    · exact ⟨negGate false false,by simp [T,S,full,inverter],by intro l hl; simp [negGate] at hl; simp [Neighbors.flip,a]; tauto⟩
  have e : Der T {{(t,true)}} 3 := by
    refine .seq (p.both r (by decide : 1+1 ≤ 2)) (single (a,true) ?_ ?_) (by decide)
    · exact ⟨{(t,true),(a,true)},by simp,by intro l hl; simpa [or_comm] using hl⟩
    · exact ⟨{(t,true),(a,false)},by simp,by intro l hl; simpa [Neighbors.flip,or_comm] using hl⟩
  have d : Der S {{(t,true)}} (F.X.card + 3) := .seq (addTo c) e le_rfl
  exact .seq (d.both F.unlock le_rfl) (single (t,true) (known (by simp)) (known (by simp [Neighbors.flip])))
    (by unfold budget; omega)

/-- Cost in literals of the whole instance, controls and assertion included. -/
theorem linear (h : Bool) : weight (F.full h) ≤ 6 * F.budget := by
  have ht : weight F.tests ≤ 2 * weight F.core := by
    have aux (J : Pool) : weight (J.biUnion fun C => C.image (F.test C)) ≤ 2 * weight J := by
      induction J using Finset.induction_on with
      | empty => simp [weight]
      | @insert C J hc ih =>
        rw [Finset.biUnion_insert]
        have ha : weight (C.image (F.test C)) ≤ 2*C.card := by
          apply (weight_image _ _).trans
          have hh (l) : (F.test C l).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
          simpa [Nat.mul_comm] using Finset.sum_le_sum (s := C) (g := fun _ => 2) (fun l _ => hh l)
        have e : weight (insert C J) = C.card + weight J := by simp [weight,hc]
        rw [e]; apply (weight_union _ _).trans; omega
    exact aux _
  have hb : weight F.body ≤ weight F.core + 2 * weight F.core :=
    (weight_union _ _).trans (Nat.add_le_add_left ht _)
  have hi : weight (inverter h) ≤ 4 := by
    rw [inverter,← Finset.singleton_union]
    apply (weight_union _ _).trans
    simp [weight,negGate,w]
  have hp : weight (F.X.image pinX) ≤ F.X.card * 4 := by
    apply (weight_image _ _).trans
    have e (j) : (pinX j).card ≤ 4 := by simp [pinX,back,a,t,w]
    simpa using Finset.sum_le_sum (s := F.X) (g := fun _ => 4) (fun j _ => e j)
  have hl : F.lock.card ≤ F.core.card+1 := (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_image_le)
  have hc : F.challenge.card ≤ F.X.card+3 := (Finset.card_union_le F.dataBits back).trans (Nat.add_le_add Finset.card_image_le (by simp [back,t,a,w]))
  have hf : forward.card ≤ 3 := by simp [forward,t,a,w]
  have addW (C : Clause) (P : Pool) : weight (insert C P) ≤ C.card + weight P := by
    rw [← Finset.singleton_union]; apply (weight_union _ _).trans; simp [weight]
  apply (weight_union _ _).trans
  apply (Nat.add_le_add hb (weight_union _ _)).trans
  apply (Nat.add_le_add_left (Nat.add_le_add hi (addW F.lock _)) _).trans
  have j := addW forward (insert F.challenge (F.X.image pinX))
  have k := addW F.challenge (F.X.image pinX)
  unfold budget
  omega

def volume := (∑ i ∈ F.I, ((F.row i).card + 1)) + F.X.card + 1

theorem gateCost (o : Lit) (D : Clause) :
    weight (Gate o D) + (Gate o D).card ≤ 4*D.card + 2 := by
  let A := insert (Neighbors.flip o) D
  let P := D.image fun l => ({o,Neighbors.flip l} : Clause)
  have h : weight P ≤ 2 * D.card := by
    apply (weight_image _ _).trans
    have hh (l : Lit) : ({o,Neighbors.flip l} : Clause).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
    simpa [Nat.mul_comm] using Finset.sum_le_sum (s := D) (g := fun _ => 2) (fun l _ => hh l)
  have hw : weight (insert A P) ≤ A.card + weight P := by
    rw [← Finset.singleton_union]; apply (weight_union _ _).trans; simp [weight]
  have ha : A.card ≤ D.card + 1 := Finset.card_insert_le _ _
  have hp : (insert A P).card ≤ D.card + 1 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_image_le)
  change weight (insert A P) + (insert A P).card ≤ _
  omega

theorem overhead : F.budget ≤ 11 * F.volume := by
  have aux (I : Finset ℕ) :
      weight (I.biUnion F.rowGate) + (I.biUnion F.rowGate).card ≤ 6 * (∑ i ∈ I, ((F.row i).card + 1)) := by
    induction I using Finset.induction_on with
    | empty => simp [weight]
    | @insert i I hi ih =>
      rw [Finset.biUnion_insert,Finset.sum_insert hi]
      have hh : weight (F.rowGate i) + (F.rowGate i).card ≤ 4*(F.inputs i).card + 2 := gateCost _ _
      have e : (F.inputs i).card ≤ (F.row i).card + 1 := Finset.card_insert_le _ _
      apply (Nat.add_le_add (weight_union _ _) (Finset.card_union_le _ _)).trans
      omega
  have lo : weight F.lows + F.lows.card ≤ 6 * (∑ i ∈ F.I, ((F.row i).card + 1)) := aux _
  have up : weight F.high + F.high.card ≤ 4*F.failures.card + 2 := gateCost _ _
  have cnt : F.failures.card ≤ F.I.card := Finset.card_image_le
  have m : F.I.card ≤ ∑ i ∈ F.I, ((F.row i).card + 1) := by
    simpa using Finset.sum_le_sum (s := F.I) (f := fun _ => 1)
      (g := fun i => (F.row i).card + 1) (fun _ _ => Nat.le_add_left _ _)
  have hc : weight F.core + F.core.card ≤ weight F.high + weight F.lows + (F.high.card + F.lows.card) :=
    Nat.add_le_add (weight_union _ _) (Finset.card_union_le _ _)
  unfold budget volume
  omega

theorem one_wire :
    (∀ v, Models v (F.circuit false) ↔ Models v (F.circuit true)) ∧
    (∀ x u d s h, Models (state x u u (!u) d (F.values x u) s) (F.circuit h)) ∧
    (∀ h, Minimal (F.full h) ∧ weight (F.full h) ≤ 6 * F.budget ∧
      (∃ v, Models v ((F.full h).erase F.challenge)) ∧
      (∀ v, Models v ((F.full h).erase F.challenge) →
        v a = true ∧ v b = true ∧ v w = false ∧ v t = false ∧
        (∀ i ∈ F.I, v (q i) = true) ∧ (∀ j ∈ F.X, v (raw j) = false) ∧
        (∀ C ∈ F.core, v (sel (F.code C)) = false))) ∧
    F.budget ≤ 11 * F.volume ∧ Refutes (F.full false) F.budget ∧
    (∀ n, Refutes (F.full true) n → Refutes F.source n) := by
  refine ⟨fun v => (F.functions v false).trans (F.functions v true).symm,F.wires,?_,F.overhead,F.easy,F.hard⟩
  exact fun h => ⟨F.minimal h,F.linear h,F.origin h⟩

/-- Finite exponential-gap specialization; the source lower bound is a premise. -/
theorem gap (r : ℕ) (lower : ∀ n, Refutes F.source n → 2^r ≤ n) :
    (∀ v, Models v (F.circuit false) ↔ Models v (F.circuit true)) ∧
    (∀ h, Minimal (F.full h) ∧ weight (F.full h) ≤ 66 * F.volume) ∧
    Refutes (F.full false) (11 * F.volume) ∧
    (∀ n, Refutes (F.full true) n → 2^r ≤ n) := by
  refine ⟨F.one_wire.1,fun h => ⟨F.minimal h,?_⟩,
    Der.enlarge F.easy (Finset.Subset.refl _) F.overhead,fun n hn => lower n (F.hard n hn)⟩
  have := F.linear h
  have := F.overhead
  omega

/-- Minimize the input at the index level, preserving every lower bound. -/
theorem extract (I X : Finset ℕ) (row : ℕ → Clause)
    (data : ∀ i ∈ I, ∀ l ∈ row i, ∃ j ∈ X, l.1 = raw j)
    (bad : ∀ v, ¬ ∀ i ∈ I, Holds v (row i)) :
    ∃ B : Base, B.I ⊆ I ∧ B.X = X ∧ B.row = row := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    by_cases h : ∃ i ∈ I, ∀ v, ¬ ∀ j ∈ I.erase i, Holds v (row j)
    · obtain ⟨i,hi,hh⟩ := h
      obtain ⟨B,hB,hX,hr⟩ := ih _ (Finset.erase_ssubset hi)
        (fun j hj => data j (Finset.mem_erase.mp hj).2) hh
      exact ⟨B,hB.trans (Finset.erase_subset _ _),hX,hr⟩
    · have critical (i) (hi : i ∈ I) : ∃ v, ∀ j ∈ I, Holds v (row j) ↔ j ≠ i := by
        have ok : ∃ v, ∀ j ∈ I.erase i, Holds v (row j) := by
          by_contra hn
          exact h ⟨i,hi,fun v hv => hn ⟨v,hv⟩⟩
        obtain ⟨v,hv⟩ := ok
        refine ⟨v,fun j hj => ⟨?_,fun ne => hv j (Finset.mem_erase.mpr ⟨ne,hj⟩)⟩⟩
        intro ht eq
        subst j
        apply bad v
        intro k hk
        by_cases he : k = i
        · rw [he]; exact ht
        · exact hv k (Finset.mem_erase.mpr ⟨he,hk⟩)
      exact ⟨⟨I,X,row,data,bad,critical⟩,Finset.Subset.refl _,rfl,rfl⟩

/-- Exponent-preserving transfer from any hard, not necessarily minimal, contradiction. -/
theorem from_any (I X : Finset ℕ) (row : ℕ → Clause) (r L : ℕ)
    (data : ∀ i ∈ I, ∀ l ∈ row i, ∃ j ∈ X, l.1 = raw j)
    (size : (∑ i ∈ I, ((row i).card + 1)) + X.card + 1 ≤ L)
    (bad : ∀ v, ¬ ∀ i ∈ I, Holds v (row i))
    (lower : ∀ n, Refutes (I.image row) n → 2^r ≤ n) :
    ∃ B : Base, (∀ v, Models v (B.circuit false) ↔ Models v (B.circuit true)) ∧
      (∀ h, Minimal (B.full h) ∧ weight (B.full h) ≤ 66 * L ∧
        (∃ v, Models v ((B.full h).erase B.challenge)) ∧
        (∀ v, Models v ((B.full h).erase B.challenge) →
          v a = true ∧ v b = true ∧ v w = false ∧ v t = false ∧
          (∀ i ∈ B.I, v (q i) = true) ∧ (∀ j ∈ X, v (raw j) = false) ∧
          (∀ C ∈ B.core, v (sel (B.code C)) = false))) ∧
      Refutes (B.full false) (11 * L) ∧
      (∀ n, Refutes (B.full true) n → 2^r ≤ n) := by
  obtain ⟨B,hI,rfl,rfl⟩ := extract I X row data bad
  have small : B.volume ≤ L := by
    have le := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => (B.row i).card + 1)
      hI (fun _ _ _ => Nat.zero_le _)
    unfold volume; omega
  have low (n) (h : Refutes B.source n) : 2^r ≤ n :=
    lower n (Der.enlarge h (Finset.image_subset_image hI) le_rfl)
  obtain ⟨same,both,easy',hard'⟩ := B.gap r low
  exact ⟨B,same,fun h => ⟨(both h).1,(both h).2.trans (Nat.mul_le_mul_left _ small),B.origin h⟩,
    Der.enlarge easy' (Finset.Subset.refl _) (Nat.mul_le_mul_left _ small),hard'⟩

#print axioms from_any
#print axioms one_wire
#print axioms gap
end Wire.Base
