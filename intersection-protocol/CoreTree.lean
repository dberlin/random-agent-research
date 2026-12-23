import Core

/-! The public-core protocol. Only Alice's size is needed. -/
namespace IntersectionProtocol.Core
open Finset
variable {α : Type*} [DecidableEq α]

def domain (k : ℕ) (Q : Finset (Finset α)) (x y : Finset α) := x.card = k ∧ x ∩ y ∈ Q

def fresh (A : Finset α) (l : List (Finset α)) (S : Finset α) :=
  ∀ R ∈ l, Disjoint (S \ A) (R \ A)

/-- Alice requests colours in reverse list order. A failed request leaves only
one Bob message: hit a previous petal, or certify the other colour. -/
theorem requests (P Q : Finset (Finset α)) (col : Finset α → Bool) (k g L c : ℕ)
    (A T : Finset α) (hta : T ⊆ A) (sub : Q ⊆ P) (size : P.card ≤ 2^L)
    (small : ∀ S ∈ Q, 2*order P col k g*(S \ T).card ≤ g+T.card)
    (next : ∀ e ∉ A, Can c (domain k (Q.filter (e ∈ ·))) (fun x y => col (x ∩ y))) :
    Can (c + (L+1) + 2*order P col k g*(L+1)) (domain k (keep Q A)) (fun x y => col (x ∩ y)) := by
  let U := keep Q A
  let q := order P col k g
  let colours := List.replicate q false ++ List.replicate q true
  have us : U ⊆ Q := filter_subset _ _
  have hu : U.card ≤ 2^L := (card_le_card (us.trans sub)).trans size
  let D := fun (l : List (Finset α)) (x y : Finset α) => domain k U x y ∧ ∀ S ∈ l, S ⊆ x
  let F := fun x y : Finset α => col (x ∩ y)
  have run (cs : List Bool) (l : List (Finset α)) (hc : cs.reverse ++ l.map col = colours)
      (mem : ∀ S ∈ l, S ∈ U) (pw : l.Pairwise (fun S R => Disjoint (S \ A) (R \ A))) :
      Can (c + (L+1) + cs.length*(L+1)) (D l) F := by
    induction cs generalizing l with
    | nil =>
      simp only [List.reverse_nil, List.nil_append] at hc
      exact Can.constant false fun x _ h => (no_full P Q col k g A T x l h.1.1 hta sub small
        (fun S hs => ⟨mem S hs, h.2 S hs⟩) pw hc).elim
    | cons i cs ih =>
      let valid := fun S => col S = i ∧ fresh A l S
      let pick := fun x : Finset α => ∃ S ∈ U, valid S ∧ S ⊆ x
      let hit := fun y : Finset α => ∃ S ∈ U, ¬fresh A l S ∧ S ⊆ y
      rw [List.length_cons, Nat.succ_mul, ← add_assoc, ← add_assoc]
      refine Can.ask false pick ?_ ?_
      · refine Can.send false L U (fun S x => valid S ∧ S ⊆ x) hu (fun _ _ h => h.2) ?_
        intro S hs
        by_cases hv : valid S
        · have hc' : cs.reverse ++ (S :: l).map col = colours := by
            simpa [List.reverse_cons, List.append_assoc, hv.1] using hc
          refine (ih (S :: l) hc' ?_ (List.pairwise_cons.mpr ⟨hv.2, pw⟩)).mono le_rfl ?_
          · intro R hr
            rcases List.mem_cons.mp hr with rfl | h
            · exact hs
            · exact mem R h
          · intro x y h
            refine ⟨h.1.1.1, ?_⟩
            intro R hr
            rcases List.mem_cons.mp hr with rfl | hr
            · exact h.2.2
            · exact h.1.1.2 R hr
        · exact Can.constant false fun _ _ h => absurd h.2.1 hv
      · suffices h : Can (c+L+1) (fun x y => D l x y ∧ ¬pick x) F from
          h.mono (by omega) fun _ _ => id
        refine Can.ask true hit ?_ ?_
        · refine Can.send true L U (fun S y => ¬fresh A l S ∧ S ⊆ y) hu (fun _ _ h => h.2) ?_
          intro S _
          by_cases hf : fresh A l S
          · exact Can.constant false fun _ _ h => absurd hf h.2.1
          unfold fresh at hf
          push Not at hf
          obtain ⟨R, hr, hd⟩ := hf
          obtain ⟨e, he, hR⟩ := not_disjoint_iff.mp hd
          refine (next e (mem_sdiff.mp he).2).mono le_rfl ?_
          intro x y h
          have d : D l x y := h.1.1.1
          exact ⟨d.1.1, mem_filter.mpr ⟨us d.1.2, mem_inter.mpr
            ⟨d.2 R hr (mem_sdiff.mp hR).1, h.2.2 (mem_sdiff.mp he).1⟩⟩⟩
        · refine Can.constant (!i) ?_
          intro x y h
          have hz := h.1.1.1.2
          have hf : fresh A l (x ∩ y) := by
            by_contra hn
            exact h.2 ⟨x ∩ y, hz, hn, inter_subset_right⟩
          have hne : F x y ≠ i := fun he => h.1.2 ⟨x ∩ y, hz, ⟨he, hf⟩, inter_subset_left⟩
          cases i <;> cases he : F x y <;> simp [he] at hne ⊢
  have h := run colours.reverse [] (by simp) (by simp) (by simp)
  have len : colours.reverse.length = 2*q := by simp [colours, two_mul]
  rw [len] at h
  exact h.mono le_rfl fun x y h => ⟨h, by simp⟩

/-- Explicit bits per phase, followed by at most `2*(L+1)` phases. -/
def bits (q L : ℕ) := (L+1) + 2*q*(L+1) + 2

theorem protocol (P : Finset (Finset α)) (col : Finset α → Bool) (k g : ℕ) (T : Finset α) :
    let L := Nat.clog 2 P.card
    let q := order P col k g
    ∃ t : Tree (Finset α) (Finset α) Bool, t.depth ≤ 2*(L+1) * bits q L ∧
      ∀ x y, x.card = k → x ∩ y ∈ P → T ⊆ x ∩ y → 2*q*((x ∩ y) \ T).card ≤ g+T.card →
        t.eval x y = col (x ∩ y) := by
  intro L q
  have size : P.card ≤ 2^L := Nat.le_pow_clog one_lt_two _
  let F := fun x y : Finset α => col (x ∩ y)
  let good := fun S : Finset α => T ⊆ S ∧ 2*q*(S \ T).card ≤ g+T.card
  have run (n : ℕ) (Q : Finset (Finset α)) (sub : Q ⊆ P) (sm : ∀ S ∈ Q, good S)
      (bd : Q.card * 2^n < 3^n) : Can (n * bits q L) (domain k Q) F := by
    induction n generalizing Q with
    | zero =>
      simp only [pow_zero, mul_one] at bd
      exact Can.constant false fun _ _ h => absurd (card_pos.mpr ⟨_, h.2⟩) (by omega)
    | succ n ih =>
      by_cases hn : Q.Nonempty
      case neg => exact Can.constant false fun _ _ h => absurd ⟨_, h.2⟩ hn
      let c := n * bits q L
      have next (U : Finset (Finset α)) (hu : U ⊆ Q) (shrink : 3*U.card ≤ 2*Q.card) :
          Can c (domain k U) F := by
        refine ih U (hu.trans sub) (fun S h => sm S (hu h)) ?_
        have h := Nat.mul_le_mul_right (2^n) shrink
        rw [pow_succ, pow_succ, ← mul_assoc] at bd
        have he : 2 * Q.card * 2^n = Q.card * 2^n * 2 := by ring
        rw [he, mul_assoc] at h
        omega
      obtain ⟨A, hta, hd, freq⟩ := select Q T hn (fun S hs => (sm S hs).1)
      let R := Q.filter (fun S => ¬A ⊆ S)
      have split : (keep Q A).card + R.card = Q.card := card_filter_add_card_filter_not _
      have bad := next R (filter_subset _ _) (by omega)
      have yes : Can (c + (L+1) + 2*q*(L+1)) (domain k (keep Q A)) F := by
        by_cases hbig : 2*Q.card < 3*(keep Q A).card
        · exact requests P Q col k g L c A T hta sub size (fun S h => (sm S h).2)
            (fun e he => next _ (filter_subset _ _) (freq hbig e he))
        · exact (next (keep Q A) (filter_subset _ _) (by omega)).mono (by omega) fun _ _ => id
      rw [Nat.succ_mul, bits, ← add_assoc, ← add_assoc, ← add_assoc]
      refine Can.ask false (A ⊆ ·) (Can.ask true (A ⊆ ·) ?_ ?_) ?_
      · exact yes.mono le_rfl fun _ _ h => ⟨h.1.1.1, mem_filter.mpr ⟨h.1.1.2, subset_inter h.1.2 h.2⟩⟩
      · exact bad.mono (by unfold c bits; omega) fun _ _ h => ⟨h.1.1.1, mem_filter.mpr
          ⟨h.1.1.2, fun h' => h.2 (h'.trans inter_subset_right)⟩⟩
      · exact bad.mono (by unfold c bits; omega) fun _ _ h => ⟨h.1.1, mem_filter.mpr
          ⟨h.1.2, fun h' => h.2 (h'.trans inter_subset_left)⟩⟩
  have bound : (P.filter good).card * 2^(2*(L+1)) < 3^(2*(L+1)) := by
    calc _ ≤ 2^(L+1) * 2^(2*(L+1)) := Nat.mul_le_mul_right _
              ((card_filter_le _ _).trans (size.trans (Nat.pow_le_pow_right (by decide) (by omega))))
      _ = (2 * 2^2)^(L+1) := by rw [mul_pow, pow_mul]
      _ < (3^2)^(L+1) := Nat.pow_lt_pow_left (by norm_num) (by omega)
      _ = _ := (pow_mul ..).symm
  obtain ⟨t, hd, he⟩ := run _ (P.filter good) (filter_subset _ _) (fun _ h => (mem_filter.mp h).2) bound
  exact ⟨t, hd, fun x y hx hz ht hs => he x y ⟨hx, mem_filter.mpr ⟨hz, ht, hs⟩⟩⟩
end IntersectionProtocol.Core
