module

public import NestedPatterns
public import TraceLift
public import UniformFactors

@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint.GridTest
open Classical Finset Rectangular Proxy

/-- The restored five-input count, with both half-powers paid using
integer square roots. This specializes the joint-slice construction. -/
def sixConstant : ℕ :=
  let M := 5^5
  Nat.factorial 5 * 2 * (4*M + 1)^2 * (32*M^3 + 1)^2

private theorem five_widths (q M : ℕ) :
    (∏ i ∈ range 5, (width q M i + q)) ≤
      2 * (4*M + 1)^2 * (32*M^3 + 1)^2 * q^8 * Nat.sqrt q := by
  rcases q.eq_zero_or_pos with rfl | hq
  · rw [prod_eq_zero (i:=0) (by decide) (by simp [width])]
    exact Nat.zero_le _
  let b := Nat.sqrt q
  have hb : 0 < b := Nat.sqrt_pos.mpr hq
  have sq : b*b ≤ q := Nat.sqrt_le q
  have h0 : width q M 0 + q ≤ 2*q := by
    change b + q ≤ _
    have := (Nat.le_mul_of_pos_right b hb).trans sq
    omega
  have h1 : width q M 1 + q = (4*M + 1)*q := by
    simp only [width,height,limit]; ring
  have h2 : width q M 2 + q ≤ (4*M + 1)*q*b := by
    change 4*q*M*b + q ≤ _
    rw [show (4*M + 1)*q*b = 4*q*M*b + q*b by ring]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hb) _
  have h3 : width q M 3 + q ≤ (32*M^3 + 1)*q^2 := by
    rw [show (32*M^3 + 1)*q^2 = 32*M^3*q^2 + q*q by ring]
    exact Nat.add_le_add (by simp only [width,height,limit]; exact le_of_eq (by ring))
      (Nat.le_mul_of_pos_right _ hq)
  have h4 : width q M 4 + q ≤ (32*M^3 + 1)*q^3 := by
    calc
      _ = 32*M^3*q^2*(b*b) + q := by simp only [width,height,limit,b]; ring
      _ ≤ 32*M^3*q^2*q + q^3 := Nat.add_le_add (Nat.mul_le_mul_left _ sq)
        (Nat.le_self_pow (by decide) q)
      _ = _ := by ring
  rw [prod_range_succ,prod_range_succ,prod_range_succ,prod_range_succ,prod_range_succ,
    prod_range_zero,one_mul,h1]
  refine (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul_right _ h0) h2) h3) h4).trans ?_
  exact le_of_eq (by unfold b; ring)

theorem restored_five_le (q : ℕ) : restoredCost q 5 ≤ sixConstant * q^8 * Nat.sqrt q := by
  have bound (M : ℕ) :
      Nat.factorial 5 * (∏ i ∈ range 5, (width q M i + q)) ≤
        Nat.factorial 5 * 2 * (4*M + 1)^2 * (32*M^3 + 1)^2 * q^8 * Nat.sqrt q := by
    refine (Nat.mul_le_mul_left _ (five_widths q M)).trans ?_
    exact le_of_eq (by simp only [mul_assoc])
  exact bound (5^5)

/-- This is the cost used by the extension and simultaneous row transfer
results, including the empty threshold in the nested statement. -/
theorem cost_five (q : ℕ) : cost q 5 ≤ sixConstant * q^8 * Nat.sqrt q := by
  rw [cost,ite_eq_left (by decide : 2 ≤ 5)]
  exact (min_le_right _ _).trans (restored_five_le q)

variable {I V F J : Type} [Field F] {A : Finset I} {q t : ℕ}

/-- Unlike the four-axis unpadded estimate, this result permits singleton
generators and arbitrary active axes, with the same map for all questions. -/
theorem common_five [Fintype V] [Finite J] {r : J → ℕ} (B : Subfield F) [Infinite B]
    (five : A.card = 5) (hq : 0 < q) (G : ∀ j, System A V F (r j))
    (size : ∀ j, r j < q) (T : J → Table I V F) (dep : ∀ j, On A (T j)) :
    ∃ (D : Type) (_ : Fintype D) (P : Table I V F →ₗ[F] (D → F)),
      Fintype.card D ≤ sixConstant * q^8 * Nat.sqrt q ∧
      (∀ j, P (T j) ∈ (G j).space.map P ↔ T j ∈ (G j).space) ∧
      ∀ v : Table I V F, (∀ z, v z ∈ B) → ∀ i, P v i ∈ B := by
  obtain ⟨D,inst,P,card,_,detect,base⟩ := restored_family B (by omega) hq G size T dep
  rw [five] at card
  exact ⟨D,inst,P,card.trans_le (restored_five_le q),detect,base⟩

theorem five_probe [Fintype V] (five : A.card = 5) (t : ℕ) (B : Subfield F) [Infinite B] :
    Probes A V B t (sixConstant * (t+1)^8 * Nat.sqrt (t+1)) := by
  intro J _ G T dep bad
  obtain ⟨D,inst,P,card,detect,base⟩ := common_five B five (Nat.succ_pos t) G
    (fun _ => Nat.lt_succ_self t) T dep
  exact ⟨D,inst,P,card,fun j h => bad j ((detect j).mp h),base⟩

variable [Fintype I] [Fintype J] {X : I → Type} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]

private theorem side (six : Fintype.card I = 6) (s q : ℕ) :
    s * cost q (Fintype.card I - 1) ≤ s * (sixConstant * q^8 * Nat.sqrt q) := by
  rw [six]
  exact Nat.mul_le_mul_left _ (cost_five q)

/-- Theorem 16, nested boxes for all thresholds over every extension. -/
theorem nested_six [Nonempty I] [Nonempty J] (T : J → (∀ i, X i) → F) (six : Fintype.card I = 6) :
    ∃ S : ℕ → ∀ i, Finset (X i), Monotone S ∧ ∀ q,
      (∀ i, (S q i).card ≤ Fintype.card J * (sixConstant * q^8 * Nat.sqrt q)) ∧
      Rectangular.Stable T q (S q) ∧ ∀ (E : Type) [Field E] (g : F →+* E) (c : J → E)
        (R : Set (Pattern I)) (hr : R.Nonempty),
        let U := fun x => ∑ j, c j * g (T j x)
        min q (rank hr (Rect.keep (S q) U)) = min q (rank hr U) := by
  obtain ⟨S,mono,good⟩ := nested T (by omega)
  exact ⟨S,mono,fun q => ⟨fun i => ((good q).1 i).trans (side six _ _),(good q).2⟩⟩

/-- Theorem 16, common essential-factor space. -/
theorem uniform_six (T : J → (∀ i, X i) → F) (six : Fintype.card I = 6)
    (s : I) (hq : 0 < q) :
    ∃ W : Submodule F (X s → F), Module.finrank F W ≤
      Fintype.card J * (sixConstant * q^8 * Nat.sqrt q) ∧
      ∀ (E : Type) [Field E] (g : F →+* E) (f : X s → E),
        Essential (fun j x => g (T j x)) s q f → f ∈ extendSpace g W := by
  obtain ⟨W,small,all⟩ := uniform_factors T s q hq
  exact ⟨W,small.trans (side six _ _),all⟩

/-- Theorem 16, sections chosen before the field, mixture and prescription. -/
theorem rigid_six (T : J → (∀ i, X i) → F) (six : Fintype.card I = 6) (hq : 0 < q) :
    ∃ (S : ∀ i, Finset (X i)) (U : J → (∀ i, X i) → F),
      (∀ i, (S i).card ≤ Fintype.card J * (sixConstant * q^8 * Nat.sqrt q)) ∧
      (∀ j x, (∀ i, x i ∈ S i) → U j x = T j x) ∧
      (∀ i, ∃ D : Decoder F (S i), ∀ j x, D.lift (fun v => U j (Function.update x i v)) (x i) = U j x) ∧
      ∀ (E : Type) [Field E] (g : F →+* E) (c : J → E) (l : ℕ), l < q →
      ∀ (p : Fin l → Pattern I) (f : Fin l → ∀ i, X i → E),
      ∀ trace, Rectangular.Rigid (fun x => ∑ j, c j * g (T j x)) p f S trace ↔
        Rectangular.Rigid (fun x => ∑ j, c j * g (U j x)) p f S trace := by
  obtain ⟨S,U,size,rest⟩ := rigid_sections T q hq
  exact ⟨S,U,fun i => (size i).trans (side six _ _),rest⟩

/-- Theorem 16, extension preserving each retained factor trace. -/
theorem lift_six (T : J → (∀ i, X i) → F) (six : Fintype.card I = 6) (hq : 0 < q) :
    ∃ (S : ∀ i, Finset (X i)) (D : ∀ i, Decoder F (S i)),
      (∀ i, (S i).card ≤ Fintype.card J * (sixConstant * q^8 * Nat.sqrt q)) ∧
      ∀ (E : Type) [Field E] (g : F →+* E) (c : J → E) (l : ℕ), l < q →
      ∀ (p : Fin l → Pattern I) (a : Fin l → Finset I → (∀ i, X i) → E), LocalFactors p a →
      (∀ x, (∀ i, x i ∈ S i) → (∑ j, c j * g (T j x)) = ∑ j, ∏ B ∈ (p j).parts, a j B x) →
      ∃ u : Fin l → Finset I → (∀ i, X i) → E, LocalFactors p u ∧
        (∀ x, (∑ j, c j * g (T j x)) = ∑ j, ∏ B ∈ (p j).parts, u j B x) ∧
        (∀ j B, B ∈ (p j).parts → ∀ x, (∀ i ∈ B, x i ∈ S i) → u j B x = a j B x) ∧
        ∀ j i, {i} ∈ (p j).parts → ∀ x, u j {i} x =
          ∑ z ∈ S i, g ((D i).lift (Pi.single z 1) (x i)) * a j {i} (Function.update x i z) := by
  obtain ⟨S,D,size,rest⟩ := trace_lift T q hq
  exact ⟨S,D,fun i => (size i).trans (side six _ _),rest⟩

#check restored_five_le
#print axioms restored_five_le
#check cost_five
#print axioms cost_five
#check common_five
#print axioms common_five
#check five_probe
#print axioms five_probe
#check nested_six
#print axioms nested_six
#check uniform_six
#print axioms uniform_six
#check rigid_six
#print axioms rigid_six
#check lift_six
#print axioms lift_six
end SliceCore.Block.Joint.GridTest
