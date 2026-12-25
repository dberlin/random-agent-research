module

public import SlackRead
public import SlackPair

@[expose] public section
noncomputable section
namespace SliceCore.Block.Rectangular.Slack
open Classical Finset Joint JointKernel

variable {m n N q : ℕ} {X Y U V K : Type} [Field K]
  {Z : Fin m → Type} (a : (Bool ⊕ Fin m) ≃ Fin n)

private theorem low_comp [Fintype X] (P : Scan N K X) (Q : Scan N K Y)
    (S : ∀ i, Scan N K (Z i)) (A : (X → K) →ₗ[K] (U → K)) (D : (Y → K) →ₗ[K] (V → K))
    (T : Table (Fin n) (Fin N) K) (z : ∀ i, Z i) :
    (fun x y => readout a (A.comp P) (D.comp Q) S T x y z) =
      compressPair A D (fun x y => readout a P Q S T x y z) := by
  let ev (I J : Type) : (I → J → (∀ i, Z i) → K) →ₗ[K] (I → J → K) :=
    { toFun := fun T i j => T i j z
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  suffices h : (ev U V).comp (readout a (A.comp P) (D.comp Q) S) =
      (compressPair A D).comp ((ev X Y).comp (readout a P Q S)) from DFunLike.congr_fun h T
  apply pure_ext
  intro u
  funext x y
  let c := ∏ i, S i (u (a (.inr i))) (z i)
  let p := P (u (a (.inl false)))
  let r := Q (u (a (.inl true)))
  change readout _ _ _ _ _ x y z = D (fun v => A (fun w => readout a P Q S (pureTable u) w v z) x) y
  simp only [readout_pure, LinearMap.comp_apply]
  have eq : (fun v => A (fun w => p w * r v * c) x) = (A p x * c) • r := by
    funext v
    rw [show (fun w => p w * r v * c) = (r v * c) • p by funext; simp only [Pi.smul_apply,smul_eq_mul]; ring,
        map_smul,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
    ring
  change A p x * D r y * c = D (fun v => A (fun w => p w * r v * c) x) y
  rw [eq,map_smul,Pi.smul_apply,smul_eq_mul]; ring

variable (R : Scan N K (Fin q))

def restore (P : Scan N K X) (L : (Fin q → K) →ₗ[K] (Fin N → K)) :
    (X ⊕ Fin q → K) →ₗ[K] (X → K) :=
  firstBlock - P.comp (L.comp (LinearMap.funLeft K K Sum.inr))

theorem restore_stack (P : Scan N K X) (L : (Fin q → K) →ₗ[K] (Fin N → K)) :
    (restore P L).comp (stack P R) = P.comp (LinearMap.id - L.comp R) := by
  apply LinearMap.ext
  intro u
  change P u - P (L (R u)) = P (u - L (R u))
  rw [map_sub]

abbrev Mixed (Z : Fin m → Type) (q : ℕ) := ∀ i, Z i ⊕ Fin q

def plain (z : ∀ i, Z i) : Mixed Z q := fun i => .inl (z i)

/-- Only products containing a singleton reading can change on high axes. -/
theorem high_restore [∀ i, Fintype (Z i)] (P : Scan N K X) (Q : Scan N K Y)
    (S : ∀ i, Scan N K (Z i)) (L : Fin m → (Fin q → K) →ₗ[K] (Fin N → K))
    (T : Table (Fin n) (Fin N) K)
    (edge : ∀ x y (b : Mixed Z q), (∃ i j, b i = .inr j) →
      readout a P Q (fun i => stack (S i) R) T x y b = 0) :
    readout a P Q (fun i => (S i).comp (LinearMap.id - (L i).comp R)) T = readout a P Q S T := by
  let D (i) := restore (S i) (L i)
  funext x y z
  let c (i) (b : Z i ⊕ Fin q) := D i (Pi.single b 1) (z i)
  let d (b : Mixed Z q) := ∏ i, c i (b i)
  let E (W : Fin m → Type) (b : ∀ i, W i) : (X → Y → (∀ i, W i) → K) →ₗ[K] K :=
    { toFun := fun T => T x y b
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let F := readout a P Q (fun i => stack (S i) R)
  have exp : (E Z z).comp (readout a P Q (fun i => (S i).comp (LinearMap.id - (L i).comp R))) =
      ∑ b : Mixed Z q, d b • ((E _ b).comp F) := by
    apply pure_ext
    intro u
    have local_eq (i : Fin m) :
        ((S i).comp (LinearMap.id - (L i).comp R)) (u (a (.inr i))) (z i) =
          ∑ b, c i b * stack (S i) R (u (a (.inr i))) b := by
      rw [← restore_stack]
      let v := stack (S i) R (u (a (.inr i)))
      have dec : v = ∑ j, v j • (Pi.single j 1 : Z i ⊕ Fin q → K) := by
        funext j; simp [Finset.sum_apply,Pi.single_apply]
      change D i v (z i) = ∑ b, c i b * v b
      conv_lhs => rw [dec, map_sum, Finset.sum_apply]
      exact sum_congr rfl fun b _ => by rw [map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]
    simp only [E, F, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul, readout_pure, local_eq, Fintype.prod_sum, mul_sum]
    exact sum_congr rfl fun b _ => by rw [prod_mul_distrib]; unfold d; ring
  have eq := DFunLike.congr_fun exp T
  rw [LinearMap.sum_apply,sum_eq_single (plain z)] at eq
  · have unit : d (plain z) = 1 := by
      apply prod_eq_one
      intro i _
      have zero : (fun j : Fin q => (Pi.single (Sum.inl (z i)) (1 : K) : Z i ⊕ Fin q → K) (.inr j)) = 0 := by
        funext j; simp
      change (Pi.single (Sum.inl (z i)) (1 : K) : Z i ⊕ Fin q → K) (.inl (z i)) -
        S i (L i (fun j => (Pi.single (Sum.inl (z i)) (1 : K) : Z i ⊕ Fin q → K) (.inr j))) (z i) = 1
      rw [zero,map_zero,map_zero]; simp
    rw [unit,one_smul] at eq
    have keep : (E _ (plain z)).comp F = (E Z z).comp (readout a P Q S) := by
      apply pure_ext
      intro u
      change readout a _ _ _ (pureTable u) _ _ _ = readout a P Q S (pureTable u) x y z
      rw [readout_pure,readout_pure]; rfl
    exact eq.trans (DFunLike.congr_fun keep T)
  · intro b _ ne
    rw [LinearMap.smul_apply,smul_eq_zero]
    by_cases h : ∃ i j, b i = .inr j
    · exact Or.inr (edge x y b h)
    left
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
    have hz : c i (b i) = 0 := by
      cases hb : b i with
      | inr j => exact (h ⟨i,j,hb⟩).elim
      | inl v =>
        have hv : z i ≠ v := fun e => hi (hb.trans (congrArg Sum.inl e.symm))
        have zero : (fun j : Fin q => (Pi.single (Sum.inl v) (1 : K) : Z i ⊕ Fin q → K) (.inr j)) = 0 := by
          funext j; simp
        change (Pi.single (Sum.inl v) (1 : K) : Z i ⊕ Fin q → K) (.inl (z i)) -
          S i (L i (fun j => (Pi.single (Sum.inl v) (1 : K) : Z i ⊕ Fin q → K) (.inr j))) (z i) = 0
        rw [zero,map_zero,map_zero]; simp [hv]
    exact prod_eq_zero (mem_univ i) hz
  · simp

/-- Vanishing on the high boundary permits low decoding without any
system-specific high coefficients in the retained readings. -/
theorem decode_scan [Fintype X] [∀ i, Fintype (Z i)]
    (P : Scan N K X) (Q : Scan N K Y) (S : ∀ i, Scan N K (Z i))
    (L : Fin n → (Fin q → K) →ₗ[K] (Fin N → K))
    (W : Module.End K (Table (Fin n) (Fin N) K))
    (pure : ∀ u, W (pureTable u) = pureTable (fun i => u i - L i (R (u i))))
    (T : Table (Fin n) (Fin N) K)
    (edge : ∀ x y (b : Mixed Z q), (∃ i j, b i = .inr j) →
      readout a (stack P R) (stack Q R) (fun i => stack (S i) R) T x y b = 0)
    (z : ∀ i, Z i) :
    (fun x y => readout a P Q S (W T) x y z) =
      compressPair (restore P (L (a (.inl false)))) (restore Q (L (a (.inl true))))
        (fun x y => readout a (stack P R) (stack Q R) S T x y z) := by
  have eq := readout_comp a P Q S W (fun i => LinearMap.id - (L i).comp R) pure
  have hi := high_restore a R (stack P R) (stack Q R) S (fun i => L (a (.inr i))) T edge
  rw [← hi, ← low_comp,restore_stack,restore_stack]
  exact congrArg (fun M : X → Y → (∀ i, Z i) → K => fun x y => M x y z) (DFunLike.congr_fun eq T)

theorem restore_zero (P : Scan N K X) :
    restore P (0 : (Fin q → K) →ₗ[K] (Fin N → K)) = firstBlock := by
  apply LinearMap.ext
  intro v
  simp [restore]

theorem plain_read (P : Scan N K X) (Q : Scan N K Y) (S : ∀ i, Scan N K (Z i))
    (T : Table (Fin n) (Fin N) K) (x : X) (y : Y) (z : ∀ i, Z i) :
    readout a P Q (fun i => stack (S i) R) T x y (plain z) = readout a P Q S T x y z := by
  simp only [readout,LinearMap.sum_apply,Finset.sum_apply,LinearMap.smulRight_apply,
    Pi.smul_apply]
  rfl

theorem stacked_read (P : Scan N K X) (Q : Scan N K Y) (S : ∀ i, Scan N K (Z i))
    (A B : Scan N K (Fin q)) (T : Table (Fin n) (Fin N) K) (x : X) (y : Y) (z : ∀ i, Z i) :
    readout a (stack A P) (stack B Q) S T (.inr x) (.inr y) z = readout a P Q S T x y z := by
  simp only [readout,LinearMap.sum_apply,Finset.sum_apply,LinearMap.smulRight_apply,
    Pi.smul_apply]
  rfl

theorem scan_restrict (P : Scan N K X) (Q : Scan N K Y) (S : Fin m → Module.End K (Fin N → K))
    (k : ∀ i, Z i → Fin N) (T : Table (Fin n) (Fin N) K) (x : X) (y : Y) (z : ∀ i, Z i) :
    readout a P Q S T x y (fun i => k i (z i)) =
      readout a P Q (fun i => (LinearMap.funLeft K K (k i)).comp (S i)) T x y z := by
  simp only [readout,LinearMap.sum_apply,Finset.sum_apply,LinearMap.smulRight_apply,
    Pi.smul_apply]
  rfl

#check decode_scan
#print axioms decode_scan
end SliceCore.Block.Rectangular.Slack
