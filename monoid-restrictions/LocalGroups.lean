module

public import GroupCube
import Mathlib.Algebra.Group.MinimalAxioms

@[expose] public section
namespace MonoidRestrictions

/-- Subgroups may have a local identity different from `1 : M`.
The embedding preserves products, with no condition on that identity. -/
def SubgroupExponent (M : Type) [Monoid M] (e : ℕ) : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (ι : G → M), Function.Injective ι →
    (∀ a b, ι (a*b) = ι a * ι b) → ∀ a : G, a^e = 1

variable {M : Type} [Monoid M] [Fintype M] {e : ℕ}

private theorem period (x : M) : ∃ d : ℕ, 0 < d ∧
    ∀ k ≥ Fintype.card M, ∀ j : ℕ, x^(k+j*d) = x^k := by
  let N := Fintype.card M
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun a : Fin (N+1) => x^a.val) (by simp [N])
  have pair : ∃ a b : ℕ, a < b ∧ b ≤ N ∧ x^a = x^b := by
    rcases lt_or_gt_of_ne ne with h|h
    · exact ⟨i,j,h,Nat.le_of_lt_succ j.isLt,eq⟩
    · exact ⟨j,i,h,Nat.le_of_lt_succ i.isLt,eq.symm⟩
  obtain ⟨a,b,lt,le,same⟩ := pair
  have step (k : ℕ) (hk : N ≤ k) : x^(k+(b-a)) = x^k := by
    rw [show k+(b-a) = b+(k-a) by omega,pow_add,← same,← pow_add,Nat.add_sub_of_le (by omega)]
  refine ⟨b-a,by omega,?_⟩
  intro k hk j
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.succ_mul,← add_assoc,step _ (hk.trans (Nat.le_add_right _ _)),ih]

/-- Every eventual power lies in a genuine subgroup of the monoid. -/
theorem SubgroupExponent.power (law : SubgroupExponent M e) (x : M) :
    x^(Fintype.card M+e) = x^Fintype.card M := by
  classical
  let N := Fintype.card M
  obtain ⟨d,hd,step⟩ := period x
  let E := N*d
  have big : N ≤ E := Nat.le_mul_of_pos_right _ hd
  let G := {y : M // ∃ k : ℕ, N ≤ k ∧ x^k = y}
  let one : G := ⟨x^E,E,big,rfl⟩
  let _ : One G := ⟨one⟩
  let _ : Mul G := ⟨fun a b => ⟨a.val*b.val,by
    obtain ⟨k,hk,ek⟩ := a.property
    obtain ⟨l,_,el⟩ := b.property
    exact ⟨k+l,hk.trans (Nat.le_add_right _ _),by rw [pow_add,ek,el]⟩⟩⟩
  have left (a : G) : 1 * a = a := by
    apply Subtype.ext
    change x^E * a.val = a.val
    obtain ⟨k,hk,ek⟩ := a.property
    rw [← ek,← pow_add,add_comm]; exact step k hk N
  have inverse (a : G) : ∃ b : G, b*a = 1 := by
    obtain ⟨k,hk,ek⟩ := a.property
    let l := E+k*(d-1)
    refine ⟨⟨x^l,l,big.trans (Nat.le_add_right _ _),rfl⟩,Subtype.ext ?_⟩
    change x^l * a.val = x^E
    rw [← ek,← pow_add,show l+k = E+k*d by
      unfold l; rw [add_assoc,← Nat.mul_succ,show (d-1).succ = d by omega]]
    exact step E big k
  let _ : Inv G := ⟨fun a => (inverse a).choose⟩
  let _ : Group G := Group.ofLeftAxioms (fun a b c => Subtype.ext (mul_assoc a.val b.val c.val))
    left (fun a => (inverse a).choose_spec)
  let g : G := ⟨x^(E+1),E+1,by omega,rfl⟩
  have val (j : ℕ) : (g^j).val = x^(E+j) := by
    induction j with
    | zero => rw [pow_zero,Nat.add_zero]; rfl
    | succ j ih =>
      rw [pow_succ]
      change (g^j).val * x^(E+1) = _
      rw [ih,← pow_add,show E+j+(E+1) = E+(j+1)+N*d by unfold E; omega]
      exact step _ (by omega) N
  have hit := law G Subtype.val Subtype.val_injective (fun _ _ => rfl) g
  have same : x^(E+e) = x^E := (val e).symm.trans (congrArg Subtype.val hit)
  change x^(N+e) = x^N
  rw [← step (N+e) (Nat.le_add_right _ _) N,show N+e+N*d = N+(E+e) by unfold E; omega,
    pow_add,same,← pow_add]
  exact step N le_rfl N

/-- A finite simple target needs no auxiliary generation hypothesis. -/
theorem simple_bound {G I : Type} [Group G] [Finite G] [IsSimpleGroup G]
    [DecidableEq I] [DecidableEq M] {p t : ℕ} (law : SubgroupExponent M e) (he : 0 < e)
    (hp : Nat.Prime p) (div : p ∣ Nat.card G) (cop : Nat.Coprime e p)
    (ws : List (Physical.Word I G M)) (nonempty : 0 < ws.length)
    (f : G → Bool) (live : ∃ g h, f g ≠ f h) (ht : 0 < t)
    (S : Finset I) (y : I → G) (l : List I) (nd : l.Nodup) (covered : ∀ i ∈ S, i ∈ l)
    (light : ∀ i ∈ S, (ws.flatMap Physical.sites).count i ≤ t)
    (dec : ∀ x x' : I → G, (∀ i ∉ S, x i = y i) → (∀ i ∉ S, x' i = y i) →
      ws.map (Physical.value x) = ws.map (Physical.value x') → f (l.map x).prod = f (l.map x').prod) :
    S.card < ws.length * (144*(e*e+e+p)*Fintype.card M*t^2*Fintype.card M^t)^(64*Fintype.card M*t) := by
  refine Physical.product_bound ws nonempty law.power he hp.pos cop f (primeTest hp div f live)
    ht rfl ?_ le_rfl S y nd covered light dec
  have h : 32 ≤ 144*(e*e+e+p)*Fintype.card M :=
    (show 32 ≤ 144*(e*e+e+p) by omega).trans (Nat.le_mul_of_pos_right _ Fintype.card_pos)
  exact (Nat.mul_le_mul h (show t ≤ t^2 by rw [pow_two]; exact Nat.le_mul_of_pos_right _ ht)).trans
    (Nat.le_mul_of_pos_right _ (pow_pos Fintype.card_pos _))

#print axioms SubgroupExponent.power
#print axioms simple_bound
end MonoidRestrictions
