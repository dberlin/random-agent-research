module
public import SlotSeed
public import SlotTransfer
public import SlotGhost
public import SlotFiber

@[expose] public section
namespace PartialComposition.Secret.Linear.Slot
open Finset Unbounded
open scoped Classical
noncomputable section
variable {N : ℕ}

private theorem read_fiber {a b : Label N} {x : Cube (Group N)} {z : Bool}
    (h : fiber N a b x = some z) : (reader N x).val = if z then a.val else b.val := by
  unfold fiber at h
  split at h
  · rename_i e; cases h; exact congrArg Fin.val e
  split at h
  · rename_i e; cases h; exact congrArg Fin.val e
  contradiction

theorem seed_room (N t : ℕ) : Fintype.card (Group N × Bool) ≤ weight (bits N) [t] := by
  rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,groups,mul_comm,← pow_succ',
    weight_dyadic,weightBits]
  apply Nat.pow_le_pow_right (by decide)
  simp only [List.length_cons,List.length_nil,List.sum_cons,List.sum_nil,zero_add,one_mul]
  omega

private theorem price_step {k p q : ℕ} (hard : k ≤ 2 * p)
    (mult : p * (4*k/11+1) ≤ q) : 2 * k ^ 2 ≤ 11 * q := by
  have price : 4 * k ≤ 11 * (4 * k / 11 + 1) := by omega
  nlinarith only [Nat.mul_le_mul_right k hard,Nat.mul_le_mul_left p price,mult]

private theorem ghost_room (large : 16 ≤ depth N) {t : ℕ} (fit : Fits N [t]) :
    inputs N [t] + 1 < 2^labels N := by
  have n : 2 ≤ N := (by decide : 2 ≤ 2^51).trans (base_size large)
  have h := input_bound large fit (by simp)
  have step : 2 * N^6 ≤ N^8 := by
    rw [show 8 = 2+6 by rfl,pow_add]
    exact Nat.mul_le_mul_right _ (n.trans (Nat.le_self_pow (by decide) N))
  have big : 2 ≤ N^6 := n.trans (Nat.le_self_pow (by decide) N)
  have := label_bound N
  omega

private theorem ghost_cost {I : Type} [Fintype I] (large : 16 ≤ depth N)
    (a : I → Label N) (b : Label N) (distinct : ∀ i, a i ≠ b)
    {f : Promise (Cube I)} {g : Promise (Cube (I × Group N × Bool))}
    (onWord : ∀ (z : Cube I) (y : Cube (I × Group N)) (c : Bool),
        (∀ i, (reader N (fun j => y (i,j))).val = if z i then (a i).val else b.val) →
        f z = some c → g (fun u => decide (y (u.1,u.2.1) = u.2.2)) = some c) :
    sdeg (ordinary _) f * (4 * groups N / 11 + 1) ≤ sdeg (ordinary _) g := by
  obtain ⟨p,deg,sign⟩ := sign_spec g
  let encode (x : Cube (I × Group N)) (u : I × Group N × Bool) :=
    decide (x (u.1,u.2.1) = u.2.2)
  have pull := deg.subst (y:=(ordinary (I × Group N)).coord) (a:=1) encode
    (fun i => affine_bool (fun x => sgn (decide (x = i.2.2))) (i.1,i.2.1))
  rw [mul_one] at pull
  apply compress f (fun i => fiber N (a i) b) (Nat.succ_pos (4 * groups N / 11))
    (fun i => fiber_sdeg large (distinct i)) pull
  intro z y c hy hz
  exact sign (encode y) c (onWord z y c (fun i => read_fiber (x:=fun j => y (i,j)) (hy i)) hz)

/-- A single slot per variable suffices at the second expansion: use the
    first unused address as the common false label. -/
theorem second (large : 16 ≤ depth N) (v : Valid N) (u t : ℕ) (fit : Fits N [t]) :
    ∃ (I : Type) (_ : Fintype I) (f : Promise (Cube I)) (_ : Rails v [u,t] f),
      Fintype.card I = 4 * groups N ^ 2 ∧ 2 * groups N ^ 2 ≤ 11 * sdeg (ordinary _) f := by
  obtain ⟨f,⟨r⟩,hard⟩ := seed_sign large v t
  have room := ghost_room large fit
  obtain ⟨g,r',_,onWord⟩ := ghost_step (t:=u) r large room (seed_room N t)
  refine ⟨_,inferInstance,g,r',?_,?_⟩
  · simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]; ring
  let a (i) : Label N := ⟨r.wire i,(r.bound i).trans (by omega)⟩
  let b : Label N := ⟨inputs N [t],by omega⟩
  have distinct (i) : a i ≠ b := fun e => (r.bound i).ne (congrArg Fin.val e)
  exact price_step hard (ghost_cost large a b distinct (f:=f) (g:=g) onWord)

#check second
#print axioms second
end
end PartialComposition.Secret.Linear.Slot
