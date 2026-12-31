module

public import DenseHCCalibration
public import DenseHCCover

@[expose] public section

namespace DenseHC.Factor
open scoped Classical

variable {α : ℝ}

/-- A finite list of scales, uniform in order and graph, suffices even when
approximation accuracies vary arbitrarily with the expansion scale. -/
theorem Design.targets (d : Design α) (lp : LPY35) (ε : ℕ → ℝ) (he : ∀ j, 0 < ε j) :
    ∃ J N : ℕ, ∀ n ≥ N, ∀ D : ℕ, α * n ≤ D → ∀ G R : DGraph (Fin n),
      Legal false G → Contains G R → Regular R D →
      ∃ j ≤ J, ∃ k, ∃ p : Labels (Fin n) (Fin k), ∃ g, d.Target G R D j (ε j) p g := by
  choose f hf using fun j => d.tune j (ε j) (he j)
  choose m hm using fun j => (hf j).2.2.2.2
  obtain ⟨J,_,all⟩ := portfolio lp d.density d.tau d.tiny f (fun j => (hf j).1)
  obtain ⟨M,hM⟩ := common_cutoff J m
  refine ⟨J,max 3 (max M J),?_⟩
  intro n hn D deg G R legal sub reg
  have ok : Legal false R := ⟨fun i e => legal.1 _ (sub i i e),by simp⟩
  obtain ⟨j,hj,lo,ρ,ν,hr,tiny,lv,_,k,p,part⟩ := all n (by omega) D deg R ok reg
  obtain ⟨σ,win,small⟩ := hm j n ((hM j hj).trans (by omega)) lo
  have le := mul_le_mul_of_nonneg_left tiny d.coeffOff_pos.le
  obtain ⟨_,s1,s2,s3,_⟩ := hf j
  exact ⟨j,hj,d.calibrate (by omega) legal sub reg deg lo lv part hr (by linarith)
    (by linarith) (le.trans s3) win (le.trans small)⟩

theorem completion (lp35 : LPY35) (lp42 : LPY42) (ha : 0 < α) :
    ∃ K b N : ℕ, 1 ≤ K ∧ CompletionTheorem α K b N := by
  obtain ⟨d⟩ := design lp42 ha
  obtain ⟨_,N,go⟩ := d.targets lp35 (fun _ => 1) (fun _ => zero_lt_one)
  refine ⟨d.K,d.imbalanceCap,N,d.kpos,?_⟩
  rintro n hn G legal ⟨R,sub,D,deg,reg⟩
  rw [Nat.card_eq_fintype_card,Fintype.card_fin] at deg
  obtain ⟨_,_,k,p,g,t⟩ := go n hn D deg G R legal sub reg
  exact ⟨k,t.count,p.map g,t.balanced,t.trueCompletion⟩

/-- Theorem 2. No assumption on circuit complexity or on ED. All collisions
map to YES, while the factor promise is imposed only in the counted bucket of
negative distinct inputs. The certificate rank r can vary across projections. -/
theorem affine_obstruction (lp35 : LPY35) (lp42 : LPY42) (ha : 0 < α) :
    ∃ B : ℕ, ∀ {n w r : ℕ} {u : Bool} {F : Data w → DGraph (Fin n)},
      6 ≤ w → 1 ≤ r → Projection r u F →
      ((negatives α F).card * (2 ^ r) ^ (length w / (4 * r)) ≤
        2 ^ (length w + B * n) * (2 ^ r - 1) ^ (length w / (4 * r))) ∧
      (∀ d : ℕ, 2 ^ length w ≤ (negatives α F).card * 2 ^ d →
        length w < 4 * r * 2 ^ r * (B * n + d + 1)) := by
  obtain ⟨K,b,N,hk,t⟩ := completion lp35 lp42 ha
  exact t.projection hk

/-- A uniform finite form of the linear-vertex consequence for fixed r and
sublinear deficit. The coefficient is chosen before the graph order and map. -/
theorem linear_vertices (lp35 : LPY35) (lp42 : LPY42) (ha : 0 < α) {r : ℕ} (hr : 1 ≤ r) :
    ∃ C : ℕ, ∀ {n w d : ℕ} {u : Bool} {F : Data w → DGraph (Fin n)},
      6 ≤ w → Projection r u F → 2 ^ length w ≤ (negatives α F).card * 2 ^ d →
      8 * r * 2 ^ r * (d + 1) ≤ length w → length w < C * n := by
  obtain ⟨B,thm⟩ := affine_obstruction lp35 lp42 ha
  refine ⟨8 * r * 2 ^ r * B,?_⟩
  intro n w d u F hw proj large small
  have le := (thm hw hr proj).2 d large
  linarith only [small,le]

end DenseHC.Factor
