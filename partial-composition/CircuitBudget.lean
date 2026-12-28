module
public import CircuitPrinter

@[expose] public section
namespace PartialComposition.Secret.Linear.Sweep.CircuitPrint
open SequentialSweep
variable {N R k m n t : ℕ} {l : List ℕ}

private theorem edge_bound (pos : 1 ≤ N) (kn : k ≤ N) : edgeOps k ≤ 144*N^2 := by
  have cost := Nat.mul_le_mul kn (show 32+8*(k+1) ≤ 48*N by omega)
  rw [show N*(48*N) = 48*N^2 by ring] at cost
  have := Nat.le_self_pow (by decide : 2 ≠ 0) N
  unfold edgeOps; omega

def scaleBlock (R N : ℕ) := R^2*N^2

private theorem block_bound (pos : 1 ≤ N) (big : 1 ≤ R) (kn : k ≤ N)
    (rows : m ≤ R) (cols : n ≤ R) : blockOps k m n ≤ 256*scaleBlock R N := by
  have he := edge_bound pos kn
  have h : 1 ≤ N^2 := Nat.pow_pos pos
  have q : 1 ≤ R*N^2 := Nat.mul_pos big h
  have f : 1 ≤ R*(R*N^2) := Nat.mul_pos big q
  have cost := Nat.mul_le_mul cols (show 8+edgeOps k ≤ 160*N^2 by omega)
  rw [show R*(160*N^2) = 160*(R*N^2) by ring] at cost
  have body := Nat.mul_le_mul rows (show 24+n*(8+edgeOps k) ≤ 192*(R*N^2) by omega)
  rw [show R*(192*(R*N^2)) = 192*(R*(R*N^2)) by ring] at body
  rw [blockOps,scaleBlock,sq R,Nat.mul_assoc R]; omega

private theorem per_stage (large : 16 ≤ depth N) (fit : Fits N (t::l))
    (chain : (t::l).IsChain (fun t u => 2*u+1 ≤ 3*t)) :
    stageOps (data N) (assemble (data N) l) t + 8*t ≤ 1024*scaleBlock (limit N) N := by
  have sz := base_size large
  have pos : 1 ≤ N := by omega
  have big := pos.trans (registers large).1
  have kn : (data N).k ≤ N := (Nat.le_mul_of_pos_left _ (by decide : 0 < 2^51)).trans (scale large).1
  have h := safe_stage large fit chain
  have endLayer := block_bound pos big kn h.arity h.middle
  have middle := block_bound pos big kn h.middle h.first
  have first := block_bound pos big kn h.first h.next
  have ht := fit.tail.2.trans (show budget N ≤ N from (Nat.sub_le _ _).trans (Nat.log_le_self _ _))
  have base : N ≤ scaleBlock (limit N) N := (Nat.le_self_pow (by decide : 2 ≠ 0) N).trans
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos big))
  simp only [advance] at first
  dsimp only [stageOps]
  omega

private theorem assembly_bound (large : 16 ≤ depth N) (fit : Fits N l)
    (chain : l.IsChain (fun t u => 2*u+1 ≤ 3*t)) :
    assemblyOps (data N) l ≤ l.length*(1024*scaleBlock (limit N) N) := by
  induction l with
  | nil => simp [assemblyOps]
  | cons t l ih =>
    have old := ih fit.tail.1 chain.tail
    have fee := per_stage large fit chain
    rw [assemblyOps,List.length_cons,Nat.succ_mul l.length (1024*scaleBlock (limit N) N)]
    omega

private theorem history_bound (large : 16 ≤ depth N) : (history N).length ≤ 2*N^2 := by
  have k : groups N ≤ N := (Nat.le_mul_of_pos_left _ (by decide : 0 < 2^51)).trans (scale large).1
  have m := (valid large).le.trans k
  have := base_size large
  rw [history,loopHistory,row_size,List.length_map,Vector.length_toList]
  exact (Nat.mul_le_mul k (show labels N+1 ≤ 2*N by omega)).trans_eq (by ring)

theorem post_bound (large : 16 ≤ depth N) : postOps N ≤ 2^15*(N*scaleBlock (limit N) N) := by
  have sz := base_size large
  have pos : 1 ≤ N := by omega
  have big := pos.trans (registers large).1
  obtain ⟨_,len,_,_,chain,total,_⟩ := plan_spec large
  have dn : Nat.log 2 N+1 ≤ N := Nat.log_lt_self 2 (by omega)
  have d : depth N ≤ Nat.log 2 N := Nat.log_le_self _ _
  have kn : groups N ≤ N := (Nat.le_mul_of_pos_left _ (by decide : 0 < 2^51)).trans (scale large).1
  have a : bits N ≤ N := Nat.lt_two_pow_self.le.trans kn
  have hist := history_bound large
  have fit : Fits N (plan N) := total.le
  have inp : inputs N (plan N) ≤ limit N := (input_bound large fit chain).trans
    (at_most large (by decide))
  have pad := block_bound pos big kn inp (registers large).1
  have steps := (assembly_bound large fit chain).trans
    (Nat.mul_le_mul_right _ (show (plan N).length ≤ 6*N by omega))
  let S := scaleBlock (limit N) N
  have eq : 6*N*(1024*S) = 6144*(N*S) := by ring
  rw [eq] at steps
  have sq : N^2 ≤ S := Nat.le_mul_of_pos_left _ (Nat.pow_pos big)
  have sm := Nat.le_self_pow (by decide : 2 ≠ 0) N
  have up : S ≤ N*S := Nat.le_mul_of_pos_left _ pos
  dsimp only [postOps]
  unfold S at steps sq up
  omega

theorem bit_bound (large : 16 ≤ depth N) :
    bitPrice (width N)*postOps N ≤ 2^46*N^4113 := by
  have dn : Nat.log 2 N+1 ≤ N := Nat.log_lt_self 2 (by have := base_size large; omega)
  have w : width N+1 ≤ 4097*N := by unfold width; omega
  have price : bitPrice (width N) ≤ 2^31*N^2 := by
    refine (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left w 2)).trans ?_
    rw [mul_pow,← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by decide)
  refine (Nat.mul_le_mul price (post_bound large)).trans_eq ?_
  unfold scaleBlock limit
  rw [← pow_mul]
  ring

end PartialComposition.Secret.Linear.Sweep.CircuitPrint
