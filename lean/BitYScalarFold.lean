module

public import BitYScalarFoldTail
public import BitYScalarSelect

@[expose] public section

/-! The counted fold runs the chronological selector once. Failure reuses
that pair. Success reads the selected residues and their original ID count. -/
namespace BitYScalar
open BitXCode BitYCost BitYPre
open BitXCode (index)
open BitPublicFinalClock (selectRun foldRun)
open BitPublicBackendReserve (selectPrice select_ceiling)
open PrivateChronological (Row)

noncomputable section
set_option maxRecDepth 23000
set_option maxHeartbeats 5000000

abbrev push (x body cap : T) := T.pair x (.pair body cap)

def preparedProduct (N rows : T) : T :=
  .app (.mk (.literal productLoop) (.mk N (.app (.app zmodNatCastCode N) (.literal (num 1))))) rows

def foldWork : T :=
  let N := index 5
  let A := index 4
  let start := index 3
  let ids := index 2
  let picked := T.fst (.fst .arg)
  let count := T.app (.lam sizeOfListBody) ids
  let fee := T.snd .arg
  let prod := preparedProduct N picked
  let input := T.mk N (.mk A (.mk start (.mk count (.mk fee prod))))
  .branch (.fst .arg) .arg (.app (.lam foldTail) input)

def foldBody : T :=
  let base := T.app succCode (index 3)
  let factor := T.app (.app mulCode (.literal (num 32))) base
  let args := T.mk (index 1) .arg
  .app (.lam foldWork) (.app (.mk (.literal selectLoop) (.mk base factor)) args)

def foldCode : T := .lam (.lam (.lam (.lam (.lam foldBody))))

def foldEnv (N A start : ℕ) (ids rows ρ : T) : T :=
  push rows foldBody (push ids (.lam foldBody) (push (num start) (.lam (.lam foldBody))
    (push (num A) (.lam (.lam (.lam foldBody))) (push (num N) (.lam (.lam (.lam (.lam foldBody)))) ρ))))

def foldTree {N : ℕ} (A start : ℕ) (ids : List ℕ) (rows : List (ℕ×Row N)) : T :=
  let v := foldRun A start ids rows
  .pair (optionTree (residue N) v.1) (num v.2)

def foldTailCost (N A start len maxFee : ℕ) :=
  len*(15*len.size+18+productUnit N) +
    (N.size+A.size+start.size+len.size+maxFee.size+2)^foldTailExp+1000

theorem fold_success {N A start : ℕ} (pos : 0<N) {ids : List ℕ} {picked : List (ℕ×Row N)}
    {is x ρ : T} {paid maxFee : ℕ}
    (hi : RL RN ids is) (hx : RL (RP RN (ScalarRow N)) picked x)
    (hlen : picked.length=ids.length) (hfee : paid≤maxFee) (rs : T) :
    let q : FoldArgs := ⟨N,pos,A,start,ids.length,paid,scalarProduct picked⟩
    Within foldWork (push (.pair (.pair x .nil) (num paid)) foldWork (foldEnv N A start is rs ρ))
      q.result (foldTailCost N A start ids.length maxFee) := by
  let q : FoldArgs := ⟨N,pos,A,start,ids.length,paid,scalarProduct picked⟩
  let env := push (.pair (.pair x .nil) (num paid)) foldWork (foldEnv N A start is rs ρ)
  have getN : Within (index 5) env (num N) 12 := indexed 5 rfl
  have getA : Within (index 4) env (num A) 10 := indexed 4 rfl
  have getS : Within (index 3) env (num start) 8 := indexed 3 rfl
  have getI : Within (index 2) env is 6 := indexed 2 rfl
  have getL := Within.app Within.lam getI (length_counted hi le_rfl env)
  have getFee : Within (.snd .arg) env (num paid) 3 := Within.arg.right
  have getPicked : Within (.fst (.fst .arg)) env x 4 := Within.arg.left.left
  have one := residue_cast_counted (n:=N) (a:=1) pos getN Within.literal
  simp only [Nat.cast_one] at one
  have getProd := Within.app (Within.mk (Within.literal (y:=productLoop)) (Within.mk getN one))
    getPicked (product_counted pos hx)
  have input := Within.mk getN (Within.mk getA (Within.mk getS (Within.mk getL (Within.mk getFee getProd))))
  have work := Within.app (Within.lam (p:=foldTail)) input (fold_tail_counted q _)
  have pn : q.width+2≤N.size+A.size+start.size+ids.length.size+maxFee.size+2 := by
    have h := Nat.size_le_size hfee
    unfold q FoldArgs.width
    dsimp only
    omega
  have pw := Nat.pow_le_pow_left pn foldTailExp
  have div : BitYArithmetic.divCost 1 N≤351 := by
    unfold BitYArithmetic.divCost
    simp only [Nat.size_one,one_mul] <;>
      exact Nat.add_le_add_right (Nat.mul_le_mul_left 159 (min_le_left 1 N.size)) 192
  have run := Within.yes (a:=.arg)
    (Within.arg.left : Within (.fst .arg) env (.pair x .nil) 3) work
  refine run.mono ?_
  unfold foldTailCost
  rw [hlen]
  have sum := Nat.mul_add ids.length (15*ids.length.size+18) (productUnit N)
  omega

def foldPrice (N A start len r W : ℕ) :=
  r*selectStep A r W + foldTailCost N A start len (selectPrice A r W) + 3000*(A.size+3)^2

theorem fold_counted {N A start W : ℕ} (pos : 0<N) {ids : List ℕ} {rows : List (ℕ×Row N)}
    {is rs : T} (hi : RL RN ids is) (hr : RL (RP RN (ScalarRow N)) rows rs)
    (wi : ∀ i∈ids, i.size≤W) (wr : ∀ x∈rows, x.1.size≤W) (ρ : T) :
    Within foldBody (foldEnv N A start is rs ρ) (foldTree A start ids rows)
      (foldPrice N A start ids.length rows.length W) := by
  let env := foldEnv N A start is rs ρ
  have getA : Within (index 3) env (num A) 8 := indexed 3 rfl
  have getI : Within (index 1) env is 4 := indexed 1 rfl
  have getR : Within .arg env rs 2 := Within.arg
  have base := succ_apply getA
  have factor := mul_apply (Within.literal (y:=num 32)) base
  have charge : (32 : ℕ).size*(64*(A+1).size+60)≤ 6*(64*(A.size+1)+60) := by
    have h : (A+1).size≤A.size+1 := by
      have d := BitYArithmetic.size_add A 1
      rw [Nat.size_one] at d
      by_cases az : A=0
      · simp [az]
      · have ap : 0<A.size := Nat.size_pos.mpr (Nat.pos_of_ne_zero az)
        omega
    change 6*(64*(A+1).size+60)≤_
    omega
  obtain ⟨out,s,rel⟩ := select_counted (A := A) hi hr wi wr le_rfl
  have run := Within.app (Within.mk (Within.literal (y:=selectLoop)) (Within.mk base factor))
    (Within.mk getI getR) s
  let paid := (selectRun A ids rows).2
  have size := select_ceiling A W ids rows wi wr
  have endBound : 2*(8+15*A.size+6)+6*(64*(A.size+1)+60)+100 ≤
      3000*(A.size+3)^2 := by nlinarith
  cases res : (selectRun A ids rows).1 with
  | none =>
    rw [res] at rel
    change out=.nil at rel
    subst out
    have stop' : Within foldWork (push (.pair .nil (num paid)) foldWork env) (.pair .nil (num paid)) 6 :=
      Within.no Within.arg.left Within.arg
    have all := Within.app Within.lam run stop'
    simp only [foldTree,foldRun,res,optionTree]
    exact all.mono (by unfold foldPrice; omega)
  | some picked =>
    rw [res] at rel
    obtain ⟨x,rfl,hr⟩ := rel
    have hsel : PrivateChronologicalScalars.select ids rows=some picked :=
      (BitPublicFinalClock.select_value A ids rows).symm.trans res
    have hlen : picked.length=ids.length := by
      simpa only [List.length_map] using congrArg List.length (PrivateChronologicalScalars.select_exact hsel).1
    have after := fold_success (A:=A) (start:=start) pos (ρ:=ρ) hi hr hlen size rs
    have full := Within.app Within.lam run after
    simp only [foldTree,foldRun,res,optionTree,hlen]
    simp only [FoldArgs.result,FoldArgs.power,scalarProduct] at full
    exact full.mono (by unfold foldPrice; omega)

end
end BitYScalar

#print axioms BitYScalar.fold_counted
