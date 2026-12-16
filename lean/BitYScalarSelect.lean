module

public import BitYScalarCompare
public import BitYPreCutoff
public import BitPublicBackendReserve

@[expose] public section

/-! Merge the selected indices and chronological rows in one pass.
The selected row shares its original heap handle. The recursive result
and debit are evaluated once, including on the skipping branch. -/
namespace BitYScalar

open BitXCode BitYCost BitYPre
open BitPublicFinalClock (selectRun)
open BitPublicBackendReserve (selectPrice select_ceiling)

set_option maxRecDepth 18000
set_option maxHeartbeats 4500000

def tickCode (C I J : T) : T :=
  .app (.app mulCode C) (.app succCode
    (.app (.app addCode (.app sizeCode I)) (.app sizeCode J)))

def tickWork (w : ℕ) := 2000*(w+1)^2

theorem tick_counted {C I J ρ : T} {c i j a b k w : ℕ}
    (hc : Within C ρ (num c) a) (hi : Within I ρ (num i) b) (hj : Within J ρ (num j) k)
    (wc : c.size≤w) (wi : i.size≤w) (wj : j.size≤w) :
    Within (tickCode C I J) ρ (num (c*(i.size+j.size+1))) (a+b+k+tickWork w) := by
  have u := size_apply hi
  have v := size_apply hj
  have s := succ_apply (add_apply u v)
  have h := mul_apply hc s
  have ih : i.size.size≤w := (Nat.size_le.mpr Nat.lt_two_pow_self).trans wi
  have jh : j.size.size≤w := (Nat.size_le.mpr Nat.lt_two_pow_self).trans wj
  have sh : (i.size+j.size).size≤2*w :=
    (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega)
  have th : (i.size+j.size+1).size≤2*w+1 :=
    (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega)
  have span : c.size * (64*(i.size+j.size+1).size+60) ≤ w*(64*(2*w+1)+60) := by
    gcongr
  exact h.mono (by unfold tickWork; nlinarith)

def joinBody (keep : Bool) : T :=
  let opt := T.fst (.fst .arg)
  let row := T.fst (.snd (.fst .outer))
  let out := if keep then
    .branch opt (.literal .nil) (.mk (.mk row (.fst opt)) (.literal .nil))
  else opt
  .mk out (.app (.app addCode (.snd .arg)) (.snd (.fst .arg)))

def selectTick : T := tickCode (.snd .outer) (.fst (.fst .arg)) (.fst (.fst (.snd .arg)))

def selectNext (keep : Bool) (nextIds : T) : T :=
  .app (.lam (joinBody keep)) (.mk (.app .self (.mk nextIds (.snd (.snd .arg)))) selectTick)

def selectLoop : T :=
  let ids := T.fst .arg
  let rows := T.snd .arg
  let j := T.fst (.fst rows)
  let i := T.fst ids
  let base := T.fst .outer
  let empty := T.literal .nil
  .branch ids (.mk (.literal (.pair .nil .nil)) base)
    (.branch rows (.mk empty base)
      (.branch (.app (.app eqCode j) i)
        (.branch (.app (.app ltCode j) i) (.mk empty selectTick) (selectNext false ids))
        (selectNext true (.snd ids))))

def selectCap (A : ℕ) : T := .pair (num (A+1)) (num (32*(A+1)))
def selectEnv (A : ℕ) (is rs : T) := T.pair (.pair is rs) (.pair selectLoop (selectCap A))

def selectStep (A r W : ℕ) :=
  tickWork ((32*(A+1)).size+W) + 200*W+80*(selectPrice A r W).size+700

theorem join_counted {X : Type*} {R : Rel X} {z : X} {row is rs opt cap : T}
    {out : Option (List X)} {fee tick : ℕ} (keep : Bool) (h : R z row)
    (rel : RO (RL R) out opt) :
    ∃ v, Within (joinBody keep)
      (.pair (.pair (.pair opt (num fee)) (num tick))
        (.pair (joinBody keep) (.pair (.pair is (.pair row rs)) cap)))
      (.pair v (num (tick+fee))) (15*tick.size+64*fee.size+60) ∧
      RO (RL R) (if keep then out.map (z::·) else out) v := by
  let ee := T.pair (.pair (.pair opt (num fee)) (num tick))
    (.pair (joinBody keep) (.pair (.pair is (.pair row rs)) cap))
  have op : Within (.fst (.fst .arg)) ee opt 4 := Within.arg.left.left
  have fee := add_apply (Within.arg.right : Within (.snd .arg) ee (num tick) 3)
    (Within.arg.left.right : Within (.snd (.fst .arg)) ee (num fee) 4)
  have rowEval : Within (.fst (.snd (.fst .outer))) ee row 6 := Within.outer.left.right.left
  cases keep with
  | false =>
    exact ⟨_,(Within.mk op fee).mono (by omega),rel⟩
  | true =>
    cases out with
    | none =>
      change opt=.nil at rel
      subst opt
      exact ⟨_,(Within.mk (Within.no op Within.literal) fee).mono (by omega),rfl⟩
    | some xs =>
      obtain ⟨tail,rfl,ht⟩ := rel
      have out := Within.yes (a := .literal .nil) op
        (Within.mk (Within.mk rowEval op.left) (Within.literal (y:=.nil)))
      exact ⟨_,(Within.mk out fee).mono (by omega),_,rfl,_,_,rfl,h,ht⟩

private theorem tick_bound (A W r i j : ℕ) (wi : i.size≤W) (wj : j.size≤W) (pos : 0<r) :
    (32*(A+1)*(i.size+j.size+1)).size≤(selectPrice A r W).size := by
  apply Nat.size_le_size
  unfold selectPrice
  have l := Nat.mul_le_mul_left (32*(A+1)) (show i.size+j.size+1≤2*W+1 by omega)
  have m := Nat.le_mul_of_pos_left (32*(A+1)*(2*W+1)) pos
  omega

theorem select_counted {X : Type} {R : Rel X} {ids : List ℕ} {rows : List (ℕ×X)}
    {is rs : T} {A r W : ℕ} (hi : RL RN ids is) (hr : RL (RP RN R) rows rs)
    (wi : ∀ i ∈ ids, i.size≤W) (wr : ∀ row ∈ rows, row.1.size≤W)
    (len : rows.length≤r) :
    ∃ out, Within selectLoop (selectEnv A is rs) (.pair out (num (selectRun A ids rows).2))
      (rows.length*selectStep A r W+30) ∧ RO (RL (RP RN R)) (selectRun A ids rows).1 out := by
  induction rows generalizing ids is rs with
  | nil =>
    change rs=.nil at hr
    subst rs
    cases ids with
    | nil =>
      change is=.nil at hi
      subst is
      exact ⟨_,(Within.no Within.arg.left (Within.mk Within.literal Within.outer.left)).mono (by simp),_,rfl,rfl⟩
    | cons i ids =>
      obtain ⟨_,_,rfl,_,_⟩ := hi
      exact ⟨_,(Within.yes Within.arg.left (Within.no Within.arg.right
        (Within.mk Within.literal Within.outer.left))).mono (by simp),rfl⟩
  | cons row rows ih =>
    obtain ⟨j,x⟩ := row
    obtain ⟨cur,rest,rfl,hx,hr⟩ := hr
    obtain ⟨jv,p,rfl,hj,hp⟩ := hx
    change jv=num j at hj
    subst jv
    cases ids with
    | nil =>
      change is=.nil at hi
      subst is
      exact ⟨_,(Within.no Within.arg.left (Within.mk Within.literal Within.outer.left)).mono
        (by simp),_,rfl,rfl⟩
    | cons i ids =>
      obtain ⟨iv,tail,rfl,inI,hi⟩ := hi
      change iv=num i at inI
      subst iv
      let rowsTree := T.pair (.pair (num j) p) rest
      let env := selectEnv A (.pair (num i) tail) rowsTree
      have ic : Within (.fst (.fst .arg)) env (num i) 4 := Within.arg.left.left
      have jc : Within (.fst (.fst (.snd .arg))) env (num j) 5 := Within.arg.right.left.left
      have eqc := eq_apply jc ic
      have ltc := lt_apply jc ic
      have iw := wi i List.mem_cons_self
      have jw : j.size≤W := wr (j,x) List.mem_cons_self
      have wr' (y) (hy : y∈rows) := wr y (List.mem_cons_of_mem _ hy)
      have wi' (y) (hy : y∈ids) := wi y (List.mem_cons_of_mem _ hy)
      let tick := 32*(A+1)*(i.size+j.size+1)
      have bill := tick_counted (Within.outer.right : Within (.snd .outer) env (num (32*(A+1))) 4)
        ic jc (w := (32*(A+1)).size+W) (by omega) (by omega) (by omega)
      have wi0 := min_le_right j.size i.size
      have len₀ : rows.length≤r := by simp only [List.length_cons] at len; omega
      have tw : tick.size≤(selectPrice A r W).size := tick_bound A W r i j iw jw (by
        simp only [List.length_cons] at len
        omega)
      have step {nextIds : List ℕ} {next : T} (keep : Bool)
          (sub : RL RN nextIds next) (wsub : ∀ y∈nextIds,y.size≤W)
          (arg : T) {ac : ℕ} (nextArg : Within arg env next ac) (ac_bound : ac≤4) :
           ∃ out, Within (selectNext keep arg) env
              (.pair out (num (tick+(selectRun A nextIds rows).2)))
              (rows.length*selectStep A r W +
                (tickWork ((32*(A+1)).size+W)+86*W+80*(selectPrice A r W).size+520)) ∧
            RO (RL (RP RN R))
              (if keep then (selectRun A nextIds rows).1.map ((j,x)::·) else (selectRun A nextIds rows).1) out := by
        obtain ⟨out,run,rep⟩ := ih sub hr wsub wr' len₀
        let fee := (selectRun A nextIds rows).2
        have fw : fee.size≤(selectPrice A r W).size := by
          apply Nat.size_le_size
          have h := select_ceiling A W nextIds rows wsub wr'
          unfold selectPrice at h ⊢
          exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ len₀) _)
        obtain ⟨v,ret,ok⟩ := join_counted (is := .pair (num i) tail) (rs := rest)
          (cap := .pair selectLoop (selectCap A)) (tick := tick) keep
          (show RP RN R (j,x) (.pair (num j) p) from ⟨_,_,rfl,rfl,hp⟩) rep
        have call := Within.app (Within.self (x := .pair (.pair (num i) tail) rowsTree)
          (f := .pair selectLoop (selectCap A))) (Within.mk nextArg
            (Within.arg.right.right : Within (.snd (.snd .arg)) env rest 4)) run
        have work := Within.app Within.lam (Within.mk call bill) ret
        change (selectRun A nextIds rows).2.size≤(selectPrice A r W).size at fw
        exact ⟨_,work.mono (by omega),ok⟩
      by_cases same : j = i
      · rw [show selectRun A (i::ids) ((j,x)::rows) =
          ((selectRun A ids rows).1.map ((j,x)::·),tick+(selectRun A ids rows).2) by
            simp only [selectRun,ite_eq_left same,tick]]
        rw [show decide (j = i) = true from decide_eq_true same] at eqc
        obtain ⟨out,work,ok⟩ := step true hi wi' (.snd (.fst .arg)) Within.arg.left.right (by decide)
        refine ⟨out,(Within.yes Within.arg.left (Within.yes Within.arg.right (Within.yes eqc work))).mono ?_,ok⟩
        simp only [List.length_cons,Nat.succ_eq_add_one,Nat.add_mul,one_mul]
        unfold selectStep
        omega
      · rw [show decide (j = i) = false from decide_eq_false same] at eqc
        by_cases smaller : j < i
        · rw [show selectRun A (i::ids) ((j,x)::rows) =
            ((selectRun A (i::ids) rows).1,tick+(selectRun A (i::ids) rows).2) by
              simp only [selectRun,ite_eq_right same,ite_eq_left smaller,tick]]
          rw [show decide (j < i) = true from decide_eq_true smaller] at ltc
          have allIDs : RL RN (i::ids) (.pair (num i) tail) := ⟨_,_,rfl,rfl,hi⟩
          obtain ⟨out,work,ok⟩ := step false allIDs wi (.fst .arg) Within.arg.left (by decide)
          refine ⟨out,(Within.yes Within.arg.left (Within.yes Within.arg.right
            (Within.no eqc (Within.yes ltc work)))).mono ?_,ok⟩
          simp only [List.length_cons,Nat.succ_eq_add_one,Nat.add_mul,one_mul]
          unfold selectStep
          omega
        · rw [show selectRun A (i::ids) ((j,x)::rows) = (none,tick) by
              simp only [selectRun,ite_eq_right same,ite_eq_right smaller,tick]]
          rw [show decide (j < i) = false from decide_eq_false smaller] at ltc
          refine ⟨_,(Within.yes Within.arg.left (Within.yes Within.arg.right
            (Within.no eqc (Within.no ltc (Within.mk Within.literal bill))))).mono ?_,rfl⟩
          simp only [List.length_cons,Nat.succ_eq_add_one,Nat.add_mul,one_mul]
          unfold selectStep
          omega

end BitYScalar

#print axioms BitYScalar.select_counted
