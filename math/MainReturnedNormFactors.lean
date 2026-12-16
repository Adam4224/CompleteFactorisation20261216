module

public import MainReturnedWord
public import MainInternalChildren

@[expose] public section

/-! Astra 6.2. Each executed internal atom restores a genuine incoming
prime exactly once and records the full absolute norm factorization. -/
noncomputable section
namespace MainReturnedNormFactors
open Filter Finset FifthWindowCase FifthIncoming FifthIncomingPublic FifthIncomingNormalization
open MainInternalRecursiveExecution MainInternalRequestLoop MainInternalChildLoop MainActualDescentDepth
open MainInternalRational (internalWidth)
open FifthPrintedStoppedSource OriginalMainRootedResidual
open FifthPrintedGateWiring (Report accepts rawChecks reject)
open FifthOwnRawSearch (ranks)
open FifthSourceIncidence (pointSlope)
open scoped Classical Topology
set_option maxRecDepth 16000
set_option maxHeartbeats 5600000
universe u

def ValidNorm {d : ℕ} (F : FieldIncidences.Form d) (a : Atom) : Prop :=
  a.point.1.Coprime a.point.2 ∧ 0<a.point.2 ∧
    ∃ Y,accepts Y (FieldIncidences.norm F a.point) a.algebraic

private theorem rankChecked {N y Y : ℕ} {H GR GA : Type*} (D : Finset Point) (a b : Point→ℕ)
    (rFun : H→Point→GR→Report) (aFun : H→Point→GR→GA→Report) (fFun : H→Point→GR→GA→Bool)
    (state : H) (bits : Block D (GR×GA)) {v : Point} (rank : ranks D bits.1=some v)
    (hit : (MainRoutedGate.rankCall D N y Y a b rFun aFun fFun state bits).verified=true) : rawChecks v := by
  unfold MainRoutedGate.rankCall at hit
  rw [rank] at hit
  let rat := rFun state v bits.2.1
  let alg := aFun state v bits.2.1 bits.2.2
  let view : Attempt := if rawChecks v then
    if FifthPrintedGateWiring.globalFactor N rat≠none then
      ⟨FifthPrintedGateWiring.globalFactor N rat,false,false,false⟩
    else if accepts y (a v) rat.factors then
      if FifthPrintedGateWiring.globalFactor N alg≠none then
        ⟨FifthPrintedGateWiring.globalFactor N alg,true,false,false⟩
      else if accepts Y (b v) alg.factors then
        ⟨none,true,true,fFun state v bits.2.1 bits.2.2⟩
      else ⟨none,true,false,false⟩
    else reject
  else reject
  change view.verified=true at hit
  by_contra no
  simp only [view,if_neg no,reject,Bool.false_eq_true] at hit
private theorem parentDivides {N n Q r e : ℕ} (k : Key N) (prime : k.1.val.Prime)
    (F : FieldIncidences.Form (n+2)) (root : FieldIncidences.isRoot F k.1.val (MainInternalRecursiveExecution.slope k).val)
    {v : Point} (hv : v∈domain N Q r e k) : k.1.val∣FieldIncidences.norm F v := by
  letI : Fact k.1.val.Prime := ⟨prime⟩
  have raw := (mem_filter.mp hv).2
  have sl : (v.1:ZMod k.1.val)=MainInternalRecursiveExecution.slope k*(v.2:ZMod k.1.val) := raw.2.2.2.1
  have nd : ¬k.1.val∣v.2 := raw.2.2.2.2
  have cop : v.2.Coprime k.1.val := (prime.coprime_iff_not_dvd.mpr nd).symm
  have u := (ZMod.isUnit_iff_coprime _ _).mpr cop
  have same : pointSlope k.1.val v=MainInternalRecursiveExecution.slope k := by
    unfold pointSlope
    rw [sl,mul_assoc,ZMod.mul_inv_of_unit _ u,mul_one]
  apply (FieldIncidences.rootAtSlope F v cop).mpr
  change FieldIncidences.isRoot F k.1.val (pointSlope k.1.val v).val
  rw [same]
  exact root

private theorem allReturned {N : ℕ} {W H C : Type*} (child : H→ℕ→C→H×Outcome N W)
    {qs : List ℕ} {words : List W}
    (found : List.Forall₂ (fun q w=>∃k c,(child k q c).2=.row w) qs words) :
    ∀ w∈words,∃q∈qs,∃k c,(child k q c).2=.row w := by
  induction found with
  | nil => simp
  | @cons q w _ ws proof _ ih =>
    intro a mem
    rcases List.mem_cons.mp mem with equal|inner
    · subst a
      obtain ⟨k,c,done⟩ := proof
      exact ⟨q,List.mem_cons_self,k,c,done⟩
    · obtain ⟨p,mem,k,c,row⟩ := ih a inner
      exact ⟨p,List.mem_cons_of_mem _ mem,k,c,row⟩

private theorem rankedNorm {N n Q r e : ℕ} {F : FieldIncidences.Form (n+2)} {H GR GA C : Type u}
    (R : Recognizers N n Q r F H GR GA) (fieldBad : ℤ) (key : Key N)
    (prime : key.1.val.Prime) (active : 2^step N e<key.1.val)
    (gap : 2^step N e≤ internalWidth N e/2) (root : FieldIncidences.isRoot F key.1.val (MainInternalRecursiveExecution.slope key).val)
    (child : H→(q : ℕ)→ZMod q→C→H×Outcome N Word)
    (known : ∀ state q (t : ZMod q) bits W,q.Prime →
      FieldIncidences.isRoot F q t.val → (child state q t bits).2=.row W → ∀ a∈W,ValidNorm F a)
    (bits : Tape (LocalBlock N Q r e GR GA C key) (rawCount N e)) (state : H) (W : Word)
    (returned : (runRanked R fieldBad key child bits state).2=.row W) : ∀a∈W,ValidNorm F a := by
  unfold runRanked at returned
  obtain ⟨k,u,_,fired⟩ := MainReturnedWord.stoppedRow _ _ _ _ _ _ _ returned
  unfold localStep at fired
  obtain ⟨v,rank,verified,keep⟩ := MainReturnedWord.reachedRow _ _ _ _ k u W fired
  let D := domain N Q r e key
  let p := key.1.val
  let Y := 2^step N e
  let rat := (R.rational e p k v u.2.1).report (y N)
  let alg := (R.algebraic e p k v u.2.1 u.2.2.1).report Y
  let down := fun h q c=>child h q (pointSlope q v) c
  let qs := ordered (2^baseBits N) fieldBad alg.factors
  let start := R.enter e p k v u.2.1 u.2.2.1
  let ended := MainInternalChildLoop.run down Y qs u.2.2.2 start
  let rFun : H→Point→GR→Report := fun z v g=>(R.rational e p z v g).report (y N)
  let aFun : H→Point→GR→GA×Tape C Y→Report := fun z v g j=>(R.algebraic e p z v g j.1).report Y
  let fFun : H→Point→GR→GA×Tape C Y→Bool :=
    fun z v g j=>!(localComplete (e:=e) R fieldBad key child z v (g,j)).2.failedFlag
  have hit : (MainRoutedGate.rankCall D N (y N) Y (fun v=>r*v.2-Q*v.1) (fun v=>FieldIncidences.norm F v/p)
      rFun aFun fFun k u).verified=true := verified
  have head : accepts Y (FieldIncidences.norm F v/p) alg.factors := by
    with_reducible exact (MainRoutedGate.rankVerified D N (y N) Y (fun v=>r*v.2-Q*v.1)
      (fun v=>FieldIncidences.norm F v/p) rFun aFun fFun k u v rank hit).2.1
  have inside : v∈D := FifthPrintedGateWiring.decodedInDomain rank
  have incoming : p∣FieldIncidences.norm F v := parentDivides key prime F root inside
  have full := (MainInternalRecognizedSearch.restoreParent prime active incoming alg.factors head).1
  have raw : rawChecks v := rankChecked D (fun v=>r*v.2-Q*v.1) (fun v=>FieldIncidences.norm F v/p)
    rFun aFun fFun k u rank hit
  have denom : internalWidth N e/2<v.2 := (mem_Ioc.mp (mem_product.mp (mem_filter.mp inside).1).2).1
  change commit N p v rat alg ended.2=.row W at keep
  cases done : ended.2 with
  | failed => simp only [done,commit] at keep <;> contradiction
  | factor d hd => simp only [done,commit] at keep <;> contradiction
  | row words =>
    have line : (⟨p,v,rat.factors,(p,1)::alg.factors⟩::words.flatten : Word)=W := by
      apply Outcome.row.inj
      simpa only [done,commit] using keep
    have children := MainReturnedWord.childRows down Y qs u.2.2.2 start words done
    intro a ha
    rw [←line] at ha
    rcases List.mem_cons.mp ha with here|later
    · subst a
      exact ⟨raw.2,(Nat.zero_le _).trans_lt denom,p,full⟩
    · obtain ⟨w,mem,inner⟩ := List.mem_flatten.mp later
      obtain ⟨q,req,k,tape,h⟩ := allReturned down children w mem
      obtain ⟨_,_,j,entry⟩ := orderedEntry req
      obtain ⟨qp,cap,jpos⟩ := head.2.1 (q,j) entry
      have divides : q∣FieldIncidences.norm F v/p := head.2.2 ▸ MainTopChildWitness.entryDivides entry jpos
      have dv := divides.trans (Nat.div_dvd_of_dvd incoming)
      letI : Fact q.Prime := ⟨qp⟩
      have cop : v.2.Coprime q := (primeCoprime qp raw.1 (cap.trans_lt (gap.trans_lt denom))).symm
      have childRoot : FieldIncidences.isRoot F q (pointSlope q v).val := (FieldIncidences.rootAtSlope F v cop).mp dv
      exact known k q (pointSlope q v) tape w qp childRoot h a inner

theorem internalNorm (hgap : ∀ e : ℕ,baseBits N≤e → e≤firstBits N → 2^step N e≤ internalWidth N e/2)
    (bounds : ∀ e : ℕ,baseBits N≤e → e≤firstBits N → baseBits N≤step N e ∧ step N e≤e)
    {n Q r : ℕ} {F : FieldIncidences.Form (n+2)} {H GR GA : Type u}
    (R : Recognizers N n Q r F H GR GA) (fieldBad : ℤ) :
    ∀ h e (key : Key N) (bits : FamilyTape N Q r GR GA h e) (state : H) (W : Word),
    baseBits N≤e → e≤firstBits N → key.1.val.Prime → FieldIncidences.isRoot F key.1.val (MainInternalRecursiveExecution.slope key).val →
    (MainInternalRecursiveExecution.run R fieldBad h e key bits state).2=.row W → ∀a∈W,ValidNorm F a := by
  intro h
  induction h with
  | zero =>
    intro e key bits state W _ _ _ _ returned
    by_cases base : key.1.val≤2^baseBits N
    · have eq : []=W := Outcome.row.inj (by simpa only [MainInternalRecursiveExecution.run,if_pos base] using returned)
      rw [←eq]
      simp
    · simp only [MainInternalRecursiveExecution.run,if_neg base] at returned <;> contradiction
  | succ h ih =>
    intro e key bits state W low high prime root returned
    by_cases base : key.1.val≤2^baseBits N
    · have eq : []=W := Outcome.row.inj (by simpa only [MainInternalRecursiveExecution.run,if_pos base] using returned)
      rw [←eq]
      simp
    · have limits := bounds e low high
      have nextHi := limits.2.trans high
      by_cases carry : key.1.val≤2^step N e
      · exact ih (step N e) key (bits key).1 state W limits.1 nextHi prime root (by
          simpa only [MainInternalRecursiveExecution.run,if_neg base,if_pos carry] using returned)
      · let down := fun (k : H) (q : ℕ) (t : ZMod q) (v : FamilyTape N Q r GR GA h (step N e))=>
          if live : q≤2^firstBits N ∧ t.val≤2^firstBits N then
            MainInternalRecursiveExecution.run R fieldBad h (step N e)
              (⟨q,Nat.lt_succ_of_le live.1⟩,⟨t.val,Nat.lt_succ_of_le live.2⟩) v k
          else (k,.failed)
        have checked : (runRanked R fieldBad key down (bits key).2 state).2=.row W := by
          simpa only [MainInternalRecursiveExecution.run,if_neg base,if_neg carry,down] using returned
        apply rankedNorm R fieldBad key prime (Nat.lt_of_not_ge carry) (hgap e low high) root down _ (bits key).2 state W checked
        intro k q t v Ws qp tr row
        by_cases live : q≤2^firstBits N ∧ t.val≤2^firstBits N
        · letI : NeZero q := ⟨qp.ne_zero⟩
          let next : Key N := ⟨⟨q,Nat.lt_succ_of_le live.1⟩,⟨t.val,Nat.lt_succ_of_le live.2⟩⟩
          have same : MainInternalRecursiveExecution.slope next=t := ZMod.natCast_zmod_val t
          exact ih (step N e) next v k Ws limits.1 nextHi qp (by simpa only [same] using tr) (by
            simpa only [down,dif_pos live] using row)
        · simp only [down,dif_neg live] at row <;> contradiction

end MainReturnedNormFactors
#print axioms MainReturnedNormFactors.internalNorm
