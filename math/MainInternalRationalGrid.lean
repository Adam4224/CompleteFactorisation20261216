module

public import MainInternalRationalCells

@[expose] public section

/-! Astra 6.2. The original-law grid and thin-pair budget on all main internal levels. -/
noncomputable section
namespace MainInternalRationalGrid
open Finset Filter Real IntegerInputScales FifthWindowCase
open FifthOwnRationalPopulation (mesh meshRanges timeTop)
open FifthIncoming FifthIncomingNormalization FifthChildRationalPopulation MainInternalRational
open FifthChildRationalGrid RationalGridEnergy MainInternalRationalCells
open scoped Classical BigOperators Topology
set_option maxRecDepth 7000
set_option maxHeartbeats 900000

private theorem cellCap {q y j M V Q i k : ℕ} (M32 : 32≤M) (q4 : 4≤q) (qp : q.Prime) (jp : 0<j)
    (hQ : Q∈fieldPrimes M)
    (capA : ((cell (childNumerators q y M V) (vkey j M V) i).card:ℝ)≤4096*(childNumerators q y M V).card/(j:ℝ))
    (capB : ((cell (childDenominatorsAt q V) (bkey j V) k).card:ℝ)≤128*(childDenominatorsAt q V).card/(j:ℝ)) :
    cellReference q y j M V Q i k≤1048576*childReference q y M V/(j:ℝ)^2 := by
  have Qlo := (fieldPrimeData hQ).2.1
  have h : (M:ℝ)≤(3/2:ℝ)*(Q.totient:ℝ) := by
    rw [Nat.totient_prime (fieldPrimeData hQ).1]
    have x : 2*(M:ℝ)≤3*((Q-1:ℕ):ℝ) := by exact_mod_cast (show 2*M≤3*(Q-1) by omega)
    linarith only [x]
  have kq : (q:ℝ)≤(4/3:ℝ)*(q.totient:ℝ) := by
    rw [Nat.totient_prime qp]
    have x : 3*(q:ℝ)≤4*((q-1:ℕ):ℝ) := by exact_mod_cast (show 3*q≤4*(q-1) by omega)
    linarith only [x]
  have mP : (0:ℝ)<M := Nat.cast_pos.mpr ((by decide : 0<32).trans_le M32)
  have qT : 0<(q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr qp.pos)
  have QT : 0<(Q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (fieldPrimeData hQ).1.pos)
  have prod := mul_le_mul kq h mP.le (mul_nonneg (by norm_num : (0:ℝ)≤4/3) qT.le)
  have cap := mul_le_mul capA capB (Nat.cast_nonneg _) (by positivity)
  unfold cellReference OriginalSmoothRationalGrid.reference childReference
  rw [div_div]
  refine (div_le_div_of_nonneg_right cap (mul_nonneg qT.le QT.le)).trans ?_
  have top := div_le_div_of_nonneg_left (show 0≤(4096*(childNumerators q y M V).card/(j:ℝ))*(128*(childDenominatorsAt q V).card/(j:ℝ)) by positivity)
    (show 0<(q:ℝ)*M/2 by positivity) (show (q:ℝ)*M/2≤(q.totient:ℝ)*Q.totient by nlinarith only [prod])
  exact top.trans_eq (by ring)

def error (C : ℝ) (N e q Q r : ℕ) (s : ZMod q) :=
  sumErrors C q (y N) (mesh N) (M N) (internalWidth N e) Q r s

def bad (C : ℝ) (N e q Q r : ℕ) (s : ZMod q) : Prop :=
  (childReference q (y N) (M N) (internalWidth N e))^2/(mesh N:ℝ)^4<error C N e q Q r s

def physicalCell (N e q Q r i k : ℕ) (s : ZMod q) :=
  cellCount q (y N) (mesh N) (M N) (internalWidth N e) Q r i k s

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) : ∃C : ℝ,0≤C ∧
    ∀ᶠ N : ℕ in atTop,∀e q : ℕ, baseBits N≤e → e≤firstBits N → (pr : q.Prime) →
    2^baseBits N≤q → q≤2^e →
    (by letI : Fact q.Prime := ⟨pr⟩
        exact markedMean q (M N) (fun Q r s => if bad C N e q Q r s then 1 else 0)≤exp (-(95/100:ℝ)*H N)) ∧
    (∀Q∈fieldPrimes (M N),∀r∈offsets (M N),∀s : ZMod q,admissible q Q r s → ¬bad C N e q Q r s →
      ∀i∈range (mesh N),∀k∈range (mesh N),
        (physicalCell N e q Q r i k s:ℝ)≤1048578*childReference q (y N) (M N) (internalWidth N e)/(mesh N:ℝ)^2) ∧
    (by letI : Fact q.Prime := ⟨pr⟩
        exact markedMean q (M N) (fun Q r s => ∑i∈range (mesh N),∑k∈range (mesh N),
          (physicalCell N e q Q r i k s:ℝ)^2)≤
          (2*(1048577:ℝ)^2+2)*(childReference q (y N) (M N) (internalWidth N e))^2/(mesh N:ℝ)^2) := by
  obtain ⟨C,C0,base⟩ := integratedCells grh
  refine ⟨C,C0,?_⟩
  filter_upwards [MainInternalRationalLaw.guards,MainInternalRational.referenceFloor rh,
    MainInternalRationalLaw.residual rh,MainInternalRationalLaw.allowances rh C0,
    numeratorCells rh,denominatorCells rh,meshLog (by norm_num : (0:ℝ)<1/1000),
    meshRanges,baseTop.eventually_ge_atTop 32,FifthIncomingPooledBudget.parentDenominatorLower rh,
    timeTop.eventually_ge_atTop 1] with N guards floor fail allowed nums dens sml meshInfo bot many Hbig
  intro e q elo ehi pr qlo qhi
  letI : Fact q.Prime := ⟨pr⟩
  let j := mesh N
  let M := FifthIncomingNormalization.M N
  let V := internalWidth N e
  let y := FifthIncomingNormalization.y N
  let m₀ := childReference q y M V
  let D := paidError q y M V
  have jp : 0<j := (by decide : 0<2).trans_le meshInfo.1
  have jp' : 0<(j:ℝ) := Nat.cast_pos.mpr jp
  obtain ⟨yG,vG,qG,_⟩ := guards e q ehi qhi
  have Vp : 0<V := (by decide : 0<32).trans_le (bot.trans (widthRange elo ehi).1)
  have mpos : 0<m₀ := (exp_pos _).trans_le (floor e q elo ehi pr qlo qhi)
  have qp : 0<3*M/4 := pr.pos.trans_le qG
  have q4 : 4≤q := (by decide : 4≤32).trans (bot.trans qlo)
  have env := many.2.2.1
  have energy := base q y j M V jp ((by decide : 0<32).trans_le many.1) Vp yG vG qG
  have actualMean : markedMean q M (error C N e q)≤D := normalizedCells qp env energy
  have allowance := allowed e q elo ehi pr qlo qhi (j:ℝ) jp' (by linarith only [sml])
  have factor : D=failureBound q y M V*(m₀/4)^2 := by
    dsimp only [D,paidError,failureBound]
    let d := ((3*M/4:ℕ):ℝ)*envSize M*(q:ℝ)
    let s := residualPrice q y M V
    change s/d=s/(d*(m₀/4)^2)*(m₀/4)^2
    rw [←div_div s d ((m₀/4)^2),div_mul_cancel₀ _ (show ((m₀/4)^2:ℝ)≠0 by positivity)]
  have bound : D≤m₀^2*exp (-(24/25:ℝ)*H N) := by
    rw [factor]
    have a := mul_le_mul_of_nonneg_right (fail e q elo ehi pr qlo qhi) (sq_nonneg (m₀/4))
    have b : (m₀/4)^2≤m₀^2 := by nlinarith only [sq_nonneg m₀]
    exact a.trans ((mul_le_mul_of_nonneg_left b (exp_pos _).le).trans_eq (by ring))
  have jPower : (j:ℝ)^4*exp (-(24/25:ℝ)*H N)≤exp (-(95/100:ℝ)*H N) := by
    apply (log_le_log_iff (mul_pos (pow_pos jp' 4) (exp_pos _)) (exp_pos _)).mp
    rw [log_mul (pow_pos jp' 4).ne' (exp_pos _).ne',log_pow,Nat.cast_ofNat,log_exp,log_exp]
    change log (j:ℝ)≤(1/1000:ℝ)*H N at sml
    linarith only [sml,Hbig]
  have jSq : exp (-(24/25:ℝ)*H N)≤1/(j:ℝ)^2 := by
    apply (log_le_log_iff (exp_pos _) (div_pos zero_lt_one (pow_pos jp' 2))).mp
    rw [log_div one_ne_zero (pow_pos jp' 2).ne',log_one,log_pow,Nat.cast_ofNat,log_exp]
    change log (j:ℝ)≤(1/1000:ℝ)*H N at sml
    linarith only [sml,Hbig]
  have cap (Q : ℕ) (hQ : Q∈fieldPrimes M) (i k r : ℕ) (s : ZMod q) :
      (physicalCell N e q Q r i k s:ℝ)≤1048577*m₀/(j:ℝ)^2+cellError C q y j M V Q r i k s := by
    have z := countLe (C:=C) (y:=y) (j:=j) (M:=M) (V:=V) (Q:=Q) (r:=r) (i:=i) (k:=k) s
    have A := cellCap (i:=i) (k:=k) many.1 q4 pr jp hQ (nums e q elo ehi pr qlo i) (dens e q elo ehi pr k)
    have B := allowanceMono (q:=q) (j:=j) (M:=M) (V:=V) (Q:=Q) (i:=i) (k:=k) C0
    have B' : childAllowance C q M V Q≤m₀/(j:ℝ)^2 :=
      (allowance Q hQ).trans (div_le_div_of_nonneg_left mpos.le (sq_pos_of_pos jp') (by nlinarith only [sq_nonneg (j:ℝ)]))
    change (physicalCell N e q Q r i k s:ℝ)≤_ at z
    change cellReference q y j M V Q i k≤1048576*m₀/(j:ℝ)^2 at A
    exact z.trans ((add_le_add_left (add_le_add A (B.trans B')) _).trans_eq (by ring))
  have bad : markedMean q M (fun Q r s => if bad C N e q Q r s then 1 else 0)≤exp (-(95/100:ℝ)*H N) := by
    let k : ℝ := (j:ℝ)^4/m₀^2
    have kp : 0≤k := div_nonneg (pow_nonneg jp'.le _) (sq_nonneg _)
    have L := markedMono q M (fun Q r s => if bad C N e q Q r s then 1 else 0)
      (fun Q r s => k*error C N e q Q r s) (by
        intro Q _ r _ s _
        change (if bad C N e q Q r s then (1:ℝ) else 0)≤k*error C N e q Q r s
        split
        · rename_i g
          change m₀^2/(j:ℝ)^4<error C N e q Q r s at g
          have p := (div_lt_iff₀ (pow_pos jp' 4)).mp g
          dsimp only [k]
          rw [div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos mpos),one_mul]
          linarith only [p]
        · exact mul_nonneg kp (sumErrorNonneg C q y j M V Q r s))
    rw [markedScale] at L
    have cap := mul_le_mul_of_nonneg_left (actualMean.trans bound) kp
    have eq : k*(m₀^2*exp (-(24/25:ℝ)*H N))=(j:ℝ)^4*exp (-(24/25:ℝ)*H N) := by
      dsimp only [k];field_simp [mpos.ne'] <;> ring
    exact L.trans (cap.trans (eq.le.trans jPower))
  refine ⟨bad,?_,?_⟩
  · intro Q hQ r _ s _ good i hi k hk
    have Sq : (cellError C q y j M V Q r i k s)^2≤error C N e q Q r s := cellSqLeSum C s hi hk
    have t := Sq.trans (le_of_not_gt good)
    rw [show m₀^2/(j:ℝ)^4=(m₀/(j:ℝ)^2)^2 by ring] at t
    have top := (le_abs_self (cellError C q y j M V Q r i k s)).trans
      (abs_le_of_sq_le_sq t (div_nonneg mpos.le (sq_nonneg (j:ℝ))))
    have b := cap Q hQ i k r s
    linarith only [b,top,show 1048577*m₀/(j:ℝ)^2+m₀/(j:ℝ)^2=1048578*m₀/(j:ℝ)^2 by ring]
  · let F := fun Q r s => ∑i∈range j,∑k∈range j,(physicalCell N e q Q r i k s:ℝ)^2
    let K := 2*(1048577:ℝ)^2*m₀^2/(j:ℝ)^2
    have p (Q r : ℕ) (hQ : Q∈fieldPrimes M) (s : ZMod q) : F Q r s≤K+2*error C N e q Q r s := by
      let A := 1048577*m₀/(j:ℝ)^2
      have b (i k : ℕ) : (physicalCell N e q Q r i k s:ℝ)^2≤2*A^2+2*(cellError C q y j M V Q r i k s)^2 := by
        have h := cap Q hQ i k r s
        have c := pow_le_pow_left₀ (Nat.cast_nonneg _ : (0:ℝ)≤(physicalCell N e q Q r i k s:ℝ)) h 2
        nlinarith only [c,sq_nonneg (A-cellError C q y j M V Q r i k s)]
      have sup := sum_le_sum (s:=range j) (fun i _ => sum_le_sum (s:=range j) (fun k _ => b i k))
      apply sup.trans_eq
      simp only [error,sumErrors,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,←mul_sum]
      dsimp only [A,K]
      field_simp [jp'.ne']
      ring
    have L := markedMono q M F (fun Q r s => K+2*error C N e q Q r s) (fun Q hQ r _ s _ => p Q r hQ s)
    rw [markedAdd,markedScale] at L
    have cn := markedConst q M env (show 0≤K by positivity)
    have z := mul_le_mul_of_nonneg_left (actualMean.trans (bound.trans (mul_le_mul_of_nonneg_left jSq (sq_nonneg m₀))))
      (by norm_num : (0:ℝ)≤2)
    change markedMean q M F≤_
    refine L.trans ((add_le_add cn z).trans_eq ?_)
    dsimp only [K];ring

def slopeClose (N e q Q r : ℕ) (s : ZMod q) : ℝ :=
  (FifthChildSlopeGrid.pairSet (mesh N) (childBox q (y N) (M N) (internalWidth N e) Q r s)).card

theorem slopes (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) : ∃C : ℝ,0≤C ∧
    ∀ᶠ N : ℕ in atTop,∀e q : ℕ, baseBits N≤e → e≤firstBits N → (pr : q.Prime) →
    2^baseBits N≤q → q≤2^e →
    (by letI : Fact q.Prime := ⟨pr⟩
        exact markedMean q (M N) (fun Q r s => if bad C N e q Q r s then 1 else 0)≤exp (-(95/100:ℝ)*H N)) ∧
    (∀Q∈fieldPrimes (M N),∀r∈offsets (M N),∀s : ZMod q,admissible q Q r s → ¬bad C N e q Q r s →
      slopeClose N e q Q r s≤13*(1048578:ℝ)^2*(childReference q (y N) (M N) (internalWidth N e))^2/(mesh N:ℝ)) ∧
    (by letI : Fact q.Prime := ⟨pr⟩
        exact markedMean q (M N) (slopeClose N e q) ≤
          13*(2*(1048577:ℝ)^2+2)*(childReference q (y N) (M N) (internalWidth N e))^2/(mesh N:ℝ)) := by
  obtain ⟨C,C0,data⟩ := original rh grh
  refine ⟨C,C0,?_⟩
  filter_upwards [data,meshRanges,baseTop.eventually_ge_atTop 32] with N law size bot
  intro e q elo ehi pr qlo qhi
  letI : Fact q.Prime := ⟨pr⟩
  let M := FifthIncomingNormalization.M N
  let V := internalWidth N e
  let J := mesh N
  let ref := childReference q (y N) M V
  have jp : 0<J := (by decide : 0<2).trans_le size.1
  have jpos : 0<(J:ℝ) := Nat.cast_pos.mpr jp
  have vp : 0<V := (by decide : 0<32).trans_le (bot.trans (widthRange elo ehi).1)
  obtain ⟨bad,cap,moment⟩ := law e q elo ehi pr qlo qhi
  have thin (Q r : ℕ) (hQ : Q∈fieldPrimes M) (hr : r∈offsets M) (s : ZMod q) (hs : admissible q Q r s) :
      slopeClose N e q Q r s≤13*(J:ℝ)*∑i∈range J,∑k∈range J,
        (MainInternalRationalGrid.physicalCell N e q Q r i k s:ℝ)^2 := FifthChildSlopeGrid.physicalClose jp vp hQ hr s hs
  refine ⟨bad,?_,?_⟩
  · intro Q hQ r hr s hs good
    let K := 1048578*ref/(J:ℝ)^2
    have l (i k : ℕ) (hi : i∈range J) (hk : k∈range J) :
        (MainInternalRationalGrid.physicalCell N e q Q r i k s:ℝ)^2≤K^2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (cap Q hQ r hr s hs good i hi k hk) 2
    have h := sum_le_sum (s:=range J) (fun i hi => sum_le_sum (s:=range J) (fun k hk => l i k hi hk))
    have nonneg : 0≤13*(J:ℝ) := mul_nonneg (by norm_num) jpos.le
    have a := mul_le_mul_of_nonneg_left h nonneg
    apply (thin Q r hQ hr s hs).trans (a.trans_eq ?_)
    simp only [sum_const,card_range,nsmul_eq_mul,K]
    change _=13*(1048578:ℝ)^2*ref^2/(J:ℝ)
    field_simp [jpos.ne']
  · let F := fun Q r s => ∑i∈range J,∑k∈range J,(MainInternalRationalGrid.physicalCell N e q Q r i k s:ℝ)^2
    have a := FifthChildRationalGrid.markedMono q M (slopeClose N e q) (fun Q r s => 13*(J:ℝ)*F Q r s)
      (fun Q hQ r hr s hs => thin Q r hQ hr s hs)
    rw [FifthChildRationalGrid.markedScale] at a
    have b := mul_le_mul_of_nonneg_left moment (mul_nonneg (by norm_num : (0:ℝ)≤13) jpos.le)
    apply a.trans (b.trans_eq ?_)
    change 13*(J:ℝ)*((2*(1048577:ℝ)^2+2)*ref^2/(J:ℝ)^2)=13*(2*(1048577:ℝ)^2+2)*ref^2/(J:ℝ)
    field_simp [jpos.ne']

end MainInternalRationalGrid
#print axioms MainInternalRationalGrid.original
#print axioms MainInternalRationalGrid.slopes
