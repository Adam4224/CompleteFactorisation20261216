module

public import RoughDeterministicSeeds
public import CenteredFieldUniqueness
public import PhysicalPrefixRank

@[expose] public section

/-! Astra 6.2. Initialization selects the same binary polynomial and the
same supported form from the public input in every analysis of a split. -/
noncomputable section
namespace BitSeedSelection
open LateOpenedFieldColumns FifthIncomingPublic FifthIncoming
open scoped Classical

def binary (n : ℕ) : Polynomial (ZMod 2) := (PhysicalBinarySeedFast.searchFast (n+2)).getD 0

theorem found (n : ℕ) : PhysicalBinarySeed.search (n+2)=some (binary n) ∧
    (binary n).Monic ∧ (binary n).natDegree=n+2 ∧ Irreducible (binary n) := by
  obtain ⟨g,h,hm,hd,hi⟩:=PhysicalBinarySeed.search_complete (n+2) (by omega)
  simpa only [binary,PhysicalBinarySeedFast.sameSeed,h,Option.getD_some,Option.some.injEq,true_and] using
    (show g=g ∧ g.Monic ∧ g.natDegree=n+2 ∧ Irreducible g from ⟨rfl,hm,hd,hi⟩)

def seed (N n h : ℕ) (odd : Odd N) (large : 4≤h) : Seed N n h :=
  let f := found n
  ⟨binary n,f.2.1,f.2.2.2,f.2.2.1,
    RoughDeterministicSeeds.base N n h large odd (binary n) f.2.2.2 f.2.2.1⟩

theorem searchFast_seed (N n h : ℕ) (odd : Odd N) (large : 4≤h) :
    PhysicalBinarySeedFast.searchFast (n+2)=some (seed N n h odd large).binary :=
  (PhysicalBinarySeedFast.sameSeed _).trans (found n).1

theorem form (N n h Q r : ℕ) (odd : Odd N) (large : 4≤h) :
    (seed N n h odd large).base.form Q r=RoughDeterministicSeeds.form N n Q r (binary n) := rfl

theorem supported {N n h Q r : ℕ} (odd : Odd N) (large : 32≤h)
    (S : Seed N n h) (init : PhysicalBinarySeed.search (n+2)=some S.binary)
    (hq : Q∈fieldPrimes h) (hr : r∈offsets h) :
    (seed N n h odd (by omega)).base.form Q r=S.base.form Q r := by
  obtain ⟨f,hm,hi,hd,base⟩:=S
  have eq : binary n=f := Option.some.inj ((found n).1.symm.trans init)
  subst f
  apply CenteredFieldUniqueness.baseAgreement _ base large hq hr

def relabel {N n h n' h' : ℕ} (degree : n=n') (height : h=h') (value : Seed N n h) : Seed N n' h' :=
  degree ▸ height ▸ value

theorem relabel_seed {N n h n' h' : ℕ} (degree : n=n') (height : h=h') (odd : Odd N)
    (fit : 4≤h) (fit' : 4≤h') :
    relabel degree height (seed N n h odd fit)=seed N n' h' odd fit' := by
  subst n'
  subst h'
  rfl

end BitSeedSelection
end
set_option linter.hashCommand false in
#print axioms BitSeedSelection.supported

namespace BitSeedSelection.IntegerSchedule

def firstTrue (bound : ℕ) (test : ℕ→Bool) : ℕ :=
  if test 0 then 0 else PhysicalPrefixRank.seek (fun n=>if test n then 1 else 0) 0 bound.size 0 bound+1

def lastTrue (bound : ℕ) (test : ℕ→Bool) : ℕ :=
  PhysicalPrefixRank.seek (fun n=>if test n then 0 else 1) 0 bound.size 0 bound

def enoughDegree (a b N j : ℕ) : Bool :=
  decide (a^3*N.size≤b^3*(2*j+3)^3*N.size.size)

def degree (a b N : ℕ) : ℕ := 2*firstTrue N.size (enoughDegree a b N)+3

def height (N d : ℕ) : ℕ := lastTrue (N+1) (fun x=>decide (x^d≤N))

def mainDegree (N : ℕ) : ℕ := degree 83 100 N
def mainHeight (N : ℕ) : ℕ := height N (mainDegree N)

def baseDenominator (k : ℕ) : ℕ := 2^(3*k+1)
def auxiliaryDigit (k : ℕ) : ℕ :=
  lastTrue (baseDenominator k+1) (fun x=>decide (9*x^3≤8*(baseDenominator k)^3))

def auxiliaryDegree (k N : ℕ) : ℕ :=
  degree (3*auxiliaryDigit k) (2*baseDenominator k) N
def auxiliaryHeight (k N : ℕ) : ℕ := height N (auxiliaryDegree k N)

def ceilSqrt (d : ℕ) : ℕ := if d.sqrt^2=d then d.sqrt else d.sqrt+1

def mainTime (N : ℕ) : ℕ := mainDegree N*N.size.size
def mainBase (N : ℕ) : ℕ := ⌈(9614997/10000000:ℚ)*mainTime N/(83/100)⌉₊
def mainTop (N : ℕ) : ℕ := (N.size-5)/(2*((359*mainDegree N+414)/415))-1
def interiorQ : ℚ := (1+(5001/10000)/(359/415))*(83/100:ℚ)⁻¹^3+1/1000000000

def mainProposed (N e : ℕ) (theta : ℚ) : ℕ :=
  max (mainBase N) ⌈((5001/10000:ℚ)*e+(5099/10000:ℚ)*mainBase N+interiorQ*mainTime N)/theta⌉₊

def mainStep (N e : ℕ) : ℕ :=
  if ceilSqrt (mainDegree N)*mainTime N<e then mainProposed N e (61/50) else mainProposed N e (69/20)

def mainLevel (N : ℕ) : ℕ→ℕ
  | 0 => mainTop N
  | i+1 => mainProposed N (mainLevel N i) (61/50)

def mainBox (N e : ℕ) : ℕ := 2^((5001*e+5099*mainBase N+9999)/10000)

def mainTree (N : ℕ) : ℕ→ℕ→ℕ
  | 0,_ => 0
  | fuel+1,e => max (mainBox N e) (mainTree N fuel (mainStep N e))

def mainWindow (N : ℕ) (j : Fin 5) : ℕ :=
  let route := MainRoutedSchedule.route j
  max (mainBox N (mainLevel N route)) (mainTree N N.size.size (mainLevel N (route+1)))

def mainWidth (N : ℕ) : ℕ := (Finset.univ : Finset (Fin 5)).sup (mainWindow N)

open OneNorm.Auxiliary (degreeScale scale)

def auxiliaryPrintedTime (N : ℕ) : ℕ := degree degreeScale scale N*N.size.size
def auxiliaryFrame (N : ℕ) (row : AuxiliaryPrintedProfile.Row) : ℕ :=
  2^⌈AuxiliaryPrintedProfile.units row.width*auxiliaryPrintedTime N/AuxiliaryPrintedProfile.delta⌉₊

def auxiliaryFrames (N : ℕ) : List AuxiliaryPrintedProfile.Row→ℕ
  | [] => 0
  | row::tail => max (auxiliaryFrame N row) (auxiliaryFrames N tail)

def auxiliaryWidth (N : ℕ) : ℕ := auxiliaryFrames N AuxiliaryPrintedProfile.table

noncomputable section
open Real
set_option maxHeartbeats 2800000

private theorem firstTrue_eq (bound target : ℕ) (test : ℕ→Bool) (hi : target≤bound)
    (exactly : ∀i,test i=true ↔ target≤ i) : firstTrue bound test=target := by
  by_cases zero : target=0
  · have yes := (exactly 0).mpr zero.le
    simp [firstTrue,yes,zero]
  · have no : test 0=false := Bool.eq_false_iff.mpr (fun h=>zero (Nat.le_zero.mp ((exactly 0).mp h)))
    have yes := (exactly bound).mpr hi
    let count := fun i=>if test i then (1:ℕ) else 0
    have span : bound-0≤2^bound.size := by simpa only [Nat.sub_zero] using (Nat.lt_size_self bound).le
    have found := PhysicalPrefixRank.find count 0 bound.size 0 bound span
      (by simp [count,no]) (by simp [count,yes]) (Nat.zero_le _)
    let a := PhysicalPrefixRank.seek count 0 bound.size 0 bound
    have notYet : ¬ test a=true := by
      intro e
      have upperCount : count a≤0 := found.2.2.1
      simp [count,e] at upperCount
    have next : test (a+1)=true := by
      cases e : test (a+1)
      · have positiveCount : 0<count (a+1) := found.2.2.2
        simp [count,e] at positiveCount
      · rfl
    have above : a<target := lt_of_not_ge (fun h=>notYet ((exactly a).mpr h))
    have below := (exactly (a+1)).mp next
    have eq : a+1=target := by omega
    simpa only [firstTrue,no,Bool.false_eq_true,if_false,a,count] using eq

private theorem lastTrue_eq (bound target : ℕ) (test : ℕ→Bool) (hi : target<bound)
    (exactly : ∀i,test i=true ↔ i≤target) : lastTrue bound test=target := by
  let count := fun i=>if test i then (0:ℕ) else 1
  have span : bound-0≤2^bound.size := by simpa only [Nat.sub_zero] using (Nat.lt_size_self bound).le
  have no : test bound=false := Bool.eq_false_iff.mpr (fun h=>not_le_of_gt hi ((exactly bound).mp h))
  have yes := (exactly 0).mpr (Nat.zero_le _)
  have found := PhysicalPrefixRank.find count 0 bound.size 0 bound span
    (by simp [count,yes]) (by simp [count,no]) (Nat.zero_le _)
  let a := lastTrue bound test
  change _ ∧ _ ∧ count a≤0 ∧ 0<count (a+1) at found
  have below : test a=true := by
    cases e : test a
    · simp [count,e] at found
    · rfl
  have above : ¬test (a+1)=true := by
    intro e
    simp [count,e] at found
  exact Nat.le_antisymm ((exactly a).mp below) (by have h:=mt (exactly (a+1)).mpr above; omega)

theorem degree_exact (a b N : ℕ) (bpos : 0<b) (ratio : a≤2*b) (npos : 0<N) :
    degree a b N=ActualFieldDegree.degree ((a:ℝ)/b) N := by
  let δ : ℝ := (a:ℝ)/b
  have bR : 0<(b:ℝ) := Nat.cast_pos.mpr bpos
  have δ0 : 0≤δ := div_nonneg (Nat.cast_nonneg _) bR.le
  have δ2 : δ≤2 := (div_le_iff₀ bR).mpr (by exact_mod_cast ratio)
  let d := ActualFieldDegree.degree δ N
  obtain ⟨odd,d3,lower,least⟩ := ActualFieldDegree.specification δ0 npos
  obtain ⟨f,oddEq⟩ := odd
  let target := f-1
  have fd : d=2*target+3 := by change d=2*f+1 at oddEq; dsimp only [target]; omega
  let hi := 2*N.size+3
  have squared : 4≤hi*hi := Nat.mul_le_mul (by dsimp only [hi];omega : 2≤hi) (by dsimp only [hi];omega : 2≤hi)
  have cubed : 4*hi≤hi^3 := by
    simpa only [pow_succ,pow_zero,one_mul] using Nat.mul_le_mul_right hi squared
  have bitsPos : 0<N.size.size := Nat.size_pos.mpr (Nat.size_pos.mpr npos)
  have volume : 8*N.size≤hi^3*N.size.size :=
    (show 8*N.size≤4*hi by dsimp only [hi];omega).trans (cubed.trans (Nat.le_mul_of_pos_right _ bitsPos))
  have realVolume : (2:ℝ)^3*(N.size:ℝ)≤(hi:ℝ)^3*N.size.size := by
    rw [show (2:ℝ)^3=8 by norm_num]
    exact_mod_cast volume
  have paid : δ^3*(N.size:ℝ)≤(hi:ℝ)^3*N.size.size :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ δ0 δ2 3) (Nat.cast_nonneg _)).trans realVolume
  have dBound : d≤hi := least hi ⟨N.size+1,by dsimp only [hi]; omega⟩ (by dsimp only [hi];omega) paid
  have tBound : target≤N.size := by dsimp only [hi] at dBound; omega
  have exactTest (i : ℕ) : enoughDegree a b N i=true ↔ target≤ i := by
    let v := 2*i+3
    have c : a^3*N.size≤b^3*v^3*N.size.size ↔ δ^3*(N.size:ℝ)≤(v:ℝ)^3*N.size.size := by
      dsimp only [δ]
      rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (pow_pos bR 3)]
      rw [show (v:ℝ)^3*N.size.size*(b:ℝ)^3=(b:ℝ)^3*(v:ℝ)^3*N.size.size by ring]
      constructor <;> intro h <;> exact_mod_cast h
    change decide (a^3*N.size≤b^3*v^3*N.size.size)=true ↔ target≤ i
    rw [decide_eq_true_eq,c]
    constructor
    · intro enough
      have z : d≤v := least v ⟨i+1,by dsimp only [v]; omega⟩ (by dsimp only [v];omega) enough
      dsimp only [v] at z
      omega
    · intro enough
      have dv : d≤v := by dsimp only [v]; omega
      exact lower.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr dv) 3) (Nat.cast_nonneg _))
  change 2*firstTrue N.size (enoughDegree a b N)+3=d
  rw [firstTrue_eq N.size target _ tBound exactTest,fd]

theorem height_exact (N d : ℕ) (npos : 0<N) (dpos : 0<d) :
    height N d=⌊(N:ℝ)^(1/(d:ℝ))⌋₊ := by
  let w := (N:ℝ)^(1/(d:ℝ))
  have w0 : 0≤w := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have dp : (0:ℝ)<d := Nat.cast_pos.mpr dpos
  unfold height
  apply lastTrue_eq
  · have expLe : (1:ℝ)/d≤1 := (div_le_one dp).mpr (Nat.one_le_cast.mpr dpos)
    have est := Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr npos) expLe
    rw [rpow_one] at est
    exact Nat.lt_succ_of_le (Nat.cast_le.mp ((Nat.floor_le w0).trans est))
  · intro i
    rw [decide_eq_true_eq]
    constructor
    · intro h
      have hp : (i:ℝ)^d≤(N:ℝ) := by exact_mod_cast h
      have root := Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg i) _) hp (by positivity : 0≤1/(d:ℝ))
      rw [←Real.rpow_natCast,←Real.rpow_mul (Nat.cast_nonneg i),mul_one_div_cancel dp.ne',Real.rpow_one] at root
      exact (Nat.le_floor_iff w0).mpr root
    · intro h
      have small := pow_le_pow_left₀ (Nat.cast_nonneg ⌊w⌋₊) (Nat.floor_le w0) d
      dsimp only [w] at small
      rw [←Real.rpow_natCast ((N:ℝ)^_),←Real.rpow_mul (Nat.cast_nonneg N),one_div_mul_cancel dp.ne',rpow_one] at small
      exact (Nat.pow_le_pow_left h _).trans (by exact_mod_cast small)

theorem mainDegree_eq {N : ℕ} (pos : 0<N) : mainDegree N=FifthWindowCase.mainDegree N :=
  degree_exact 83 100 N (by decide) (by decide) pos

theorem mainHeight_eq {N : ℕ} (pos : 0<N) : mainHeight N=FifthIncomingNormalization.M N := by
  unfold mainHeight
  rw [mainDegree_eq pos]
  have dp : 0<FifthWindowCase.mainDegree N := (by decide : 0<3).trans_le (ActualFieldDegree.rounding _).2.1
  exact height_exact N _ pos dp

private theorem auxiliaryBase_lt (k : ℕ) : LateAuxiliarySchedule.baseDigit k<baseDenominator k := by
  apply lt_of_not_ge
  intro h
  have impossible := (LateAuxiliarySchedule.integerBase k (baseDenominator k)).mp h
  have positive : 0<(baseDenominator k)^3 := Nat.pow_pos (Nat.pow_pos (by decide))
  change 9*(baseDenominator k)^3≤8*(baseDenominator k)^3 at impossible
  omega

private theorem auxiliaryDigit_eq (k : ℕ) : auxiliaryDigit k=LateAuxiliarySchedule.baseDigit k := by
  unfold auxiliaryDigit
  apply lastTrue_eq _ _ _ ((auxiliaryBase_lt k).trans (Nat.lt_succ_self _))
  intro i
  rw [decide_eq_true_eq]
  exact (LateAuxiliarySchedule.integerBase k i).symm

theorem auxiliaryDegree_eq {k N : ℕ} (pos : 0<N) :
    auxiliaryDegree k N=LateAuxiliarySchedule.fieldDegree k N := by
  have denom : 0<baseDenominator k := Nat.pow_pos (by decide)
  have den : (0:ℝ)<baseDenominator k := Nat.cast_pos.mpr denom
  have ratio : ((3*auxiliaryDigit k:ℕ):ℝ)/((2*baseDenominator k:ℕ):ℝ)=
      LateAuxiliarySchedule.du k := by
    unfold LateAuxiliarySchedule.du LateAuxiliarySchedule.base
    rw [auxiliaryDigit_eq]
    change ((3*LateAuxiliarySchedule.baseDigit k:ℕ):ℝ)/((2*baseDenominator k:ℕ):ℝ)=
      3*((LateAuxiliarySchedule.baseDigit k:ℝ)/baseDenominator k)/2
    push_cast
    field_simp [den.ne']
  have digit : auxiliaryDigit k<baseDenominator k := (auxiliaryDigit_eq k).trans_lt (auxiliaryBase_lt k)
  have bounds : 3*auxiliaryDigit k≤2*(2*baseDenominator k) := by omega
  unfold auxiliaryDegree
  rw [degree_exact _ _ _ (by omega) bounds pos,ratio]
  rfl

theorem auxiliaryHeight_eq {k N : ℕ} (pos : 0<N) :
    auxiliaryHeight k N=LateAuxiliarySchedule.fieldHeight k N := by
  unfold auxiliaryHeight
  rw [auxiliaryDegree_eq pos]
  have dp : 0<LateAuxiliarySchedule.fieldDegree k N := (by decide : 0<3).trans_le (ActualFieldDegree.rounding _).2.1
  exact height_exact N _ pos dp

theorem ceilSqrt_eq (n : ℕ) : ceilSqrt n=⌈Real.sqrt (n:ℝ)⌉₊ := by
  let r := n.sqrt
  have high : Real.sqrt (n:ℝ)<((r+1:ℕ):ℝ) := by
    apply (Real.sqrt_lt (by positivity) (by positivity)).mpr
    exact_mod_cast Nat.lt_succ_sqrt' n
  change (if r^2=n then r else r+1)=_
  split
  next eq =>
    have e : Real.sqrt (n:ℝ)=(r:ℝ) := by
      rw [←(show (r:ℝ)^2=(n:ℝ) by exact_mod_cast eq),Real.sqrt_sq (by positivity)]
    rw [e,Nat.ceil_natCast]
  next ne =>
    symm
    apply (Nat.ceil_eq_iff (by omega : r+1≠0)).mpr
    rw [Nat.add_sub_cancel]
    refine ⟨?_,high.le⟩
    have rl : r^2<n := lt_of_le_of_ne (Nat.sqrt_le' n) ne
    exact (Real.lt_sqrt (by positivity)).mpr (by exact_mod_cast rl)

private theorem ceilCast (x : ℚ) : ⌈(x:ℝ)⌉₊=⌈x⌉₊ := by
  apply le_antisymm
  · exact Nat.ceil_le.mpr (by exact_mod_cast (Nat.le_ceil x))
  · exact Nat.ceil_le.mpr (by exact_mod_cast (Nat.le_ceil (x:ℝ)))

private theorem mainTime_eq {N : ℕ} (pos : 0<N) : mainTime N=FifthWindowCase.timeBits N := by
  rw [mainTime,mainDegree_eq pos]; rfl

private theorem mainBase_eq {N : ℕ} (pos : 0<N) : mainBase N=FifthWindowCase.baseBits N := by
  unfold mainBase FifthWindowCase.baseBits
  rw [←ceilCast,mainTime_eq pos]
  push_cast; norm_num

private theorem interior_eq : (interiorQ:ℝ)=FifthWindowCase.interior := by
  norm_num [interiorQ,FifthWindowCase.interior]

private theorem mainProposed_eq {N : ℕ} (pos : 0<N) (e : ℕ) (theta : ℚ) :
    mainProposed N e theta=ShortDescent.proposed N e (theta:ℝ) := by
  unfold mainProposed ShortDescent.proposed
  rw [mainBase_eq pos,mainTime_eq pos,←ceilCast]
  push_cast; rw [interior_eq]

private theorem mainStep_eq {N : ℕ} (pos : 0<N) (e : ℕ) : mainStep N e=MainActualDescentDepth.step N e := by
  unfold mainStep MainActualDescentDepth.step MainInternalPhysicalEndpoint.next OriginalMainRootedResidual.printedTheta
  rw [ceilSqrt_eq,mainDegree_eq pos,mainTime_eq pos]
  split <;> rename_i band <;> simp only [band,if_true,if_false,mainProposed_eq pos,Rat.cast_div,Rat.cast_ofNat]

private theorem mainLevel_eq {N : ℕ} (pos : 0<N) (i : ℕ) : mainLevel N i=MainRoutedSchedule.levelBits N i := by
  induction i with
  | zero => simp only [mainLevel,MainRoutedSchedule.levelBits,mainTop,FifthWindowCase.topBits,FifthWindowCase.kTop,mainDegree_eq pos]
  | succ i ih =>
    simpa only [mainLevel,MainRoutedSchedule.levelBits,ih,FifthHighBoxes.nextBits,Rat.cast_div,Rat.cast_ofNat]
      using mainProposed_eq pos (MainRoutedSchedule.levelBits N i) (61/50)

private theorem mainBox_eq {N : ℕ} (pos : 0<N) (e : ℕ) : mainBox N e=FifthHighBoxes.width N e := by
  simp only [mainBox,FifthHighBoxes.width,FifthWindowCase.boxBits,mainBase_eq pos]

private theorem mainTree_eq {N : ℕ} (pos : 0<N) (fuel e : ℕ) : mainTree N fuel e=NativeReturnedBox.treeWidth N fuel e := by
  induction fuel generalizing e with
  | zero => rfl
  | succ fuel ih =>
    simp only [mainTree,NativeReturnedBox.treeWidth,ih,mainStep_eq pos,mainBox_eq pos,MainInternalRational.internalWidth]

theorem mainWidth_eq {N : ℕ} (pos : 0<N) : mainWidth N=NativeReturnedBox.mainWidth N := by
  unfold mainWidth NativeReturnedBox.mainWidth
  apply congrArg (fun f : Fin 5→ℕ=>(Finset.univ : Finset (Fin 5)).sup f)
  funext j
  simp only [mainWindow,NativeReturnedBox.windowWidth,MainRoutedSchedule.sourceWidth,RoutedExecutedChildren.start,
    mainTree_eq pos,mainBox_eq pos,mainLevel_eq pos]

private theorem auxiliaryFrame_eq {N : ℕ} (pos : 0<N) (row : AuxiliaryPrintedProfile.Row) :
    auxiliaryFrame N row=AuxiliaryExecutedFrame.width row N := by
  have exactDegree : degree degreeScale scale N=ActualFieldDegree.degree AuxiliaryPrintedProfile.d N := by
    rw [degree_exact degreeScale scale N (by norm_num [scale]) (by norm_num [degreeScale,scale]) pos]
    norm_num [AuxiliaryPrintedProfile.d,AuxiliaryPrintedProfile.delta,AuxiliaryPrintedProfile.units]
  unfold auxiliaryFrame auxiliaryPrintedTime AuxiliaryExecutedFrame.width AuxiliaryPrintedScales.alphabet
    AuxiliaryPrintedScales.bits AuxiliaryPrintedScales.time
  rw [exactDegree,←ceilCast]
  push_cast; rfl

theorem auxiliaryWidth_eq {N : ℕ} (pos : 0<N) : auxiliaryWidth N=NativeAuxiliaryBox.sourceWidth N := by
  have same (rows : List AuxiliaryPrintedProfile.Row) : auxiliaryFrames N rows=NativeAuxiliaryBox.assumedWidth N rows := by
    induction rows with
    | nil => rfl
    | cons row rows ih => simp only [auxiliaryFrames,NativeAuxiliaryBox.assumedWidth,auxiliaryFrame_eq pos,ih]
  rw [auxiliaryWidth,same,NativeAuxiliaryBox.sourceWidth]
  congr 1

end
end BitSeedSelection.IntegerSchedule

set_option linter.hashCommand false in
#print axioms BitSeedSelection.IntegerSchedule.mainHeight_eq
set_option linter.hashCommand false in
#print axioms BitSeedSelection.IntegerSchedule.auxiliaryHeight_eq
set_option linter.hashCommand false in
#print axioms BitSeedSelection.IntegerSchedule.mainWidth_eq
set_option linter.hashCommand false in
#print axioms BitSeedSelection.IntegerSchedule.auxiliaryWidth_eq
