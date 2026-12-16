module

public import FifthPrintedRawQuota
public import FifthCleanOctaves
public import Quotas

@[expose] public section

/-! Astra 6.2. The three stopped source counters, with an absorbing proper
factor or a verified immediate-child candidate counted as a win. -/
noncomputable section
namespace FifthPrintedStoppedSource
open Finset Filter Real Quotas CommonField FifthWindowCase FifthOwnRawSearch
open FifthIncoming FifthOwnRationalPopulation FifthOwnFieldCount IntegerInputScales
open scoped Classical BigOperators Topology
set_option maxRecDepth 6500
set_option maxHeartbeats 1400000

/-- A factor flag is reserved for a verified proper divisor of the global
input. A split that is only used inside a numerical factor list is not a flag. -/
structure Trial where
  factor : Bool
  invoked : Bool
  verified : Bool
  reachesBoundary : Bool
  earlierCompletion : Bool

def Trial.win (o : Trial) : Bool :=
  o.factor || (o.verified && (o.reachesBoundary || o.earlierCompletion))

def Trial.invocationMark (o : Trial) : Bool := o.factor || o.invoked
def Trial.candidateMark (o : Trial) : Bool := o.factor || o.verified

def stream (mark : Trial→Bool) (o : Trial) : Quotas.Outcome :=
  if o.win then .win else if mark o then .miss else .skip

/-- Counts unsuccessful stopped runs, with all remaining raw blocks
included in the count after an earlier stop. A win is tested before
testing the counters exhausted by that same trial. -/
def stoppedFailures (coins : List U) (trial : History→U→Trial) (step : History→U→History) :
    ℕ→ℕ→ℕ→History→ℕ
  | 0, _, _, _ => 1
  | t+1, 0, _, _ => coins.length^(t+1)
  | t+1, _+1, 0, _ => coins.length^(t+1)
  | t+1, a+1, c+1, h => CommonField.mass coins (fun u =>
      let o := trial h u
      if o.win then 0 else stoppedFailures coins trial step t
        (a+1-CommonField.flag o.invocationMark) (c+1-CommonField.flag o.candidateMark) (step h u))

theorem stoppedUnion (coins : List U) (trial : History→U→Trial) (step : History→U→History) :
    ∀t a c h, stoppedFailures coins trial step t a c h ≤
      Quotas.exhausted coins (fun x u => stream Trial.candidateMark (trial x u)) step t c h +
      Quotas.exhausted coins (fun x u => stream Trial.invocationMark (trial x u)) step t a h +
      Quotas.shortage coins (fun x u => (trial x u).candidateMark) step t c h := by
  intro t
  induction t with
  | zero =>
    intro a c h
    cases c <;> simp [stoppedFailures,Quotas.exhausted,Quotas.shortage]
  | succ t ih =>
    intro a c h
    cases a with
    | zero =>
      cases c <;> simp [stoppedFailures,Quotas.exhausted,Quotas.shortage]
      all_goals omega
    | succ a =>
      cases c with
      | zero => simp [stoppedFailures,Quotas.exhausted,Quotas.shortage]
      | succ c =>
        simp only [stoppedFailures,Quotas.exhausted,Quotas.shortage]
        rw [←CommonField.addMass,←CommonField.addMass]
        apply CommonField.mono
        intro u _
        by_cases w : (trial h u).win=true
        · simp [stream,w]
        by_cases ha : (trial h u).invocationMark=true <;>
          by_cases hc : (trial h u).candidateMark=true <;>
          simpa only [stream,w,ha,hc,CommonField.flag,Bool.false_eq_true,if_true,if_false,Nat.add_sub_cancel,Nat.sub_zero]
            using ih ((a+1)-CommonField.flag (trial h u).invocationMark)
              ((c+1)-CommonField.flag (trial h u).candidateMark) (step h u)

def algebraicInverse (reserve : ℚ) (N : ℕ) : ℕ :=
  2^⌈(FifthPrintedRawQuota.theta/3+reserve)*(timeBits N:ℚ)⌉₊

def rawInverse (reserve : ℚ) (N : ℕ) : ℕ :=
  2^⌈FifthPrintedRawQuota.high reserve*(timeBits N:ℚ)⌉₊

theorem counselBits (N : ℕ) :
    64*2^N.size*(N.size+1)≤2^FifthPrintedRawQuota.repeats N := by
  unfold FifthPrintedRawQuota.repeats
  by_contra! fail
  exact (Nat.lt_irrefl _ ((Nat.lt_size).mpr fail.le))

/-- The actual three stopping thresholds in Appendix C. The marked and
raw tails may use the same padded tape, so no independence of counters is
required. -/
def rawFromInverse (b N : ℕ) := 4096*(128*FifthPrintedRawQuota.repeats N+FifthPrintedRawQuota.repeats N)*b

theorem pricedOdds (coins : List U) (trial : History→U→Trial) (step : History→U→History)
    (N : ℕ) (invAlg invRaw : ℕ) (apos0 : 0< invAlg) (bpos0 : 0< invRaw) (h : History)
    (candidate : ∀x,CommonField.mass coins
      (fun u => Quotas.rate 31 (stream Trial.candidateMark (trial x u)))≤31*coins.length)
    (invocation : ∀x,CommonField.mass coins
      (fun u => Quotas.rate (8*invAlg-1) (stream Trial.invocationMark (trial x u)))≤
        (8*invAlg-1)*coins.length)
    (raw : ∀x,coins.length≤(512*invRaw)*CommonField.mass coins
      (fun u => CommonField.flag (trial x u).candidateMark)) :
    16*2^N.size*(N.size+1)*stoppedFailures coins trial step (rawFromInverse invRaw N)
      (4096*invAlg*FifthPrintedRawQuota.repeats N) (128*FifthPrintedRawQuota.repeats N) h
      ≤coins.length^(rawFromInverse invRaw N) := by
  let L := FifthPrintedRawQuota.repeats N
  let a := invAlg
  let b := invRaw
  let R := rawFromInverse invRaw N
  let c := fun x u => stream Trial.candidateMark (trial x u)
  let i := fun x u => stream Trial.invocationMark (trial x u)
  let z := fun x u => (trial x u).candidateMark
  have hs := Quotas.quotaSizes a b L
  have ai : 8*a-1+1=8*a := by omega
  have araw : 2*(512*b)*(4*(128*L+L))=R :=
    hs.2.2.trans (by dsimp only [R,rawFromInverse,b]; ac_rfl)
  have cB := Quotas.manyMarks coins c step 31 R (4*L) h candidate
  have iB := Quotas.manyMarks coins i step (8*a-1) R (512*L) h invocation
  have rB := Quotas.rawBlocks coins z step (512*b) (4*(128*L+L)) (128*L) h (by omega) raw
  rw [show 31+1=32 by decide,hs.1] at cB
  rw [ai,hs.2.1] at iB
  rw [araw] at rB
  have all := Quotas.quotaUnion (2^N.size) (N.size+1) L _ _ _ _ (counselBits N) cB iB rB
  exact (Nat.mul_le_mul_left (16*2^N.size*(N.size+1))
    (stoppedUnion coins trial step R (4096*a*L) (128*L) h)).trans all

theorem fromOdds (coins : List U) (trial : History→U→Trial) (step : History→U→History)
    (N : ℕ) (reserve : ℚ) (h : History)
    (candidate : ∀x,CommonField.mass coins
      (fun u => Quotas.rate 31 (stream Trial.candidateMark (trial x u)))≤31*coins.length)
    (invocation : ∀x,CommonField.mass coins
      (fun u => Quotas.rate (8*algebraicInverse reserve N-1) (stream Trial.invocationMark (trial x u)))≤
        (8*algebraicInverse reserve N-1)*coins.length)
    (raw : ∀x,coins.length≤(512*rawInverse reserve N)*CommonField.mass coins
      (fun u => CommonField.flag (trial x u).candidateMark)) :
    16*2^N.size*(N.size+1)*stoppedFailures coins trial step (FifthPrintedRawQuota.rawCap reserve N)
      (4096*algebraicInverse reserve N*FifthPrintedRawQuota.repeats N) (128*FifthPrintedRawQuota.repeats N) h
      ≤coins.length^(FifthPrintedRawQuota.rawCap reserve N) := by
  exact pricedOdds coins trial step N (algebraicInverse reserve N) (rawInverse reserve N)
    (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)) h candidate invocation raw

abbrev Point := ℕ×ℕ
abbrev Block (D : Finset Point) (G : Type*) := Fin (rankSpace D.card) × G

def blocks (D : Finset Point) (G : Type*) [Fintype G] : List (Block D G) :=
  (univ : Finset (Block D G)).toList

private theorem massList {α : Type*} (l : List α) (f : α→ℕ) :
    CommonField.mass l f=(l.map f).sum := by
  induction l <;> simp [CommonField.mass, *]

private theorem massCard {α : Type*} [Fintype α] (f : α→Bool) :
    CommonField.mass (univ : Finset α).toList (fun x => CommonField.flag (f x))=
      (univ.filter (fun x => f x=true)).card := by
  rw [massList,Finset.sum_map_toList]
  simp only [CommonField.flag,Finset.card_filter]

def support (D S : Finset Point) (G : Type*) [Fintype G] : Finset (Block D G) :=
  rankHit D S ×ˢ univ

private theorem supportCard {D S : Finset Point} (G : Type*) [Fintype G] (h : S⊆D) :
    (support D S G).card=S.card*Fintype.card G := by
  rw [support,card_product,rankHitCard h,card_univ]

private theorem rankMono {D A B : Finset Point} (h : A⊆B) : rankHit D A⊆rankHit D B := by
  intro k hk
  obtain ⟨_,v,hv,eq⟩ := mem_filter.mp hk
  exact mem_filter.mpr ⟨mem_univ _,v,h hv,eq⟩

private theorem supportMono {D A B : Finset Point} {G : Type*} [Fintype G]
    (h : A⊆B) : support D A G⊆support D B G :=
  product_subset_product (rankMono h) (subset_refl _)

private theorem blockCard (D : Finset Point) (G : Type*) [Fintype G] :
    (blocks D G).length=rankSpace D.card*Fintype.card G := by
  simp [blocks,Fintype.card_prod]

/-- A conditional gate law at a fresh raw rank. The two exceptional
sets refer to failure of the rational gate or the subsequently reached
algebraic gate. Their sizes are charged separately on this same block. -/
structure Gates (D R Z C : Finset Point) {G : Type*} [Fintype G]
    (trial : History→Block D G→Trial) : Prop where
  invoked : ∀h k g,(trial h (k,g)).invoked=true → k∈rankHit D R
  verified : ∀h k g,(trial h (k,g)).verified=true → k∈rankHit D Z
  inOrder : ∀h k g,(trial h (k,g)).verified=true → (trial h (k,g)).invoked=true
  recognition : ∀h k,k∈rankHit D C →
    ∃ badR badA : Finset G,16*badR.card≤Fintype.card G ∧ 16*badA.card≤Fintype.card G ∧
      ∀g,g∉badR → g∉badA → (trial h (k,g)).win=true

private theorem halfAtRank {D R Z C : Finset Point} {G : Type*} [Fintype G]
    {trial : History→Block D G→Trial} (law : Gates D R Z C trial)
    (h : History) (k : Fin (rankSpace D.card)) (hk : k∈rankHit D C) :
    Fintype.card G ≤ 2*((univ : Finset G).filter (fun g => (trial h (k,g)).win=true)).card := by
  obtain ⟨r,a,hr,ha,win⟩ := law.recognition h k hk
  let W := (univ : Finset G).filter (fun g => (trial h (k,g)).win=true)
  have sub : (univ : Finset G) ⊆ W∪r∪a := by
    intro g _
    by_cases gr : g∈r
    · exact mem_union_left _ (mem_union_right _ gr)
    by_cases ga : g∈a
    · exact mem_union_right _ ga
    exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,win g gr ga⟩))
  have t := (card_le_card sub).trans (card_union_le _ _)
  have u := card_union_le W r
  rw [card_univ] at t
  change Fintype.card G≤2*W.card
  omega

/-- The three counters need only a half-win bound on clean ranks. For a
depth-first request this win includes a committed descendant word. -/
structure RankWins (D R Z C : Finset Point) {G : Type*} [Fintype G]
    (trial : History→Block D G→Trial) : Prop where
  invoked : ∀h k g,(trial h (k,g)).invoked=true → k∈rankHit D R
  verified : ∀h k g,(trial h (k,g)).verified=true → k∈rankHit D Z
  inOrder : ∀h k g,(trial h (k,g)).verified=true → (trial h (k,g)).invoked=true
  half : ∀h k,k∈rankHit D C →
    Fintype.card G ≤ 2*((univ : Finset G).filter (fun g => (trial h (k,g)).win=true)).card

theorem Gates.rankWins {D R Z C : Finset Point} {G : Type*} [Fintype G]
    {trial : History→Block D G→Trial} (law : Gates D R Z C trial) : RankWins D R Z C trial :=
  ⟨law.invoked,law.verified,law.inOrder,halfAtRank law⟩

private theorem halfInClean {D R Z C : Finset Point} {G : Type*} [Fintype G]
    {trial : History→Block D G→Trial} (law : RankWins D R Z C trial) (C_D : C⊆D)
    (h : History) :
    C.card*Fintype.card G ≤
      2*((support D C G).filter (fun x => (trial h x).win=true)).card := by
  let S := rankHit D C
  have eq : ((support D C G).filter (fun x => (trial h x).win=true)).card =
      ∑k∈S,((univ : Finset G).filter (fun g => (trial h (k,g)).win=true)).card := by
    simp only [S,support,Finset.card_filter,Finset.sum_product]
  rw [eq,mul_sum,←rankHitCard C_D]
  change S.card*Fintype.card G≤_
  rw [show S.card*Fintype.card G=∑_k∈S,Fintype.card G by simp]
  exact sum_le_sum (fun k hk => law.half h k hk)

private theorem oddsFromMarks {α : Type*} (coins : List α) (f : α→Trial) (mark : Trial→Bool)
    (k : ℕ) (kp : 0<k) (winMark : ∀x,(f x).win=true → mark (f x)=true)
    (rate : CommonField.mass coins (fun x => CommonField.flag (mark (f x)))≤
      k*CommonField.mass coins (fun x => CommonField.flag (f x).win)) :
    CommonField.mass coins (fun x => Quotas.rate (k-1) (stream mark (f x)))≤(k-1)*coins.length := by
  have one (x : α) : Quotas.rate (k-1) (stream mark (f x))+
      k*CommonField.flag (f x).win=(k-1)+CommonField.flag (mark (f x)) := by
    cases h : (f x).win with
    | false => cases m : mark (f x) <;> simp [stream,h,m,Quotas.rate,CommonField.flag]
    | true => simp [stream,h,winMark x h,Quotas.rate,CommonField.flag]; omega
  have eq := congrArg (CommonField.mass coins) (funext one)
  simp only [CommonField.addMass,CommonField.scale,CommonField.constMass] at eq
  rw [Nat.mul_comm coins.length (k-1)] at eq
  omega

private theorem markedOdds {D R Z C E : Finset Point} {G : Type*} [Fintype G]
    {trial : History→Block D G→Trial} (law : RankWins D R Z C trial)
    (C_E : C⊆E) (E_D : E⊆D) (mark : Trial→Bool) (h : History) (k : ℕ) (kp : 0<k)
    (covered : ∀x,mark (trial h x)=true → (trial h x).factor=true ∨ x∈support D E G)
    (winsMarked : ∀x,(trial h x).win=true → mark (trial h x)=true)
    (density : E.card≤k*C.card) :
    CommonField.mass (blocks D G) (fun x => Quotas.rate (2*k-1) (stream mark (trial h x)))≤
      (2*k-1)*(blocks D G).length := by
  let M := (univ : Finset (Block D G)).filter (fun x => mark (trial h x)=true)
  let W := (univ : Finset (Block D G)).filter (fun x => (trial h x).win=true)
  let A := (univ : Finset (Block D G)).filter (fun x => (trial h x).factor=true ∧ x∉support D E G)
  let CW := (support D C G).filter (fun x => (trial h x).win=true)
  have upper : M.card≤E.card*Fintype.card G+A.card := by
    have sub : M⊆support D E G∪A := by
      intro x hx
      rcases covered x (mem_filter.mp hx).2 with factor|eligible
      · by_cases within : x∈support D E G
        · exact mem_union_left _ within
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,factor,within⟩)
      · exact mem_union_left _ eligible
    exact (card_le_card sub).trans (by simpa only [supportCard G E_D] using card_union_le (support D E G) A)
  have disj : Disjoint CW A := by
    apply Finset.disjoint_left.mpr
    intro x hc ha
    exact (mem_filter.mp ha).2.2 (supportMono C_E (mem_filter.mp hc).1)
  have sub : CW∪A⊆W := by
    intro x hx
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rcases mem_union.mp hx with clean|factor
    · exact (mem_filter.mp clean).2
    · simp [Trial.win,(mem_filter.mp factor).2.1]
  have two := halfInClean law (C_E.trans E_D) h
  change C.card*Fintype.card G≤2*CW.card at two
  have both := card_le_card sub
  rw [card_union_of_disjoint disj] at both
  have lower : C.card*Fintype.card G+2*A.card≤2*W.card := by omega
  have den : E.card*Fintype.card G≤k*(C.card*Fintype.card G) := by
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (Fintype.card G) density
  have ods := Quotas.opportunityOdds k (C.card*Fintype.card G) (E.card*Fintype.card G)
    A.card M.card W.card kp den upper lower
  apply oddsFromMarks (blocks D G) (trial h) mark (2*k) (by omega) winsMarked
  unfold blocks
  rw [massCard,massCard]
  exact ods

private theorem rawOdds {D R Z C : Finset Point} {G : Type*} [Fintype G]
    {trial : History→Block D G→Trial} (law : RankWins D R Z C trial)
    (C_D : C⊆D) (h : History) (b : ℕ) (density : rankSpace D.card≤256*b*C.card)
    (winsMarked : ∀x,(trial h x).win=true → (trial h x).candidateMark=true) :
    (blocks D G).length≤(512*b)*CommonField.mass (blocks D G)
      (fun x => CommonField.flag (trial h x).candidateMark) := by
  have half := halfInClean law C_D h
  have size : ((support D C G).filter (fun x => (trial h x).win=true)).card≤
      ((univ : Finset (Block D G)).filter (fun x => (trial h x).candidateMark=true)).card := by
    apply card_le_card
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _,winsMarked x (mem_filter.mp hx).2⟩
  rw [blockCard,blocks,massCard]
  calc
    _ ≤ (256*b*C.card)*Fintype.card G := Nat.mul_le_mul_right _ density
    _ = (256*b)*(C.card*Fintype.card G) := by ac_rfl
    _ ≤ (256*b)*(2*((support D C G).filter (fun x => (trial h x).win=true)).card) :=
      Nat.mul_le_mul_left _ half
    _ = (512*b)*((support D C G).filter (fun x => (trial h x).win=true)).card := by
      rw [←Nat.mul_assoc,Nat.mul_comm (256*b) 2,←Nat.mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_left _ size

private theorem marksOnWin (o : Trial) (order : o.verified=true → o.invoked=true)
    (win : o.win=true) : o.candidateMark=true ∧ o.invocationMark=true := by
  cases factor : o.factor with
  | true => simp [Trial.candidateMark,Trial.invocationMark,factor]
  | false =>
    have verified : o.verified=true := by
      have both : o.verified=true ∧ (o.reachesBoundary || o.earlierCompletion)=true := by
        simpa [Trial.win,factor] using win
      exact both.1
    simp [Trial.candidateMark,Trial.invocationMark,factor,verified,order verified]

theorem pricedCompletedRanks {D R Z C : Finset Point} {G : Type*} [Fintype G]
    {trial : History→Block D G→Trial} (law : RankWins D R Z C trial)
    (R_D : R⊆D) (Z_R : Z⊆R) (C_Z : C⊆Z)
    (step : History→Block D G→History) (N : ℕ) (invAlg invRaw : ℕ) (apos0 : 0< invAlg) (bpos0 : 0< invRaw) (h : History)
    (algebraicPrice : R.card≤4*invAlg*C.card)
    (candidatePrice : Z.card≤16*C.card)
    (rawPrice : rankSpace D.card≤256*invRaw*C.card) :
    16*2^N.size*(N.size+1)*stoppedFailures (blocks D G) trial step
      (rawFromInverse invRaw N)
      (4096*invAlg*FifthPrintedRawQuota.repeats N)
      (128*FifthPrintedRawQuota.repeats N) h
      ≤(blocks D G).length^(rawFromInverse invRaw N) := by
  have wins (h : History) (x : Block D G) (w : (trial h x).win=true) :
      (trial h x).candidateMark=true ∧ (trial h x).invocationMark=true :=
    marksOnWin _ (law.inOrder h x.1 x.2) w
  have Apos : 0<4*invAlg := Nat.mul_pos (by decide) apos0
  have candidate (h : History) :
      CommonField.mass (blocks D G) (fun x => Quotas.rate 31 (stream Trial.candidateMark (trial h x)))≤
        31*(blocks D G).length := by
    apply markedOdds law C_Z (Z_R.trans R_D) Trial.candidateMark h 16 (by decide) _ (fun x w => (wins h x w).1) candidatePrice
    intro x mark
    cases factor : (trial h x).factor with
    | true => exact Or.inl rfl
    | false =>
      have verified : (trial h x).verified=true := by simpa [Trial.candidateMark,factor] using mark
      exact Or.inr (mem_product.mpr ⟨law.verified h x.1 x.2 verified,mem_univ _⟩)
  have invocation (h : History) :
      CommonField.mass (blocks D G)
          (fun x => Quotas.rate (8*invAlg-1) (stream Trial.invocationMark (trial h x)))≤
        (8*invAlg-1)*(blocks D G).length := by
    rw [show 8*invAlg=2*(4*invAlg) by ring]
    apply markedOdds law (C_Z.trans Z_R) R_D Trial.invocationMark h _ Apos _ (fun x w => (wins h x w).2) algebraicPrice
    intro x mark
    cases factor : (trial h x).factor with
    | true => exact Or.inl rfl
    | false =>
      have invoked : (trial h x).invoked=true := by simpa [Trial.invocationMark,factor] using mark
      exact Or.inr (mem_product.mpr ⟨law.invoked h x.1 x.2 invoked,mem_univ _⟩)
  exact pricedOdds _ trial step N invAlg invRaw apos0 bpos0 h candidate invocation
    (fun x => rawOdds law (C_Z.trans (Z_R.trans R_D)) x _ rawPrice (fun u w => (wins x u w).1))

theorem pricedRanks {D R Z C : Finset Point} {G : Type*} [Fintype G]
    {trial : History→Block D G→Trial} (law : Gates D R Z C trial)
    (R_D : R⊆D) (Z_R : Z⊆R) (C_Z : C⊆Z)
    (step : History→Block D G→History) (N : ℕ) (invAlg invRaw : ℕ) (apos0 : 0< invAlg) (bpos0 : 0< invRaw) (h : History)
    (algebraicPrice : R.card≤4*invAlg*C.card)
    (candidatePrice : Z.card≤16*C.card)
    (rawPrice : rankSpace D.card≤256*invRaw*C.card) :
    16*2^N.size*(N.size+1)*stoppedFailures (blocks D G) trial step
      (rawFromInverse invRaw N)
      (4096*invAlg*FifthPrintedRawQuota.repeats N)
      (128*FifthPrintedRawQuota.repeats N) h
      ≤(blocks D G).length^(rawFromInverse invRaw N) :=
  pricedCompletedRanks law.rankWins R_D Z_R C_Z step N invAlg invRaw apos0 bpos0 h
    algebraicPrice candidatePrice rawPrice

theorem withRanks {D R Z C : Finset Point} {G : Type*} [Fintype G]
    {trial : History→Block D G→Trial} (law : Gates D R Z C trial)
    (R_D : R⊆D) (Z_R : Z⊆R) (C_Z : C⊆Z)
    (step : History→Block D G→History) (N : ℕ) (reserve : ℚ) (h : History)
    (algebraicPrice : R.card≤4*algebraicInverse reserve N*C.card)
    (candidatePrice : Z.card≤16*C.card)
    (rawPrice : rankSpace D.card≤256*rawInverse reserve N*C.card) :
    16*2^N.size*(N.size+1)*stoppedFailures (blocks D G) trial step
      (FifthPrintedRawQuota.rawCap reserve N)
      (4096*algebraicInverse reserve N*FifthPrintedRawQuota.repeats N)
      (128*FifthPrintedRawQuota.repeats N) h
      ≤(blocks D G).length^(FifthPrintedRawQuota.rawCap reserve N) := by
  exact pricedRanks law R_D Z_R C_Z step N (algebraicInverse reserve N) (rawInverse reserve N)
    (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)) h algebraicPrice candidatePrice rawPrice

private theorem inverseFromTime (b : ℚ) (b0 : 0<b) (c : ℝ) (room : c<(83/100:ℝ)*(b:ℝ)) :
    ∀ᶠ N : ℕ in atTop, exp (c*H N)≤((2^⌈b*(timeBits N:ℚ)⌉₊:ℕ):ℝ) := by
  have bp : 0<(b:ℝ) := by exact_mod_cast b0
  have cb : c/(b:ℝ)<83/100 := (div_lt_iff₀ bp).mpr room
  have scale := (ActualFieldDegree.scale (by norm_num : (0:ℝ)<83/100)).2.eventually (lt_mem_nhds cb)
  filter_upwards [scale,timeTop.eventually_ge_atTop 1] with N scale time
  have H0 : 0<H N := by linarith only [time]
  have one : c/(b:ℝ)<((timeBits N:ℝ)*log 2)/H N := by simpa [timeBits,mainDegree] using scale
  have time' := mul_le_mul_of_nonneg_right ((lt_div_iff₀ H0).mp one).le bp.le
  rw [mul_right_comm (c/(b:ℝ)) _ (b:ℝ),div_mul_cancel₀ _ bp.ne'] at time'
  have ceilQ := Nat.le_ceil (b*(timeBits N:ℚ))
  have ceilR : (b:ℝ)*(timeBits N:ℝ)≤(⌈b*(timeBits N:ℚ)⌉₊:ℝ) := by exact_mod_cast ceilQ
  rw [Nat.cast_pow,Nat.cast_ofNat,←exp_log (by norm_num : (0:ℝ)<2),←exp_nat_mul]
  apply exp_le_exp.mpr
  have u := mul_le_mul_of_nonneg_right ceilR (log_nonneg (by norm_num : (1:ℝ)≤2))
  linarith only [time',u]

def cleanPoints (C : ℝ) (N n p Q r : ℕ) (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (xs : List (Option ℤ)) : Finset Point :=
  smoothPoints N n p Q r (f Q r) xs \
    FifthSourceIncidence.lostPoints FifthSourceIncidence.childPrime
      (FifthSourceIncidence.childBad C N n f) N n p Q r (f Q r) xs

theorem printedPrices (rh : RiemannHypothesis) (reserve : ℚ) (reservePos : 0<reserve) :
    ∀ᶠ N : ℕ in atTop, ∀ (n p Q r : ℕ), n+2=mainDegree N → printedWindow N p →
      Q∈fieldPrimes (fieldHeight N) → r∈offsets (fieldHeight N) →
      ∀ (C : ℝ) (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (xs : List (Option ℤ)),
        FifthCleanOctaves.SourceTest N n p Q r (f Q r) →
        ¬FifthCleanOctaves.fails C N n p Q r f xs →
        (actualPoints N p Q r).card≤4*algebraicInverse reserve N*(cleanPoints C N n p Q r f xs).card ∧
        (smoothPoints N n p Q r (f Q r) xs).card≤16*(cleanPoints C N n p Q r f xs).card ∧
        rankSpace (domain N p Q r).card≤256*rawInverse reserve N*(cleanPoints C N n p Q r f xs).card ∧
        p<Q := by
  let a₀ := (5063/15000:ℝ)
  let r₀ := (419/1000000:ℝ)
  let ε := min (1/1000000:ℝ) ((83/100:ℝ)*(reserve:ℝ)/4)
  have rr : 0<(reserve:ℝ) := by exact_mod_cast reservePos
  have ep : 0<ε := lt_min (by norm_num) (by positivity)
  have small : ε≤1/1000000 := min_le_left _ _
  have reservePrice : ε≤(83/100:ℝ)*(reserve:ℝ)/4 := min_le_right _ _
  have algPos : 0<FifthPrintedRawQuota.theta/3+reserve := by
    norm_num [FifthPrintedRawQuota.theta]; linarith only [reservePos]
  have algRoom : a₀+2*ε<(83/100:ℝ)*((FifthPrintedRawQuota.theta/3+reserve:ℚ):ℝ) := by
    push_cast
    norm_num [a₀,FifthPrintedRawQuota.theta]
    linarith only [rr,reservePrice]
  have rawLo : (33796/83000:ℚ)≤FifthPrintedRawQuota.high reserve := by
    unfold FifthPrintedRawQuota.high
    have t := le_max_left FifthPrintedRawQuota.internalLoss FifthPrintedRawQuota.sourceLoss
    norm_num [FifthPrintedRawQuota.internalLoss,FifthPrintedRawQuota.sourceLoss,
      FifthPrintedRawQuota.alpha,FifthPrintedRawQuota.kappa,FifthPrintedRawQuota.shrink,
      FifthPrintedRawQuota.delta,FifthPrintedRawQuota.theta] at t ⊢
    linarith only [reservePos,t]
  have rawLoR : (33796/83000:ℝ)≤(FifthPrintedRawQuota.high reserve:ℝ) := by
    have q : ((33796/83000:ℚ):ℝ)≤(FifthPrintedRawQuota.high reserve:ℝ) :=
      Rat.cast_le.mpr rawLo
    norm_num at q ⊢
    exact q
  have rawPos : 0<FifthPrintedRawQuota.high reserve := lt_of_lt_of_le (by norm_num) rawLo
  have rawRoom : (337956/1000000:ℝ)<(83/100:ℝ)*(FifthPrintedRawQuota.high reserve:ℝ) := by
    linarith only [rawLoR]
  have rawGap : r₀+a₀+ε≤(337956/1000000:ℝ) := by
    dsimp only [r₀,a₀]
    linarith only [small]
  filter_upwards [inverseFromTime _ algPos _ algRoom,inverseFromTime _ rawPos _ rawRoom,
    FifthPrintedHitPrice.ownPointFloor rh ε ep,FifthPrintedRawQuota.reference rh,printedWindowOriginalLaw rh,
    actualRanges,actualWindowCap,workTop.eventually_ge_atTop 1,timeTop.eventually_ge_atTop (max 1 (1/ε))]
      with N ap bp point rat pop ranges cap wbig hbig
  intro n p Q r deg printed hQ hr C f xs now passing
  let S := actualPoints N p Q r
  let Z := smoothPoints N n p Q r (f Q r) xs
  let K := cleanPoints C N n p Q r f xs
  let μ := FifthCleanOctaves.μ N n p Q r (f Q r)
  let X := (parentV N:ℝ)^2/p
  let d := exp (-((a₀+ε)*H N))
  let e := exp (-(r₀*H N))
  let A := (algebraicInverse reserve N:ℝ)
  let B := (rawInverse reserve N:ℝ)
  obtain ⟨_,_,_,qguard,_,_,_,_,_,_,_,_,_,_,volume⟩ := ranges p printed.1 (cap p printed)
  have pQ : p<Q := ((le_max_left _ _).trans ((le_max_left _ _).trans qguard)).trans_lt (fieldPrimeData hQ).2.1
  have h0 : 0≤H N := by linarith only [(le_max_left _ _).trans hbig]
  have hp : 0<(p:ℝ) := Nat.cast_pos.mpr printed.1.pos
  have vpos : 0<(parentV N:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have X1 : 1≤X := by
    apply (one_le_div hp).mpr
    apply (log_le_log_iff hp (sq_pos_of_pos vpos)).mp
    rw [log_pow,Nat.cast_ofNat]
    linarith only [volume,wbig]
  have ratGood : ¬actualBad N p Q r := fun rbad => passing (Or.inl (Or.inl rbad))
  have μK : μ/4≤(K.card:ℝ) := le_of_not_gt (fun low => passing (Or.inr low))
  have short : |(Z.card:ℝ)-μ|≤μ/2 := by
    dsimp only [Z,μ]
    rw [smoothCard]
    exact le_of_not_gt (fun long => passing (Or.inl (Or.inr long)))
  have zup : (Z.card:ℝ)≤3*μ/2 := by linarith only [(abs_le.mp short).2]
  have mpos := (pop p printed).1.positive
  have lo : actualReference N p/2≤(S.card:ℝ) :=
    ((pop p printed).1.good Q hQ r hr ratGood).1
  have nonempty : S.Nonempty := card_pos.mp (Nat.cast_pos.mp ((div_pos mpos (by norm_num)).trans_le lo))
  have rank := rankBound printed.1 hQ hr pQ nonempty X1
  have tag : p∈sourcePrimes (p-1) := by
    have p2 := printed.1.two_le
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,printed.1⟩
  have densityLow : (S.card:ℝ)*d≤referenceMass N n Q r S := by
    unfold referenceMass
    have mEq : fieldHeight N=ShortScorePhysicalWidth.fieldM N := rfl
    rw [←mEq] at point
    rw [show (S.card:ℝ)*d=∑_v∈S,d by simp]
    apply sum_le_sum
    intro v hv
    have own : v∈FifthSourcePairCase.ownPoints (rationalCutoff N) (fieldHeight N) (parentV N) p Q r := by
      rw [←@FifthOwnSource.samePoints (rationalCutoff N) (fieldHeight N) (parentV N) p Q r printed.1.pos]
      simp only [S,actualPoints] at hv
      with_reducible exact hv
    simp only [d,a₀,density]
    with_reducible
      exact point n (p-1) p Q r (rationalCutoff N) deg hQ hr tag v own
  have cLow : (7/32:ℝ)*(S.card:ℝ)*d≤(K.card:ℝ) := by
    nlinarith only [densityLow,now.2.1,μK]
  have rawLow : (7/64:ℝ)*X*(e*d)≤(K.card:ℝ) := by
    have rm : X*e≤actualReference N p := rat p printed
    have rd := mul_le_mul_of_nonneg_right rm (exp_pos (-((a₀+ε)*H N))).le
    have md := mul_le_mul_of_nonneg_right lo (exp_pos (-((a₀+ε)*H N))).le
    dsimp only [d] at rd md cLow ⊢
    nlinarith only [rd,md,cLow]
  have A0 : 0≤A := Nat.cast_nonneg _
  have B0 : 0≤B := Nat.cast_nonneg _
  have aexp : exp ((a₀+2*ε)*H N)≤A := ap
  have bexp : exp ((337956/1000000:ℝ)*H N)≤B := bp
  have da : (2:ℝ)≤d*A := by
    have large := (le_max_right _ _).trans hbig
    have el : 1≤ε*H N := calc
      1 = (1/ε)*ε := (div_mul_cancel₀ _ ep.ne').symm
      _ ≤ H N*ε := mul_le_mul_of_nonneg_right large ep.le
      _ = _ := mul_comm _ _
    have e2 : (2:ℝ)≤exp (ε*H N) := by linarith only [add_one_le_exp (ε*H N),el]
    have mul := mul_le_mul_of_nonneg_left aexp (exp_pos (-((a₀+ε)*H N))).le
    rw [←exp_add,show -((a₀+ε)*H N)+(a₀+2*ε)*H N=ε*H N by ring] at mul
    exact e2.trans mul
  have db : (1:ℝ)≤(e*d)*B := by
    have z := mul_le_mul_of_nonneg_left bexp
      (mul_nonneg (exp_pos (-(r₀*H N))).le (exp_pos (-((a₀+ε)*H N))).le)
    rw [←exp_add,←exp_add] at z
    have h := mul_nonneg (sub_nonneg.mpr rawGap) h0
    have one : (1:ℝ)≤exp (-(r₀*H N)+ -((a₀+ε)*H N)+(337956/1000000:ℝ)*H N) := by
      apply one_le_exp_iff.mpr
      nlinarith only [h]
    simpa only [e,d,exp_add] using one.trans z
  have ca : (S.card:ℝ)≤4*A*K.card := by
    have sc : (0:ℝ)≤S.card := Nat.cast_nonneg _
    have step : (7/16:ℝ)*(S.card:ℝ)≤A*K.card := calc
      _ ≤ ((7/32:ℝ)*S.card)*(d*A) := by
        have z := mul_le_mul_of_nonneg_left da (mul_nonneg (by norm_num : (0:ℝ)≤7/32) sc)
        nlinarith only [z]
      _ = A*((7/32:ℝ)*S.card*d) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left cLow A0
    linarith only [sc,step]
  have cb : (rankSpace (domain N p Q r).card:ℝ)≤256*B*K.card := by
    have step : (7/64:ℝ)*X≤B*K.card := calc
      _ ≤ ((7/64:ℝ)*X)*(e*d*B) := by
        have z := mul_le_mul_of_nonneg_left db
          (mul_nonneg (by norm_num : (0:ℝ)≤7/64) (zero_le_one.trans X1))
        simpa only [mul_one] using z
      _ = B*((7/64:ℝ)*X*(e*d)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left rawLow B0
    change (rankSpace (domain N p Q r).card:ℝ)≤6*X at rank
    linarith only [step,rank,X1]
  have cz : (Z.card:ℝ)≤16*K.card := by
    have kc : (0:ℝ)≤K.card := Nat.cast_nonneg _
    linarith only [zup,μK,kc]
  with_reducible
    exact ⟨Nat.cast_le.mp (by simpa only [Nat.cast_mul,Nat.cast_ofNat] using ca :
      ((S.card:ℕ):ℝ)≤((4*algebraicInverse reserve N*K.card:ℕ):ℝ)),
      Nat.cast_le.mp (by simpa only [Nat.cast_mul,Nat.cast_ofNat] using cz :
        ((Z.card:ℕ):ℝ)≤((16*K.card:ℕ):ℝ)),
      Nat.cast_le.mp (by simpa only [Nat.cast_mul,Nat.cast_ofNat] using cb :
        ((rankSpace (domain N p Q r).card:ℕ):ℝ)≤((256*rawInverse reserve N*K.card:ℕ):ℝ)),pQ⟩

/-- The externally visible outcomes of one trial. The two gate flags
record actual invocation and verified factor-list completion. The earlier
completion flag is the result of the public completed-row check. -/
structure Attempt where
  globalDivisor : Option ℕ
  invoked : Bool
  verified : Bool
  completedRow : Bool

def observe (N : ℕ) (D C : Finset Point) {G : Type*}
    (call : History→Block D G→Attempt) (h : History) (u : Block D G) : Trial :=
  let a := call h u
  ⟨decide (∃ d, a.globalDivisor=some d ∧ 1<d ∧ d<N ∧ d∣N), a.invoked, a.verified,
    decide (u.1∈rankHit D C), a.completedRow⟩

theorem observeWin (N : ℕ) (D C : Finset Point) {G : Type*}
    (call : History→Block D G→Attempt) (h : History) (u : Block D G) :
    (observe N D C call h u).win=true ↔
      (∃ d, (call h u).globalDivisor=some d ∧ 1<d ∧ d<N ∧ d∣N) ∨
      ((call h u).verified=true ∧
        (u.1∈rankHit D C ∨ (call h u).completedRow=true)) := by
  simp [observe,Trial.win]

def abortProbability (coins : List U) (trial : History→U→Trial) (step : History→U→History)
    (N : ℕ) (reserve : ℚ) (h : History) : ℝ :=
  (stoppedFailures coins trial step (FifthPrintedRawQuota.rawCap reserve N)
    (4096*algebraicInverse reserve N*FifthPrintedRawQuota.repeats N) (128*FifthPrintedRawQuota.repeats N) h:ℝ)/
      (coins.length:ℝ)^(FifthPrintedRawQuota.rawCap reserve N)

def tapes (coins : List U) : ℕ→List (List U)
  | 0 => [[]]
  | t+1 => (coins.map (fun u => (tapes coins t).map (u::·))).flatten

def aborts (trial : History→U→Trial) (step : History→U→History) :
    List U→ℕ→ℕ→History→Bool
  | [], _, _, _ => true
  | _::_, 0, _, _ => true
  | _::_, _+1, 0, _ => true
  | u::rest, a+1, c+1, h =>
      let o := trial h u
      if o.win then false else aborts trial step rest
        (a+1-CommonField.flag o.invocationMark) (c+1-CommonField.flag o.candidateMark) (step h u)

private theorem mapMass {α β : Type*} (l : List α) (f : α→β) (g : β→ℕ) :
    CommonField.mass (l.map f) g=CommonField.mass l (fun u => g (f u)) := by
  induction l <;> simp [CommonField.mass, *]

private theorem appendMass {α : Type*} (s t : List α) (f : α→ℕ) :
    CommonField.mass (s++t) f=CommonField.mass s f+CommonField.mass t f := by
  induction s <;> simp [CommonField.mass, *,Nat.add_assoc]

private theorem joinMass {α : Type*} (s : List (List α)) (f : α→ℕ) :
    CommonField.mass s.flatten f=CommonField.mass s (fun t => CommonField.mass t f) := by
  induction s <;> simp [CommonField.mass,appendMass, *]

private theorem stepTapes (coins : List U) (t : ℕ) (f : List U→ℕ) :
    CommonField.mass (tapes coins (t+1)) f=
      CommonField.mass coins (fun u => CommonField.mass (tapes coins t) (fun us => f (u::us))) := by
  simp only [tapes,joinMass,mapMass]

theorem tapesLength (coins : List U) (t : ℕ) : (tapes coins t).length=coins.length^t := by
  induction t with
  | zero => simp [tapes]
  | succ t ih =>
    have x := stepTapes coins t (fun _ => 1)
    simpa only [CommonField.constMass,ih,Nat.mul_one,Nat.one_mul,Nat.pow_succ,Nat.mul_comm] using x

theorem stoppedOnTapes (coins : List U) (trial : History→U→Trial) (step : History→U→History) :
    ∀ t a c h, CommonField.mass (tapes coins t) (fun us => CommonField.flag (aborts trial step us a c h))=
      stoppedFailures coins trial step t a c h := by
  intro t
  induction t with
  | zero => intro a c h; simp [tapes,aborts,stoppedFailures,CommonField.mass,CommonField.flag]
  | succ t ih =>
    intro a c h
    rw [stepTapes]
    cases a with
    | zero =>
      simp [aborts,stoppedFailures,CommonField.flag,CommonField.constMass,tapesLength,Nat.pow_succ,Nat.mul_comm]
    | succ a =>
      cases c with
      | zero =>
        simp [aborts,stoppedFailures,CommonField.flag,CommonField.constMass,tapesLength,Nat.pow_succ,Nat.mul_comm]
      | succ c =>
        simp only [stoppedFailures,aborts]
        congr 1
        funext u
        by_cases win : (trial h u).win=true
        · simp [win,CommonField.flag,CommonField.zeroMass]
        · simp only [win,if_false]
          exact ih _ _ _

theorem abortProbabilityEq (coins : List U) (trial : History→U→Trial) (step : History→U→History)
    (N : ℕ) (reserve : ℚ) (h : History) :
    abortProbability coins trial step N reserve h=
      (CommonField.mass (tapes coins (FifthPrintedRawQuota.rawCap reserve N)) (fun us =>
        CommonField.flag (aborts trial step us (4096*algebraicInverse reserve N*FifthPrintedRawQuota.repeats N)
          (128*FifthPrintedRawQuota.repeats N) h)):ℝ)/
        ((tapes coins (FifthPrintedRawQuota.rawCap reserve N)).length:ℝ) := by
  rw [abortProbability,stoppedOnTapes,tapesLength,Nat.cast_pow]

/-- The original ranks and all three printed counters on a passing
fifth source. The remaining recognition input is the two conditional
gate exceptions and one-sided validity of the reported gate flags. -/
theorem actual (rh : RiemannHypothesis) (reserve : ℚ) (reservePos : 0<reserve) :
    ∀ᶠ N : ℕ in atTop, ∀ (n p Q r : ℕ), n+2=mainDegree N → printedWindow N p →
      Q∈fieldPrimes (fieldHeight N) → r∈offsets (fieldHeight N) →
      ∀ (C : ℝ) (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (xs : List (Option ℤ)),
        FifthCleanOctaves.SourceTest N n p Q r (f Q r) →
        ¬FifthCleanOctaves.fails C N n p Q r f xs →
        let D := domain N p Q r
        let K := cleanPoints C N n p Q r f xs
        ∀ {G : Type*} [Fintype G] [Nonempty G] {History : Type*}
          (call : History→Block D G→Attempt) (step : History→Block D G→History) (h : History),
          Gates D (actualPoints N p Q r) (smoothPoints N n p Q r (f Q r) xs) K (observe N D K call) →
          abortProbability (blocks D G) (observe N D K call) step N reserve h≤
            1/(16*(2:ℝ)^N.size*(N.size+1)) := by
  filter_upwards [printedPrices rh reserve reservePos] with N prices
  intro n p Q r degree printed hQ hr C f xs test passing D K G _ _ History call step h gates
  obtain ⟨alg,verified,raw,pQ⟩ := prices n p Q r degree printed hQ hr C f xs test passing
  have prime : p.Prime := printed.1
  have R_D : actualPoints N p Q r⊆D := by
    with_reducible exact @actualSubset N p Q r prime hQ hr pQ
  have Z_R := smoothSubset N n p Q r (f Q r) xs
  have K_Z : K⊆smoothPoints N n p Q r (f Q r) xs := by
    dsimp only [K,cleanPoints]
    exact Finset.sdiff_subset
  have counts := by
    with_reducible exact withRanks gates R_D Z_R K_Z step N reserve h alg verified raw
  unfold abortProbability
  have cards : 0<(blocks D G).length := by
    rw [blockCard]
    exact Nat.mul_pos (Nat.pow_pos (by decide)) Fintype.card_pos
  have left : 0<( (blocks D G).length:ℝ)^(FifthPrintedRawQuota.rawCap reserve N) :=
    pow_pos (Nat.cast_pos.mpr cards) _
  have right : 0<(16:ℝ)*2^N.size*(N.size+1) := by positivity
  apply (div_le_div_iff₀ left right).mpr
  rw [one_mul,mul_comm]
  simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] using
    (Nat.cast_le (α:=ℝ)).mpr counts

end FifthPrintedStoppedSource

#print axioms FifthPrintedStoppedSource.stoppedUnion
#print axioms FifthPrintedStoppedSource.withRanks
#print axioms FifthPrintedStoppedSource.abortProbabilityEq
#print axioms FifthPrintedStoppedSource.printedPrices
#print axioms FifthPrintedStoppedSource.actual
