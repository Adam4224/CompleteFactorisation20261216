module

public import MainInternalRecognizedSearch

@[expose] public section

/-! Astra 6.2. The verified row's distinct required children run in order.
An unsuccessful child discards the partial word and a proper factor stops
the loop. Only a reached child reads the next fresh part of its tape. -/
noncomputable section
namespace MainInternalChildLoop
open Finset BigOperators
open scoped Classical
universe u

inductive Outcome (N : ℕ) (W : Type*) where
  | failed
  | row (word : W)
  | factor (d : ℕ) (proper : 1<d ∧ d<N ∧ d∣N)

def Outcome.failedFlag {N : ℕ} {W : Type*} : Outcome N W→Bool
  | .failed => true
  | .row _ | .factor _ _ => false

def Outcome.prepend {N : ℕ} {W : Type*} (w : W) : Outcome N (List W)→Outcome N (List W)
  | .failed => .failed
  | .row rest => .row (w::rest)
  | .factor d good => .factor d good

@[simp] private theorem Outcome.prependFailed {N : ℕ} {W : Type*} (w : W) (o : Outcome N (List W)) :
    (o.prepend w).failedFlag=o.failedFlag := by cases o <;> rfl

/-- Storage for the probability calculation. A physical call reads only
the coordinates it reaches. The others are independent padding. -/
def Tape (C : Type u) : ℕ→Type u
  | 0 => PUnit
  | m+1 => C×Tape C m

instance tapeFintype {C : Type*} [Fintype C] : ∀m,Fintype (Tape C m)
  | 0 => inferInstanceAs (Fintype PUnit)
  | m+1 =>
    letI : Fintype (Tape C m) := tapeFintype (C:=C) m
    inferInstanceAs (Fintype (C×Tape C m))

def run {N : ℕ} {W H C : Type*} (child : H→ℕ→C→H×Outcome N W) :
    (m : ℕ)→List ℕ→Tape C m→H→H×Outcome N (List W)
  | _, [], _, h => (h,.row [])
  | 0, _::_, _, h => (h,.failed)
  | m+1, q::qs, (c,cs), h =>
    match child h q c with
    | (h',.failed) => (h',.failed)
    | (h',.factor d good) => (h',.factor d good)
    | (h',.row word) =>
      let result := run child m qs cs h'
      (result.1,result.2.prepend word)

theorem cardByFibre {C T : Type*} [Fintype C] [Fintype T] (P : C→T→Prop) :
    ((univ : Finset (C×T)).filter (fun u=>P u.1 u.2)).card =
      ∑c : C,((univ : Finset T).filter (P c)).card := by
  simp only [Finset.card_filter,←Finset.univ_product_univ,Finset.sum_product]

theorem loopFailure {N : ℕ} {W H C : Type*} [Fintype C] (child : H→ℕ→C→H×Outcome N W)
    (scale : ℕ) : ∀(m : ℕ) (qs : List ℕ) (initial : H), qs.length≤m →
    (∀q∈qs,∀h,scale*((univ : Finset C).filter (fun c=>(child h q c).2.failedFlag=true)).card≤Fintype.card C) →
    scale*((univ : Finset (Tape C m)).filter (fun cs=>(run child m qs cs initial).2.failedFlag=true)).card≤
      qs.length*Fintype.card (Tape C m) := by
  intro m
  induction m with
  | zero =>
    intro qs h cap budget
    cases qs with
    | nil => simp [run,Outcome.failedFlag]
    | cons q qs => simp at cap
  | succ m ih =>
    intro qs h cap budget
    cases qs with
    | nil => simp [run,Outcome.failedFlag]
    | cons q qs =>
      let Bad (c : C) := (univ : Finset (Tape C m)).filter
        (fun cs=>(run child (m+1) (q::qs) (c,cs) h).2.failedFlag=true)
      let Head := (univ : Finset C).filter (fun c=>(child h q c).2.failedFlag=true)
      have bound (c : C) : scale*(Bad c).card≤
          qs.length*Fintype.card (Tape C m)+Fintype.card (Tape C m)*
          (if c∈Head then scale else 0) := by
        have headMem : c ∈ Head ↔ (child h q c).2.failedFlag=true := by
          refine Finset.mem_filter.trans ?_
          exact and_iff_right (mem_univ _)
        rcases report : child h q c with ⟨h',r⟩
        cases r with
        | failed =>
          have hit : c ∈ Head := headMem.mpr (by rw [report]; rfl)
          rw [if_pos hit]
          simp [Bad,run,report,Outcome.failedFlag,Nat.mul_comm scale]
        | row w =>
          have miss : c ∉ Head := fun hc => by
            have bad := headMem.mp hc
            simp [report,Outcome.failedFlag] at bad
          rw [if_neg miss,Nat.mul_zero,Nat.add_zero]
          simp only [Bad,run,report,Outcome.prependFailed]
          simpa only [Outcome.failedFlag]
            using ih qs h' (by simpa only [List.length_cons,Nat.succ_le_succ_iff] using cap)
              (fun j hj=>budget j (List.mem_cons_of_mem _ hj))
        | factor d proper => simp [Bad,run,report,Outcome.failedFlag]
      have summed := sum_le_sum (s:=univ) (fun c (_ : c∈(univ : Finset C))=>bound c)
      have fibres : ((univ : Finset (Tape C (m+1))).filter
          (fun cs=>(run child (m+1) (q::qs) cs h).2.failedFlag=true)).card=
          ∑c : C,(Bad c).card := by
        let P (c : C) (cs : Tape C m) := (run child (m+1) (q::qs) (c,cs) h).2.failedFlag=true
        have h1 : ((univ : Finset (Tape C (m+1))).filter
            (fun cs=>(run child (m+1) (q::qs) cs h).2.failedFlag=true))=
            ((univ : Finset (C×Tape C m)).filter (fun cs=>P cs.1 cs.2)) := by
          exact @Finset.filter_congr_decidable _ _ _ _ _
        rw [h1]
        refine Eq.trans ?_ ((cardByFibre P).trans ?_)
        · congr 1
          ext t
          simp only [mem_filter,mem_univ,true_and]
        · apply sum_congr rfl
          intro c _
          congr 1
          ext t
          simp only [Bad,P,mem_filter,mem_univ,true_and]
      have price : scale*Head.card≤Fintype.card C := budget q (List.mem_cons_self ..) h
      have hp := Nat.mul_le_mul_left (Fintype.card (Tape C m)) price
      rw [fibres,mul_sum]
      refine summed.trans ?_
      have headSum : (∑c : C, (if c∈Head then scale else 0))=Head.card*scale := by
        rw [←Finset.sum_filter]
        simp
      have product : Fintype.card (Tape C (m+1))=Fintype.card C*Fintype.card (Tape C m) :=
        Fintype.card_prod _ _
      rw [List.length_cons,product,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
        nsmul_eq_mul,←Finset.mul_sum,headSum]
      rw [Nat.succ_mul]
      calc
        _ ≤ Fintype.card C*(qs.length*Fintype.card (Tape C m))+
              Fintype.card (Tape C m)*Fintype.card C :=
          Nat.add_le_add_left (by simpa only [Nat.mul_comm Head.card scale] using hp) _
        _ = _ := by ac_rfl

def labels (base : ℕ) (bad : ℤ) (fs : SmallPart.Factors) : Finset ℕ :=
  (fs.toFinset.image Prod.fst).filter (fun q=>base<q ∧ MainInternalRecognizedSearch.needsChild bad fs q=true)

def ordered (base : ℕ) (bad : ℤ) (fs : SmallPart.Factors) : List ℕ :=
  (labels base bad fs).sort (·≤·)

theorem orderedEntry {base : ℕ} {bad : ℤ} {fs : SmallPart.Factors} {q : ℕ}
    (hq : q∈ordered base bad fs) :
    base<q ∧ MainInternalRecognizedSearch.needsChild bad fs q=true ∧ ∃k,(q,k)∈fs := by
  rw [ordered,Finset.mem_sort] at hq
  obtain ⟨entry,lo,needs⟩ := mem_filter.mp hq
  obtain ⟨⟨l,k⟩,inFs,eq⟩ := mem_image.mp entry
  dsimp only at eq
  subst l
  exact ⟨lo,needs,k,List.mem_toFinset.mp inFs⟩

theorem orderedLength {base Y x : ℕ} {bad : ℤ} {fs : SmallPart.Factors}
    (checked : FifthPrintedGateWiring.accepts Y x fs) : (ordered base bad fs).length≤Y := by
  rw [ordered,Finset.length_sort]
  have sub : labels base bad fs⊆Ioc 0 Y := by
    intro q hq
    have inOrder : q∈ordered base bad fs := (Finset.mem_sort (α:=ℕ) (·≤·)).mpr hq
    obtain ⟨_,_,k,entry⟩ := orderedEntry inOrder
    obtain ⟨prime,cap,_⟩ := checked.2.1 (q,k) entry
    exact mem_Ioc.mpr ⟨prime.pos,cap⟩
  exact (card_le_card sub).trans_eq (by simp)

end MainInternalChildLoop
#print axioms MainInternalChildLoop.loopFailure
#print axioms MainInternalChildLoop.orderedLength
