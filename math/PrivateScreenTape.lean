module

public import MainPrivateScreenScan
public import MainInternalChildLoop

@[expose] public section

/-! Astra 6.2. The five numerical screens use one independent coordinate
each, and read it at the positive residual left by earlier reports. -/

noncomputable section
namespace PrivateScreenTape
open Finset MainPrivateScreenReports
open scoped Classical BigOperators

set_option maxRecDepth 16000
set_option maxHeartbeats 6500000

universe u

abbrev Table (T : Fin 5→Type u) := (j : Fin 5)→T j

abbrev Reports (N : ℕ) (T : Fin 5→Type u) :=
  ∀ (j : Fin 5) (a : ℕ),0<a→T j→Report N j a

def Tape (T : Fin 5→Type u) : List (Fin 5)→Type u
  | [] => PUnit
  | j::rest => T j × Tape T rest

instance tapeFintype (T : Fin 5→Type u) [∀j,Fintype (T j)] :
    ∀l,Fintype (Tape T l)
  | [] => inferInstanceAs (Fintype PUnit)
  | j::rest =>
    letI := tapeFintype T rest
    inferInstanceAs (Fintype (T j × Tape T rest))

theorem remainingDivides {a : ℕ} (s : State a) : s.remaining∣a := by
  refine ⟨SmallPart.value s.factors,?_⟩
  rw [Nat.mul_comm,s.product]

theorem remainingPositive {a : ℕ} (positive : 0<a) (s : State a) : 0<s.remaining :=
  Nat.pos_of_dvd_of_pos (remainingDivides s) positive

def safeTape {N a : ℕ} {T : Fin 5→Type u} (report : Reports N T) (positive : 0<a) :
    (l : List (Fin 5))→State a→Tape T l→Prop
  | [], _, _ => True
  | j::rest, state, bits =>
    let r := report j state.remaining (remainingPositive positive state) bits.1
    Safe r ∧ safeTape report positive rest (advance state r) bits.2

def reportsView {N : ℕ} {T : Fin 5→Type u} (report : Reports N T) (bits : Table T) :
    MainPrivateScreenScan.NumericalReports N :=
  fun j r pr=>report j r pr (bits j)

abbrev safeAlong {N a : ℕ} {T : Fin 5→Type u} (report : Reports N T) (bits : Table T)
    (l : List (Fin 5)) (state : State a) : Prop :=
  MainPrivateScreenScan.safeAlong (reportsView report bits) l state

def orderedTape {T : Fin 5→Type u} (bits : Table T) : (l : List (Fin 5))→Tape T l
  | [] => PUnit.unit
  | j::rest => (bits j,orderedTape bits rest)

theorem orderedSafe {N a : ℕ} {T : Fin 5→Type u} (report : Reports N T)
    (positive : 0<a) (bits : Table T) (l : List (Fin 5)) (state : State a) :
    safeTape report positive l state (orderedTape bits l) ↔ safeAlong report bits l state := by
  induction l generalizing state with
  | nil => rfl
  | cons j rest ih => simp only [safeTape,safeAlong,MainPrivateScreenScan.safeAlong,reportsView,orderedTape,ih]

def asTable {T : Fin 5→Type u} (bits : Tape T MainPrivateScreenScan.printedOrder) : Table T := by
  refine Fin.cases (motive:=T) bits.1 ?_
  refine Fin.cases bits.2.1 ?_
  refine Fin.cases bits.2.2.1 ?_
  refine Fin.cases bits.2.2.2.1 ?_
  refine Fin.cases bits.2.2.2.2.1 ?_
  exact fun i => (Nat.not_lt_zero _ i.isLt).elim

def printedEquiv (T : Fin 5→Type u) : Table T ≃ Tape T MainPrivateScreenScan.printedOrder where
  toFun bits := orderedTape bits MainPrivateScreenScan.printedOrder
  invFun := asTable
  left_inv bits := by funext j; fin_cases j <;> rfl
  right_inv bits := by
    rcases bits with ⟨a,b,c,d,e,⟨⟩⟩
    rfl

theorem tapePrice {N a : ℕ} {T : Fin 5→Type u} [∀j,Fintype (T j)]
    (report : Reports N T) (positive : 0<a) (scale : ℕ) (charge : Fin 5→ℕ)
    (localPrice : ∀j r (pr : 0<r),r∣a →
      scale*((univ : Finset (T j)).filter (fun bits=>¬Safe (report j r pr bits))).card≤
        charge j*Fintype.card (T j)) :
    ∀ (l : List (Fin 5)) (s : State a),
      scale*((univ : Finset (Tape T l)).filter (fun t=>¬safeTape report positive l s t)).card≤
        (l.map charge).sum*Fintype.card (Tape T l) := by
  intro l
  induction l with
  | nil => intro s; simp [safeTape]
  | cons j rest ih =>
    intro s
    let Bad (g : T j) := (univ : Finset (Tape T rest)).filter
      (fun cs=>¬safeTape report positive (j::rest) s (g,cs))
    let current (g : T j) := report j s.remaining (remainingPositive positive s) g
    let Head := (univ : Finset (T j)).filter (fun g=>¬Safe (current g))
    have bound (g : T j) : scale*(Bad g).card≤
        (rest.map charge).sum*Fintype.card (Tape T rest)+Fintype.card (Tape T rest)*
        (if g∈Head then scale else 0) := by
      by_cases ok : Safe (current g)
      · simpa only [Bad,Head,safeTape,current,ok,true_and,mem_filter,mem_univ,true_and,
          not_true_eq_false,if_false,Nat.mul_zero,Nat.add_zero] using ih (advance s (current g))
      · simp [Bad,Head,safeTape,current,ok,Nat.mul_comm scale]
    have fibres : ((univ : Finset (Tape T (j::rest))).filter
        (fun cs=>¬safeTape report positive (j::rest) s cs)).card=∑g : T j,(Bad g).card := by
      let P (g : T j) (xs : Tape T rest) := ¬safeTape report positive (j::rest) s (g,xs)
      have h : ((univ : Finset (Tape T (j::rest))).filter
          (fun cs=>¬safeTape report positive (j::rest) s cs)) =
          ((univ : Finset (T j×Tape T rest)).filter (fun cs=>P cs.1 cs.2)) := by
        exact @Finset.filter_congr_decidable _ _ _ _ _
      rw [h]
      refine Eq.trans ?_ ((MainInternalChildLoop.cardByFibre P).trans ?_)
      · congr 1
        ext t
        simp only [mem_filter,mem_univ,true_and]
      · apply sum_congr rfl
        intro g _
        congr 1
        ext t
        simp only [Bad,P,mem_filter,mem_univ,true_and]
    have price : scale*Head.card≤charge j*Fintype.card (T j) :=
      localPrice j s.remaining (remainingPositive positive s) (remainingDivides s)
    have summed := sum_le_sum (s:=univ) (fun g (_ : g∈(univ : Finset (T j)))=>bound g)
    have headSum : (∑g : T j,(if g∈Head then scale else 0))=Head.card*scale := by
      rw [←Finset.sum_filter]
      simp
    have product : Fintype.card (Tape T (j::rest))=Fintype.card (T j)*Fintype.card (Tape T rest) :=
      Fintype.card_prod _ _
    rw [fibres,mul_sum]
    refine summed.trans ?_
    rw [List.map_cons,List.sum_cons,product,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul,←Finset.mul_sum,headSum]
    calc
      _ ≤ Fintype.card (T j)*((rest.map charge).sum*Fintype.card (Tape T rest))+
          Fintype.card (Tape T rest)*(charge j*Fintype.card (T j)) := by
        apply Nat.add_le_add_left
        apply Nat.mul_le_mul_left
        exact (Nat.mul_comm _ _).trans_le price
      _ = _ := by ring

theorem printedPrice {N a : ℕ} {T : Fin 5→Type u} [∀j,Fintype (T j)]
    (report : Reports N T) (positive : 0<a) (scale : ℕ) (charge : Fin 5→ℕ)
    (localPrice : ∀j r (pr : 0<r),r∣a →
      scale*((univ : Finset (T j)).filter (fun bits=>¬Safe (report j r pr bits))).card≤
        charge j*Fintype.card (T j)) (s : State a) :
    scale*((univ : Finset (Table T)).filter
      (fun t=>¬safeAlong report t MainPrivateScreenScan.printedOrder s)).card≤
        (MainPrivateScreenScan.printedOrder.map charge).sum*Fintype.card (Table T) := by
  let E := printedEquiv T
  let lhs := (univ : Finset (Table T)).filter
    (fun t=>¬safeAlong report t MainPrivateScreenScan.printedOrder s)
  let rhs := (univ : Finset (Tape T MainPrivateScreenScan.printedOrder)).filter
    (fun t=>¬safeTape report positive MainPrivateScreenScan.printedOrder s t)
  have mapL : lhs.map E.toEmbedding=rhs := by
    ext t
    constructor
    · intro ht
      obtain ⟨v,hv,e⟩:=mem_map.mp ht
      have e' : orderedTape v MainPrivateScreenScan.printedOrder=t := e
      exact mem_filter.mpr ⟨mem_univ _,e' ▸ fun bad=>(mem_filter.mp hv).2 ((orderedSafe report positive v _ s).mp bad)⟩
    · intro ht
      refine mem_map.mpr ⟨E.symm t,mem_filter.mpr ⟨mem_univ _,?_⟩,E.apply_symm_apply t⟩
      intro ok
      have eq : orderedTape (E.symm t) MainPrivateScreenScan.printedOrder=t := E.apply_symm_apply t
      exact (mem_filter.mp ht).2 (eq ▸ (orderedSafe report positive (E.symm t) _ s).mpr ok)
  change scale*lhs.card≤_ 
  rw [←Finset.card_map E.toEmbedding,mapL,Fintype.card_congr E]
  exact tapePrice report positive scale charge localPrice _ s

theorem twentyTimes {N a : ℕ} {T : Fin 5→Type u} [∀j,Fintype (T j)]
    (report : Reports N T) (positive : 0<a)
    (localPrice : ∀j r (pr : 0<r),r∣a →
      2^(128*N.size)*((univ : Finset (T j)).filter (fun bits=>¬Safe (report j r pr bits))).card≤
        (4*N.size)*Fintype.card (T j)) (s : State a) :
    2^(128*N.size)*((univ : Finset (Table T)).filter
      (fun t=>¬safeAlong report t MainPrivateScreenScan.printedOrder s)).card≤
        (20*N.size)*Fintype.card (Table T) := by
  have t := printedPrice report positive (2^(128*N.size)) (fun _=>4*N.size) localPrice s
  have sum : (MainPrivateScreenScan.printedOrder.map (fun _=>4*N.size)).sum = 20*N.size := by
    simp only [MainPrivateScreenScan.printedOrder,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega
  rw [sum] at t
  exact t

private theorem scaleSixteenth {scale charge failed total : ℕ}
    (positive : 0<scale) (room : 16*charge≤scale) (bound : scale*failed≤charge*total) :
    16*failed≤total := by
  apply Nat.le_of_mul_le_mul_left (c:=scale) _ positive
  calc
    scale*(16*failed) = 16*(scale*failed) := by ac_rfl
    _ ≤ 16*(charge*total) := Nat.mul_le_mul_left _ bound
    _ = (16*charge)*total := (Nat.mul_assoc _ _ _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ room

theorem sixteenth {b failed total : ℕ} (given : 2^(128*b)*failed≤20*b*total) :
    16*failed≤total := by
  apply scaleSixteenth (Nat.pow_pos (by decide)) _ given
  cases b with
  | zero => norm_num
  | succ b =>
    have expLower (n : ℕ) : n≤2^n := by
      induction n with
      | zero => simp
      | succ n ih =>
        have p : 0<(2:ℕ)^n := Nat.pow_pos (by decide)
        rw [pow_succ]
        omega
    have hb := expLower (b+1)
    change 16*(20*(b+1))≤2^(128*(b+1))
    calc
      _ = 320*(b+1) := by rw [←Nat.mul_assoc]
      _ ≤ 320*2^(b+1) := Nat.mul_le_mul_left _ hb
      _ ≤ (2:ℕ)^9*2^(b+1) := Nat.mul_le_mul_right _ (by decide)
      _ = 2^(9+(b+1)) := (pow_add (2:ℕ) 9 (b+1)).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 9+(b+1)≤128*(b+1))

#print axioms printedPrice
#print axioms twentyTimes
#print axioms sixteenth
end PrivateScreenTape
