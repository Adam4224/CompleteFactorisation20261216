module

public import LateAuxiliaryTerminal
public import LateAuxiliaryLinks
public import AuxiliaryExecutedSchedule
public import LateAuxiliaryWeightedSieve

@[expose] public section

/-! Astra 6.2. Every generated auxiliary stage uses its physical integer
cutoffs, with the same request and exact terminal endpoint on carries. -/
noncomputable section
namespace LateAuxiliaryExecutedSchedule
open Filter Real IntegerInputScales LateAuxiliarySchedule LateAuxiliaryRows
open LateAuxiliaryDensity (scalePos childEq)
open AuxiliaryPrintedScales (alphabet)
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 6700000
set_option maxRecDepth 19500

def rest (j : ℕ) : List Row := (table j).tail

def headCap (j N : ℕ) : List Row → ℕ
  | [] => baseCut j N
  | r::_ => parentAt j r N

def ClosedLinks (j : ℕ) (r : Row) : List Row → Prop
  | [] => r.child=base j
  | s::l => r.child=s.parent ∧ r.child≠base j ∧ s.source=false ∧ ClosedLinks j s l

theorem capMatch {j : ℕ} (N : ℕ) {r : Row} {l : List Row} (h : ClosedLinks j r l) :
    childAt j r N=headCap j N l := by
  cases l with
  | nil =>
    change r.child=base j at h
    unfold childAt headCap
    exact if_pos h
  | cons s ls =>
    obtain ⟨eq,nc,source,_⟩:=h
    rw [childAt,if_neg nc,headCap]
    simp [parentAt,source,eq]

private theorem initialLink {j : ℕ} (fuel : ℕ) (r : Row) (above : base j≤r.child)
    (terminates : r.child=base j ∨ ∃t∈innerRows j fuel r.child,t.child=base j) :
    ClosedLinks j r (innerRows j fuel r.child) := by
  induction fuel generalizing r with
  | zero =>
    change r.child=base j
    exact terminates.elim id (fun ⟨_,h,_⟩=>False.elim (List.not_mem_nil h))
  | succ f ih =>
    by_cases c : r.child≤base j
    · rw [innerRows,if_pos c]
      exact le_antisymm c above
    let s := Row.mk r.child (innerWidth j r.child) (innerChild j r.child) false
    have distinct : r.child≠base j := fun e=>c (e ▸ le_rfl)
    have sBound : base j≤s.child := le_max_left _ _
    have nxt : s.child=base j ∨ ∃t∈innerRows j f s.child,t.child=base j := by
      obtain ⟨t,mem,clamp⟩ := terminates.resolve_left distinct
      rw [innerRows,if_neg c] at mem
      have mem' : t∈s::innerRows j f s.child := mem
      rcases List.mem_cons.mp mem' with eq | mem'
      · exact Or.inl (eq ▸ clamp)
      · exact Or.inr ⟨t,mem',clamp⟩
    rw [innerRows,if_neg c]
    exact ⟨rfl,distinct,rfl,ih s sBound nxt⟩

theorem links {j : ℕ} (late : 12≤j) : ClosedLinks j (first j) (rest j) := by
  obtain ⟨r,mem,source,clamp,_⟩:=LateAuxiliaryTerminal.terminal late
  have hr : r∈innerRows j ((j+1)^2-1) (sourceChild j) := by
    rcases List.mem_cons.mp mem with eq | tail
    · have ss : r.source=true := eq ▸ rfl
      rw [source] at ss
      nomatch ss
    · exact tail
  exact initialLink ((j+1)^2-1) (first j) (LateAuxiliaryRows.source late).childLower (Or.inr ⟨r,hr,clamp⟩)

theorem endpoint {j : ℕ} (r : Row) (l : List Row) (chain : ClosedLinks j r l) :
    (l.getLastD r).child=base j := by
  induction l generalizing r with
  | nil => exact chain
  | cons x l ih =>
    have b := ih x chain.2.2.2
    change (List.getLastD (x::l) r).child=base j
    cases l with
    | nil => exact b
    | cons z tail => exact b

theorem firstCap (j N : ℕ) : parentAt j (first j) N=alphabet mainD 1024 N := rfl

theorem widths {j : ℕ} (late : 12≤j) : ∀ᶠ N : ℕ in atTop,∀r∈table j,
    childAt j r N≤widthAt j r N/2 ∧ widthAt j r N≤3*fieldHeight j N/4 ∧
      childAt j r N≤alphabet mainD 1024 N ∧
      baseCut j N≤childAt j r N ∧ childAt j r N<parentAt j r N := by
  have per (r : Row) (mem : r∈table j) : ∀ᶠ N : ℕ in atTop,
      widthAt j r N≤3*fieldHeight j N/4 ∧ childAt j r N≤alphabet mainD 1024 N ∧
        baseCut j N≤childAt j r N := by
    obtain ⟨bp,dp,cp⟩:=scalePos late r
    have g := LateAuxiliaryRows.all late r mem
    have rp := bp.trans_le g.childLower
    have wp := rp.trans g.room
    have md : 0<mainD := by norm_num [mainD]
    have Bp := LateAuxiliaryWeightedSieve.space (du j) (du j) r.width dp dp wp
    have Rc := AuxiliaryTwentyReferences.compare cp rp md (by norm_num [sourceCut]) (g.drop.trans_le g.parentUpper)
    have bc : ∀ᶠ N : ℕ in atTop,baseCut j N≤childAt j r N := by
      by_cases atBase : r.child=base j
      · exact Filter.Eventually.of_forall (fun N=>by rw [childAt,if_pos atBase])
      have z : base j<r.child := lt_of_le_of_ne g.childLower (Ne.symm atBase)
      exact (AuxiliaryTwentyReferences.compare md bp dp rp z).mono (fun N h=>by
        simpa only [baseCut,childAt,if_neg atBase] using h)
    filter_upwards [Bp,Rc,bc] with N B R L
    have a : childAt j r N≤alphabet mainD 1024 N := by rw [childEq j r N]; exact R
    exact ⟨B.2,a,L⟩
  let l := (table j).toFinset
  have all : ∀r : l,∀ᶠ N : ℕ in atTop,
      widthAt j r.val N≤3*fieldHeight j N/4 ∧ childAt j r.val N≤alphabet mainD 1024 N ∧
        baseCut j N≤childAt j r.val N :=
    fun r=>per r.val (List.mem_toFinset.mp r.property)
  filter_upwards [eventually_all.mpr all,LateAuxiliaryRows.physical late] with N caps step
  intro r hr
  obtain ⟨W,C,B⟩:=caps ⟨r,List.mem_toFinset.mpr hr⟩
  obtain ⟨drop,space⟩:=step r hr
  exact ⟨Nat.le_div_iff_mul_le (by decide : 0<2) |>.mpr (by omega),W,C,B,drop⟩

end LateAuxiliaryExecutedSchedule
set_option linter.hashCommand false in
#print axioms LateAuxiliaryExecutedSchedule.links
set_option linter.hashCommand false in
#print axioms LateAuxiliaryExecutedSchedule.widths
