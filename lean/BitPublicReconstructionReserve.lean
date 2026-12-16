module

public import BitPublicFieldReserve
public import BitPublicProductsPrice

@[expose] public section

/-! Astra 6.2. Price a field from the actual selected occurrences
before constructing either long product or the square root. -/
namespace BitPublicReconstructionReserve

open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Atom)
open NativeMixedLedger NativeObservedArchive
open BitPublicProductsPrice
open BitPublicModularClock (unitTicks)
open BitArchiveProductCost (mass)
open BitPublicOrderClock (Run width)
open BitPublicFieldReserve (answerCeiling answer_ceiling)

set_option maxHeartbeats 11200000
set_option maxRecDepth 25000

def atomBits (x : Atom) : ℕ := max x.point.1.size x.point.2.size

def envelope (initial : ℕ) (xs : List Atom) : ℕ :=
  xs.foldl (fun w a=>max w (atomBits a)) initial

theorem initial_le (m : ℕ) (xs : List Atom) : m≤envelope m xs := by
  induction xs generalizing m with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact (le_max_left _ _).trans (ih _)

theorem atom_le (m : ℕ) (xs : List Atom) (x : Atom) (h : x∈xs) : atomBits x≤envelope m xs := by
  induction xs generalizing m with
  | nil => exact (List.not_mem_nil h).elim
  | cons a xs ih =>
    rcases List.mem_cons.mp h with rfl | mem
    · exact (le_max_right _ _).trans (initial_le _ _)
    · exact ih _ mem

theorem small_of_mem (m : ℕ) (xs : List Atom) (x : Atom) (h : x∈xs) : small (envelope m xs) x :=
  ⟨(le_max_left _ _).trans (atom_le m xs x h),(le_max_right _ _).trans (atom_le m xs x h)⟩

/-- Count multiplicities arithmetically during the quote. A zero-multiplicity
word contributes no coordinate width. -/
def shape : ℕ→PrivateWordProduct.Records→ℕ×ℕ
  | w,[] => (0,w)
  | w,(pe,atoms)::rs =>
    let next := shape (if pe.2=0 then w else envelope w atoms) rs
    (pe.2*atoms.length+next.1,next.2)

private theorem envelope_append (w : ℕ) (a b : List Atom) :
    envelope w (a++b)=envelope (envelope w a) b := by
  simp only [envelope,List.foldl_append]

private theorem envelope_repeat (w n : ℕ) (a : Atom) :
    envelope w (List.replicate (n+1) a)=max w (atomBits a) := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    change envelope (max w (atomBits a)) (List.replicate (n+1) a)=max w (atomBits a)
    rw [ih,max_assoc,max_self]

private theorem shape_word (w n : ℕ) (xs : List Atom) :
    let expanded := (xs.map (List.replicate n)).flatten
    (expanded.length,envelope w expanded)=(n*xs.length,if n=0 then w else envelope w xs) := by
  induction xs generalizing w with
  | nil => simp only [List.map_nil,List.flatten_nil,List.length_nil,Nat.mul_zero]; split <;> rfl
  | cons a xs ih =>
    simp only [List.map_cons,List.flatten_cons,List.length_append,List.length_replicate,List.length_cons,
      envelope_append,Nat.mul_succ]
    have len := congrArg Prod.fst (ih w)
    have width := congrArg Prod.snd (ih (envelope w (List.replicate n a)))
    dsimp only at len width
    rw [len,width,Nat.add_comm n]
    cases n with
    | zero => rfl
    | succ n => simp only [Nat.succ_ne_zero,if_false,envelope_repeat]; rfl

theorem shape_exact (w : ℕ) (rs : PrivateWordProduct.Records) :
    let copies := LiteralPhysicalFieldData.copies rs
    shape w rs=(copies.length,envelope w copies) := by
  induction rs generalizing w with
  | nil => rfl
  | cons record rs ih =>
    obtain ⟨pe,atoms⟩ := record
    have first := shape_word w pe.2 atoms
    have len := congrArg Prod.fst first
    have width := congrArg Prod.snd first
    dsimp only at len width
    simp only [shape,LiteralPhysicalFieldData.copies,List.map_cons,List.flatten_cons,List.length_append,
      envelope_append,ih,len,width]

def fieldBudget {N raw k : ℕ} (A : ℕ) (archive : Archive raw k) (F : Family N k)
    (ids : List archive.Row) (j : FieldSlot k) : ℕ :=
  let P := F.proposal j
  let low := LiteralPhysicalFieldData.low P
  let reports := ids.flatMap (archive.fieldRecord j)
  let dims := shape P.A.natAbs.size reports
  let count := dims.1
  let w := dims.2
  let cap := productWidth low count w
  let d := low.length
  let visits := archive.privateRows.length+archive.pivotRows.length+1
  let product := (count+1)*(atomPrice A w+(A+1))+2*productPrice A low count w+
    64*(A+1)*(d+1)*(count+reports.length+1)*(w+2)
  product+answerCeiling A N low cap cap+unitTicks A N+
    256*(A+1)*(d+1)^4*((mass low).size+width P.A+1)^2+
    64*(A+1)*(ids.length+1)*visits+64*(A+1)*(reports.length+1)

theorem field_ceiling {N raw k : ℕ} [NeZero N] (A : ℕ) (archive : Archive raw k) (F : Family N k)
    (ids : List archive.Row) (j : FieldSlot k) :
    (BitPublicBackendClock.fieldRun A archive F ids j).2≤fieldBudget A archive F ids j := by
  let P := F.proposal j
  let low := LiteralPhysicalFieldData.low P
  let reports := ids.flatMap (archive.fieldRecord j)
  let copies := LiteralPhysicalFieldData.copies reports
  let count := copies.length
  let w := envelope P.A.natAbs.size copies
  let uv := BitPublicBackendClock.productsOn A P low reports
  have degree : 2≤low.length := by
    change 2≤(LiteralPhysicalFieldData.low P).length
    rw [LiteralPhysicalFieldData.width]
    omega
  have product := products_bounds A P low degree reports w (initial_le _ _)
    (fun x h =>small_of_mem _ _ x h)
  have pos : 0<low.length := by omega
  have root := answer_ceiling A low uv.1.1 uv.1.2 ((P.A:ZMod N)*P.m)
    (productWidth low count w) (productWidth low count w) pos
    product.1.len product.2.1.len product.1.bits product.2.1.bits
  unfold BitPublicBackendClock.fieldRun fieldBudget
  simp only [shape_exact]
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add product.2.2 root) _) _) _) _

def itineraryBudget {N raw k : ℕ} (A : ℕ) (archive : Archive raw k) (F : Family N k)
    (ids : List archive.Row) (js : List (FieldSlot k)) : ℕ :=
  (A+1)+(js.map (fun j=>fieldBudget A archive F ids j+unitTicks A N+(A+1))).sum

theorem itinerary_ceiling {N raw k : ℕ} [NeZero N] (A : ℕ) (archive : Archive raw k) (F : Family N k)
    (ids : List archive.Row) (js : List (FieldSlot k)) (z : ZMod N) :
    (BitPublicBackendClock.itineraryRun A archive F ids js z).2≤ itineraryBudget A archive F ids js := by
  induction js generalizing z with
  | nil => simp only [BitPublicBackendClock.itineraryRun,itineraryBudget,List.map_nil,List.sum_nil,add_zero,le_refl]
  | cons j js ih =>
    have safe := field_ceiling A archive F ids j
    simp only [BitPublicBackendClock.itineraryRun,itineraryBudget,List.map_cons,List.sum_cons]
    cases ran : (BitPublicBackendClock.fieldRun A archive F ids j).1 with
    | failed =>
      simp only [ran]
      omega
    | factor d cert =>
      simp only [ran]
      omega
    | row a =>
      simp only [ran]
      have next := ih (z*a)
      unfold itineraryBudget at next
      omega

end BitPublicReconstructionReserve

set_option linter.hashCommand false in
#print axioms BitPublicReconstructionReserve.field_ceiling
set_option linter.hashCommand false in
#print axioms BitPublicReconstructionReserve.shape_exact
set_option linter.hashCommand false in
#print axioms BitPublicReconstructionReserve.itinerary_ceiling
