module

public import BitYReconstructEncounterNumbers
public import BitYReconstructLists

@[expose] public section

/-! One callback per item in the original order. Appending its block
copies only the new spine. The tail of the result stays shared. -/
noncomputable section
namespace BitYReconstructEncounter
open BitXCode BitYCost BitYPre
open BitYPublic (RRows RRecords RPair RWord)
open NativeMixedLedger (Archive FieldSlot slotID slotID_injective)
open BitYReconstructArchive
open MainInternalRequestLoop (Atom Word)
open PrivateWordProduct (Records)
open BitYPublic (RAtom)
open FifthSignedSourceWord (RationalKey correction)
open NativePhysicalExponents (entries)
open LiteralPublicRational (Entry code)
open BitYArithmetic (size_mul size_add)
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 2800000
variable {raw k W K i j l n m : ℕ} {A : Archive raw k}
variable {x y z t f g u v ρ P Q : T}
variable {α : Type} {R : Rel α} {xs ys : List α}
open BitYReconstruct (listTree)
variable {β : Type} {enc : β → T} {F : α → List β} {M : ℕ}

def joinLoop := T.arg.branch T.nil.literal
  (appendCode (T.outer.app T.arg.fst) (T.self.app T.arg.snd))
def gather (fn arg : T) := ((T.literal joinLoop).mk fn).app arg
def blockPrice (K M n : ℕ) := (K+30*M+60)*n+10

theorem join_loop (h : RL R xs x)
    (s : ∀ a ∈ xs, (F a).length ≤ M)
    (c : ∀ a ∈ xs, ∀ t, R a t → Call f t (listTree enc (F a)) K) :
    Within joinLoop (.pair x (.pair joinLoop f)) (listTree enc (xs.flatMap F))
      (blockPrice K M xs.length) := by
  induction xs generalizing x with
  | nil =>
    change x=.nil at h
    subst x
    exact (Within.no Within.arg .literal).mono (by simp [blockPrice])
  | cons a xs ih =>
    obtain ⟨y,t,rfl,hy,ht⟩ := h
    have tail := ih ht (fun b hb=>s b (List.mem_cons_of_mem _ hb))
      (fun b hb=>c b (List.mem_cons_of_mem _ hb))
    have arg := Within.arg (x:=T.pair y t) (f:=.pair joinLoop f)
    have head := (c _ List.mem_cons_self _ hy).run Within.outer arg.left
    have rec' := Within.app Within.self arg.right tail
    let E : Rel β := fun b v=>v=enc b
    have repr := BitYReconstruct.list_repr (R:=E) (enc:=enc) (fun _=>rfl)
    obtain ⟨u,hu,ok⟩ := append_run (repr _) (repr _) head rec'
    have eq := BitYReconstruct.list_rep_eq (enc:=enc) (fun _ _ h=>h) ok
    subst u
    rw [List.flatMap_cons]
    exact (Within.yes arg hu).mono (by
      have w := s _ List.mem_cons_self
      unfold blockPrice
      rw [List.length_cons,Nat.mul_succ]
      omega)

theorem gather_run (h : RL R xs x)
    (s : ∀ a ∈ xs, (F a).length ≤ M)
    (c : ∀ a ∈ xs, ∀ t, R a t → Call f t (listTree enc (F a)) K)
    (hf : Within P ρ f i) (hx : Within Q ρ x j) :
    Within (gather P Q) ρ (listTree enc (xs.flatMap F))
      (i+j+blockPrice K M xs.length+5) :=
  (Within.app (Within.mk .literal hf) hx (join_loop h s c)).mono (by omega)

end BitYReconstructEncounter
#print axioms BitYReconstructEncounter.gather_run
