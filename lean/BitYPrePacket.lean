module

public import BitYPreDenseOps
public import BitYPreWidths

@[expose] public section

/-! Check the eight raw packet values before viewing them as residues.
An out-of-range value leaves the deterministic trial immediately. -/
namespace BitYPre

open BitXCode BitYCost
open GenusTwoCompositeDraw (Bits Tape inRange fromBits)

def residuesIn (n : ℕ) (a : List ℕ) : Bool := a.all fun x => decide (x<n)

def rawPacket (a : List ℕ) : T := a.foldr (fun x t => .pair (num x) t) .nil

def packetCheck : T :=
  .branch .arg (.literal (.bit true))
    (.branch (.app (.app ltCode (.fst .arg)) .outer) (.literal (.bit false))
      (.app .self (.snd .arg)))

theorem packet_check_body (n : ℕ) (a : List ℕ) :
    Within packetCheck (.pair (rawPacket a) (.pair packetCheck (num n)))
      (.bit (residuesIn n a)) (a.length*(38*n.size+65)+4) := by
  induction a with
  | nil => exact (Within.no Within.arg Within.literal).mono (by simp)
  | cons x a ih =>
    let env := T.pair (rawPacket (x::a)) (.pair packetCheck (num n))
    have value : Within (.fst .arg) env (num x) 3 := Within.arg.left
    have modulus : Within .outer env (num n) 3 := Within.outer
    have compare := lt_apply value modulus
    have nCap := min_le_right x.size n.size
    have tail : Within (.snd .arg) env (rawPacket a) 3 := Within.arg.right
    have follow := Within.app (Within.self : Within .self env _ 2) tail ih
    by_cases nice : x<n
    · rw [decide_eq_true nice] at compare
      simp only [residuesIn,List.all_cons,decide_eq_true nice,Bool.true_and,List.length_cons,Nat.add_mul,Nat.one_mul]
      refine (Within.yes Within.arg (Within.yes compare follow)).mono ?_
      omega
    · rw [decide_eq_false nice] at compare
      simp only [residuesIn,List.all_cons,decide_eq_false nice,Bool.false_and,List.length_cons,Nat.add_mul,Nat.one_mul]
      refine (Within.yes Within.arg (Within.no compare Within.literal)).mono ?_
      omega

def packetValues {n : ℕ} (b : Bits n) : List ℕ := List.ofFn (fun i => (b i).val)

theorem packet_fits {n : ℕ} (b : Bits n) : residuesIn n (packetValues b)=true ↔ inRange b := by
  simp only [residuesIn,List.all_eq_true,decide_eq_true_eq,inRange,packetValues,List.mem_ofFn]
  constructor
  · intro h i
    exact h _ ⟨i,rfl⟩
  · intro h x hx
    obtain ⟨i,rfl⟩ := hx
    exact h i

theorem packet_as_residues {n : ℕ} (pos : 0<n) {b : Bits n} (h : inRange b) :
    rawPacket (packetValues b) = denseTree (List.ofFn (fromBits b)) := by
  have cast (i : Fin 8) : residue n (fromBits b i)=num (b i).val := by
    rw [residue_pos pos,fromBits,ZMod.val_natCast,Nat.mod_eq_of_lt (h i)]
  let a := List.ofFn (fromBits b)
  have eq : a.map (fun z => residue n z) = List.ofFn (fun i => num (b i).val) := by
    simp only [a,List.map_ofFn,Function.comp_def]
    congr
    funext i
    exact cast i
  unfold rawPacket packetValues denseTree
  rw [← List.foldr_map,List.map_ofFn]
  simp only [Function.comp_def]
  rw [← eq,List.foldr_map]

end BitYPre
