module

public import BitYBinaryWords
public import BitYBinaryCheck

@[expose] public section

/-! Fixed binary seed selection with a polynomial bound in the number
of monic candidates. This exhaustive fold takes the earliest successful
word even if many more of the tested words are irreducible. -/
namespace BitYBinary
open BitXCode BitYFeasible BitYCost BitYList BitYSeed SparseBitSeed
open SparseBitPolynomial (Word)
open BitOrderedBinarySeed (word)
set_option maxHeartbeats 3300000
set_option maxRecDepth 18000

def pick (d : ℕ) (x t : Word) : Word := if check x d then x else t

theorem pick_eq (d : ℕ) (l : List Word) :
    l.foldr (pick d) [] = (SparseBitSeed.search d l).getD [] := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldr_cons,SparseBitSeed.search,ih,pick]
    split <;> rfl

theorem actual (d : ℕ) : (candidates d).foldr (pick d) [] = word d := by
  rw [pick_eq,word,BitOrderedBinarySeed.run_value]

theorem candidate {d : ℕ} {x : Word} (h : x ∈ candidates d) :
    x.length = d+1 ∧ SparseBitGcd.degree? x = some d := by
  obtain ⟨w,m,rfl⟩ := List.mem_map.mp h
  have l := lowWords_width m
  exact ⟨by simp [l],by rw [BitSparsePrimitives.monic_degree,l]⟩

theorem bounded (d : ℕ) : (word d).length ≤ d+1 := by
  rw [← actual]
  have aux (l : List Word) (m : ∀ x ∈ l, x.length ≤ d+1) :
      (l.foldr (pick d) []).length ≤ d+1 := by
    induction l with
    | nil => exact Nat.zero_le _
    | cons x xs ih =>
      rw [List.foldr_cons,pick]
      split
      · exact m _ List.mem_cons_self
      · exact ih (fun y h => m _ (List.mem_cons_of_mem _ h))
  exact aux _ (fun _ h => (candidate h).1.le)

def scale (d : ℕ) : ℕ := 2^d
theorem wordFast : Fast num scale (fun d => enc (word d)) := by
  let a := candidates
  let r := fun u : Node a => u.s
  let v := ctx (f:=a) num enc (fun _ => enc) pick (fun _ => [])
  have small : Small scale id := Small.scale.mono (fun d => Nat.lt_two_pow_self.le)
  have h : Bounded num scale id := ⟨Num.of_small small Fast.input,small⟩
  have big : Small scale (fun d => (a d).length) :=
    Small.scale.mono (fun d => (candidate_length d).le)
  apply equal (x:=fun d => enc ((a d).foldr (pick d) [])) _ (fun d => congrArg enc (actual d))
  apply fold (val:=fun _ => enc) (step:=pick) (start:=fun _ => [])
    big (monics h Small.scale) (Fast.const _)
  have good (u : Node a) := candidate (d:=u.s) (x:=u.x) (u.mem.mem List.mem_cons_self)
  have d : Bounded v (scale ∘ r) r :=
    ⟨h.num.bind r original,small.pull r⟩
  have x : Vec v (scale ∘ r) (fun u => u.x) :=
    ⟨(d.small.add (.const 1)).mono (fun u => (good u).1.le),front⟩
  apply equal (zeroBranch (x.check d (fun u => (good u).2)) previous x.fast)
  intro u
  dsimp only [r,pick]
  cases check u.x u.s <;> rfl

noncomputable def wordCode : T := .lam (body wordFast)
noncomputable def fee (d : ℕ) := (scale d+2)^BitYSeed.exp wordFast+2

theorem word_counted {p ρ : T} {d k : ℕ} (x : Within p ρ (num d) k) :
    Within (.app wordCode p) ρ (enc (word d)) (k+fee d) :=
  (Within.app .lam x (priced wordFast d _)).mono (by unfold fee; omega)

theorem rule (ρ : T) : Realizes (Arrow RN fun _ => RL (RZ 2)) word wordCode ρ := by
  apply Realizes.lam
  rintro d _ rfl
  exact ⟨_,(priced wordFast d _).value,repr _⟩

end BitYBinary

noncomputable def YPrograms.code.BitOrderedBinarySeed.word := BitYBinary.wordCode

open BitXCode in
theorem YPrograms.correct.BitOrderedBinarySeed.word (ρ : T) :
    Realizes (Arrow RN fun _ => RL (RZ 2)) BitOrderedBinarySeed.word
      YPrograms.code.BitOrderedBinarySeed.word ρ := BitYBinary.rule ρ

set_option linter.hashCommand false in
#print axioms BitYBinary.word_counted
set_option linter.hashCommand false in
#print axioms YPrograms.correct.BitOrderedBinarySeed.word
